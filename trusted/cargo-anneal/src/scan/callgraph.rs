// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Workspace-wide call graph, cross-file pure helper / `&self` method index,
//! and reverse-caller closure for `--diff` PR-mode scanning.

use std::collections::{BTreeMap, BTreeSet};

use quote::quote;
use syn::{
    Expr, Pat, ReturnType,
    visit::{self, Visit},
    visit_mut::{self, VisitMut},
};

use super::{
    discovery::{DiscoveredFunction, ParsedSourceFile, RepoTypeIndex, ScalarTy},
    isolate::InlinableHelper,
};

/// A pure `&self` scalar method eligible for cross-file AST inlining at
/// call sites such as `self.head_dim()` or `cfg.rotary_dim()`.
#[derive(Clone, Debug)]
pub struct PureMethodHelper {
    pub owner_type: String,
    pub method_name: String,
    pub params: Vec<String>,
    pub block: syn::Block,
    pub ret_ty: ScalarTy,
    pub used_consts: Vec<String>,
}

/// Workspace-wide call graph and pure-helper catalog built once per scan.
#[derive(Clone, Debug, Default)]
pub struct WorkspaceCallGraph {
    /// Cross-file pure scalar free functions (`bare_name` when unambiguous,
    /// `crate::bare_name`) and associated functions (`Type::fn_name`).
    pub(super) helpers: BTreeMap<String, InlinableHelper>,
    /// Cross-file pure `&self` scalar methods keyed by `(TypeName, method_name)`.
    pub pure_methods: BTreeMap<(String, String), PureMethodHelper>,
    /// Reverse call graph: callee identifier/qual-name -> caller `(rel_path, qual_name)` keys.
    pub reverse_callers: BTreeMap<String, BTreeSet<(String, String)>>,
    /// Concrete scalar type arguments observed at generic call sites across
    /// the workspace: `callee_name -> first observed ScalarTy` (for Pillar #6
    /// call-site generic monomorphization).
    pub generic_call_sites: BTreeMap<String, Vec<ScalarTy>>,
}

impl WorkspaceCallGraph {
    /// Build the workspace call graph, cross-file pure helper catalog, pure
    /// `&self` method table, and generic call-site monomorphization hints.
    pub fn build(files: &[ParsedSourceFile], repo_idx: &RepoTypeIndex) -> Self {
        let mut graph = Self::default();
        let mut free_counts: BTreeMap<String, usize> = BTreeMap::new();
        let mut free_candidates: Vec<(String, String, InlinableHelper)> = Vec::new();

        for file in files {
            if file.parse_error.is_some() {
                continue;
            }
            for func in &file.functions {
                // 1. Collect call edges and generic turbofish sites from every function body.
                let caller_key = (func.rel_path.clone(), func.qual_name.clone());
                let mut collector = CallCollector {
                    callees: BTreeSet::new(),
                    turbofish_sites: Vec::new(),
                };
                collector.visit_block(&func.block);
                for callee in collector.callees {
                    graph
                        .reverse_callers
                        .entry(callee)
                        .or_default()
                        .insert(caller_key.clone());
                }
                for (callee_name, scalar_tys) in collector.turbofish_sites {
                    graph
                        .generic_call_sites
                        .entry(callee_name)
                        .or_insert(scalar_tys);
                }

                // 2. Skip non-pure / generic / async / unsafe / huge functions as inline helpers.
                if func.is_async
                    || func.is_unsafe
                    || func.has_generics
                    || func.is_trait_impl
                    || func.block.stmts.len() > 24
                {
                    continue;
                }

                // Check pure scalar return type.
                let Some(ret_ty) = parse_scalar_return(&func.sig.output, repo_idx) else {
                    continue;
                };
                if ret_ty == ScalarTy::Unit {
                    continue;
                }

                // Avoid self-recursive helpers.
                if is_self_recursive(func) {
                    continue;
                }

                // Separate `&self` / `self` methods vs free/associated functions.
                let has_receiver = func
                    .sig
                    .inputs
                    .iter()
                    .any(|arg| matches!(arg, syn::FnArg::Receiver(_)));
                let has_mut_receiver = func.sig.inputs.iter().any(|arg| {
                    matches!(
                        arg,
                        syn::FnArg::Receiver(r) if r.mutability.is_some()
                    )
                });
                if has_mut_receiver {
                    continue;
                }

                let mut params = Vec::new();
                let mut all_scalar_params = true;
                for arg in &func.sig.inputs {
                    match arg {
                        syn::FnArg::Receiver(_) => {}
                        syn::FnArg::Typed(pt) => {
                            let Pat::Ident(pi) = pt.pat.as_ref() else {
                                all_scalar_params = false;
                                break;
                            };
                            if parse_scalar_with_repo(&pt.ty, repo_idx).is_none() {
                                all_scalar_params = false;
                                break;
                            }
                            params.push(pi.ident.to_string());
                        }
                    }
                }
                if !all_scalar_params {
                    continue;
                }

                // Verify body uses only clean inlineable expressions (no macros,
                // no loops, no `return` early exits that would escape the caller,
                // no `?`, no closures, no unsafe).
                if !body_is_cleanly_inlinable(&func.block) {
                    continue;
                }

                // Gather any crate/file constants referenced by this helper.
                let fblock = &func.block;
                let body_src = quote!(#fblock).to_string();
                let mut used_consts = Vec::new();
                for c in &file.context.consts {
                    if body_src.contains(&c.name) {
                        used_consts.push(format!(
                            "const {}: {} = {};",
                            c.name,
                            c.ty.rust_str(),
                            c.expr_src
                        ));
                    }
                }
                if let Some(owner) = &func.impl_type
                    && let Some(smap) = repo_idx.structs.get(owner)
                {
                    for c in &smap.assoc_consts {
                        if body_src.contains(&c.name) {
                            used_consts.push(format!(
                                "const __ANNEAL_CONST_{}_{}: {} = {};",
                                owner,
                                c.name,
                                c.ty.rust_str(),
                                c.expr_src
                            ));
                        }
                    }
                }

                if has_receiver {
                    let Some(owner) = &func.impl_type else {
                        continue;
                    };
                    // Ensure all `self.<field>` accesses resolve to known scalar fields
                    // (or nested scalar chains / unit enums / pure self methods).
                    if method_self_accesses_valid(&func.block, owner, repo_idx) {
                        graph.pure_methods.insert(
                            (owner.clone(), func.bare_name.clone()),
                            PureMethodHelper {
                                owner_type: owner.clone(),
                                method_name: func.bare_name.clone(),
                                params,
                                block: func.block.clone(),
                                ret_ty,
                                used_consts,
                            },
                        );
                    }
                } else {
                    let helper = InlinableHelper {
                        params,
                        block: func.block.clone(),
                        used_consts,
                    };
                    if let Some(owner) = &func.impl_type {
                        graph
                            .helpers
                            .insert(format!("{owner}::{}", func.bare_name), helper);
                    } else {
                        *free_counts.entry(func.bare_name.clone()).or_insert(0) += 1;
                        free_candidates.push((
                            func.crate_name.clone(),
                            func.bare_name.clone(),
                            helper,
                        ));
                    }
                }
            }
        }

        // Register unambiguous free functions globally by bare name and by crate-qualified name.
        for (cname, bname, helper) in free_candidates {
            graph
                .helpers
                .insert(format!("{cname}::{bname}"), helper.clone());
            if free_counts.get(&bname).copied() == Some(1) {
                graph.helpers.entry(bname).or_insert(helper);
            }
        }

        graph
    }

    /// Look up a pure `&self` scalar method helper by `(TypeName, method_name)`.
    pub fn get_pure_method(&self, owner_type: &str, method_name: &str) -> Option<&PureMethodHelper> {
        self.pure_methods
            .get(&(owner_type.to_owned(), method_name.to_owned()))
    }

    /// Expand a set of git-modified `.rs` relative paths into the diff-closed
    /// set of `(rel_path, qual_name)` functions: every function defined in a
    /// modified file PLUS every direct caller across the workspace.
    pub fn expand_diff_targets(
        &self,
        files: &[ParsedSourceFile],
        changed_rel_paths: &BTreeSet<String>,
    ) -> BTreeSet<(String, String)> {
        let mut selected: BTreeSet<(String, String)> = BTreeSet::new();
        let mut modified_keys: Vec<String> = Vec::new();

        for file in files {
            let norm = file.rel_path.replace('\\', "/");
            if changed_rel_paths.contains(&norm) {
                for func in &file.functions {
                    selected.insert((file.rel_path.clone(), func.qual_name.clone()));
                    modified_keys.push(func.qual_name.clone());
                    modified_keys.push(func.bare_name.clone());
                }
            }
        }

        // Include 1-hop direct callers of any modified function across the workspace.
        for key in modified_keys {
            if let Some(callers) = self.reverse_callers.get(&key) {
                for caller in callers {
                    selected.insert(caller.clone());
                }
            }
        }

        selected
    }
}

/// Clone `helper_block` and replace every `self` receiver expression with
/// `receiver` (e.g., inlining `cfg.head_dim()` replaces `self.hidden_size`
/// with `cfg.hidden_size`) and bind formal parameters to `args`.
pub fn instantiate_method_inline(
    helper: &PureMethodHelper,
    receiver: &Expr,
    args: &[Expr],
) -> Option<Expr> {
    if args.len() != helper.params.len() {
        return None;
    }
    let mut block = helper.block.clone();
    let mut sub = SelfSubstitutor { receiver };
    sub.visit_block_mut(&mut block);

    let mut stmts: Vec<syn::Stmt> = Vec::with_capacity(helper.params.len() + block.stmts.len());
    for (pname, arg_expr) in helper.params.iter().zip(args.iter()) {
        let pident = syn::Ident::new(pname, proc_macro2::Span::call_site());
        stmts.push(syn::parse_quote!(let #pident = #arg_expr;));
    }
    stmts.extend(block.stmts);
    Some(Expr::Block(syn::ExprBlock {
        attrs: Vec::new(),
        label: None,
        block: syn::Block {
            brace_token: Default::default(),
            stmts,
        },
    }))
}

struct SelfSubstitutor<'a> {
    receiver: &'a Expr,
}

impl VisitMut for SelfSubstitutor<'_> {
    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        if let Expr::Path(ep) = expr
            && ep.qself.is_none()
            && ep.path.segments.len() == 1
            && ep.path.segments[0].ident == "self"
        {
            *expr = self.receiver.clone();
            return;
        }
        visit_mut::visit_expr_mut(self, expr);
    }
}

/// Inline pure `&self` scalar method calls (`self.head_dim()`, `cfg.kv_dim()`,
/// etc.) across the workspace up to depth 2 BEFORE L0–L4 field projection runs,
/// so both L0–L3 and L4 automatically project the callee's fields and verify
/// inter-procedural arithmetic/invariants!
///
/// Returns `(rewritten_block, inlined_method_names, required_const_decls)`.
pub fn inline_pure_method_calls(
    block: &syn::Block,
    impl_type: Option<&str>,
    struct_params: &BTreeMap<String, String>,
    repo_idx: &RepoTypeIndex,
    graph: &WorkspaceCallGraph,
) -> (syn::Block, Vec<String>, Vec<String>) {
    if graph.pure_methods.is_empty() {
        return (block.clone(), Vec::new(), Vec::new());
    }
    let mut current = block.clone();
    let mut inlined_names = Vec::new();
    let mut const_decls = Vec::new();

    for _depth in 0..2 {
        let mut inliner = MethodCallInliner {
            impl_type,
            struct_params,
            repo_idx,
            graph,
            inlined_this_pass: Vec::new(),
            const_decls: Vec::new(),
        };
        inliner.visit_block_mut(&mut current);
        if inliner.inlined_this_pass.is_empty() {
            break;
        }
        inlined_names.extend(inliner.inlined_this_pass);
        const_decls.extend(inliner.const_decls);
    }

    (current, inlined_names, const_decls)
}

struct MethodCallInliner<'a> {
    impl_type: Option<&'a str>,
    struct_params: &'a BTreeMap<String, String>,
    repo_idx: &'a RepoTypeIndex,
    graph: &'a WorkspaceCallGraph,
    inlined_this_pass: Vec<String>,
    const_decls: Vec<String>,
}

impl MethodCallInliner<'_> {
    fn resolve_receiver_type(&self, expr: &Expr) -> Option<String> {
        let (root, chain) = super::isolate::extract_field_chain(expr)?;
        let mut cur_ty = if root == "self" {
            self.impl_type?.to_owned()
        } else {
            self.struct_params.get(&root)?.clone()
        };
        for fname in chain {
            let smap = self.repo_idx.structs.get(&cur_ty)?;
            cur_ty = smap.field_type_names.get(&fname)?.clone();
        }
        Some(cur_ty)
    }
}

impl VisitMut for MethodCallInliner<'_> {
    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        visit_mut::visit_expr_mut(self, expr);
        if let Expr::MethodCall(mc) = expr
            && let Some(recv_ty) = self.resolve_receiver_type(&mc.receiver)
            && let Some(helper) = self.graph.get_pure_method(&recv_ty, &mc.method.to_string())
            && mc.args.len() == helper.params.len()
        {
            let args: Vec<Expr> = mc.args.iter().cloned().collect();
            if let Some(inlined_expr) = instantiate_method_inline(helper, &mc.receiver, &args) {
                self.inlined_this_pass
                    .push(format!("{recv_ty}::{}", helper.method_name));
                self.const_decls.extend(helper.used_consts.iter().cloned());
                *expr = inlined_expr;
            }
        }
    }
}

struct CallCollector {
    callees: BTreeSet<String>,
    turbofish_sites: Vec<(String, Vec<ScalarTy>)>,
}

impl<'ast> Visit<'ast> for CallCollector {
    fn visit_expr_call(&mut self, node: &'ast syn::ExprCall) {
        if let Expr::Path(ep) = node.func.as_ref()
            && ep.qself.is_none()
            && !ep.path.segments.is_empty()
        {
            let last = &ep.path.segments[ep.path.segments.len() - 1];
            let bare = last.ident.to_string();
            self.callees.insert(bare.clone());
            if ep.path.segments.len() >= 2 {
                let prev = &ep.path.segments[ep.path.segments.len() - 2];
                let qual = format!("{}::{bare}", prev.ident);
                self.callees.insert(qual.clone());
                if let Some(tys) = extract_turbofish_scalars(&last.arguments) {
                    self.turbofish_sites.push((qual, tys.clone()));
                    self.turbofish_sites.push((bare, tys));
                }
            } else if let Some(tys) = extract_turbofish_scalars(&last.arguments) {
                self.turbofish_sites.push((bare, tys));
            }
        }
        visit::visit_expr_call(self, node);
    }

    fn visit_expr_method_call(&mut self, node: &'ast syn::ExprMethodCall) {
        let mname = node.method.to_string();
        self.callees.insert(mname.clone());
        if let Some(turbo) = &node.turbofish {
            let tys: Vec<ScalarTy> = turbo
                .args
                .iter()
                .filter_map(|ga| match ga {
                    syn::GenericArgument::Type(t) => parse_plain_scalar(t),
                    _ => None,
                })
                .collect();
            if !tys.is_empty() {
                self.turbofish_sites.push((mname, tys));
            }
        }
        visit::visit_expr_method_call(self, node);
    }
}

fn extract_turbofish_scalars(args: &syn::PathArguments) -> Option<Vec<ScalarTy>> {
    let syn::PathArguments::AngleBracketed(ab) = args else {
        return None;
    };
    let tys: Vec<ScalarTy> = ab
        .args
        .iter()
        .filter_map(|ga| match ga {
            syn::GenericArgument::Type(t) => parse_plain_scalar(t),
            _ => None,
        })
        .collect();
    if tys.is_empty() { None } else { Some(tys) }
}

fn parse_plain_scalar(ty: &syn::Type) -> Option<ScalarTy> {
    if let syn::Type::Path(tp) = ty
        && tp.qself.is_none()
        && let Some(seg) = tp.path.segments.last()
        && seg.arguments.is_empty()
    {
        return ScalarTy::from_ident(&seg.ident.to_string());
    }
    None
}

fn parse_scalar_with_repo(ty: &syn::Type, repo_idx: &RepoTypeIndex) -> Option<ScalarTy> {
    if let Some(s) = parse_plain_scalar(ty) {
        return Some(s);
    }
    if let syn::Type::Path(tp) = ty
        && tp.qself.is_none()
        && let Some(seg) = tp.path.segments.last()
        && repo_idx.unit_enums.contains_key(&seg.ident.to_string())
    {
        return Some(ScalarTy::U32);
    }
    None
}

fn parse_scalar_return(ret: &ReturnType, repo_idx: &RepoTypeIndex) -> Option<ScalarTy> {
    match ret {
        ReturnType::Default => Some(ScalarTy::Unit),
        ReturnType::Type(_, ty) => parse_scalar_with_repo(ty, repo_idx),
    }
}

fn is_self_recursive(func: &DiscoveredFunction) -> bool {
    let mut col = CallCollector {
        callees: BTreeSet::new(),
        turbofish_sites: Vec::new(),
    };
    col.visit_block(&func.block);
    col.callees.contains(&func.bare_name) || col.callees.contains(&func.qual_name)
}

fn body_is_cleanly_inlinable(block: &syn::Block) -> bool {
    struct Checker {
        ok: bool,
    }
    impl<'ast> Visit<'ast> for Checker {
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if !self.ok {
                return;
            }
            match expr {
                Expr::Return(_)
                | Expr::Try(_)
                | Expr::Await(_)
                | Expr::Async(_)
                | Expr::Unsafe(_)
                | Expr::Closure(_)
                | Expr::Loop(_)
                | Expr::While(_)
                | Expr::ForLoop(_)
                | Expr::Macro(_)
                | Expr::Assign(_) => {
                    self.ok = false;
                    return;
                }
                Expr::Lit(l) if matches!(l.lit, syn::Lit::Float(_) | syn::Lit::Str(_)) => {
                    self.ok = false;
                    return;
                }
                _ => {}
            }
            visit::visit_expr(self, expr);
        }
        fn visit_stmt(&mut self, stmt: &'ast syn::Stmt) {
            if !self.ok {
                return;
            }
            if matches!(stmt, syn::Stmt::Macro(_) | syn::Stmt::Item(_)) {
                self.ok = false;
                return;
            }
            visit::visit_stmt(self, stmt);
        }
    }
    let mut checker = Checker { ok: true };
    checker.visit_block(block);
    checker.ok
}

fn method_self_accesses_valid(block: &syn::Block, owner: &str, repo_idx: &RepoTypeIndex) -> bool {
    let Some(smap) = repo_idx.structs.get(owner) else {
        return false;
    };
    struct SelfFieldChecker<'a> {
        smap: &'a super::discovery::StructFieldMap,
        repo_idx: &'a RepoTypeIndex,
        ok: bool,
        saw_self_ref: bool,
    }
    impl<'ast> Visit<'ast> for SelfFieldChecker<'_> {
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if !self.ok {
                return;
            }
            if let Expr::MethodCall(mc) = expr
                && let Expr::Path(ep) = mc.receiver.as_ref()
                && ep.qself.is_none()
                && ep.path.segments.len() == 1
                && ep.path.segments[0].ident == "self"
            {
                self.saw_self_ref = true;
            }
            if let Expr::Field(ef) = expr
                && let Expr::Path(ep) = ef.base.as_ref()
                && ep.qself.is_none()
                && ep.path.segments.len() == 1
                && ep.path.segments[0].ident == "self"
            {
                let syn::Member::Named(ident) = &ef.member else {
                    self.ok = false;
                    return;
                };
                let fname = ident.to_string();
                let is_scalar = self.smap.scalar_fields.contains_key(&fname)
                    || self
                        .smap
                        .field_type_names
                        .get(&fname)
                        .is_some_and(|raw| self.repo_idx.unit_enums.contains_key(raw));
                if !is_scalar {
                    self.ok = false;
                    return;
                }
                self.saw_self_ref = true;
                return;
            }
            visit::visit_expr(self, expr);
        }
    }
    let mut chk = SelfFieldChecker {
        smap,
        repo_idx,
        ok: true,
        saw_self_ref: false,
    };
    chk.visit_block(block);
    chk.ok && chk.saw_self_ref
}
