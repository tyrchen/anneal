// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Overflow-check MIR assertion auditing and concrete boundary counterexample
//! probing for `cargo anneal scan`.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
    process::Command,
};

use serde::{Deserialize, Serialize};

use super::isolate::IsolatedFunction;

/// Concrete overflow / division-by-zero / bounds counterexample discovered by
/// running an isolated `-C overflow-checks=yes` boundary probe.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Counterexample {
    pub args: String,
    pub panic_message: String,
}

/// Result of MIR overflow-assertion auditing + boundary probing for one
/// isolated function.
#[derive(Clone, Debug, Default)]
pub struct OverflowAuditResult {
    /// MIR `AssertKind` strings emitted under `-C overflow-checks=yes`.
    pub mir_asserts: Vec<String>,
    /// Concrete counterexample if boundary probing triggered a panic.
    pub counterexample: Option<Counterexample>,
}

/// Extract MIR `AssertKind` entries per function body from `capture.json`
/// emitted with `overflow_checks = true`.
pub fn extract_mir_asserts_from_capture_json(
    capture_json_path: &Path,
) -> BTreeMap<String, Vec<String>> {
    let mut map: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let Ok(bytes) = fs::read(capture_json_path) else {
        return map;
    };
    let Ok(val) = serde_json::from_slice::<serde_json::Value>(&bytes) else {
        return map;
    };
    let Some(bodies) = val
        .get("program")
        .and_then(|p| p.get("bodies"))
        .and_then(|b| b.as_array())
    else {
        return map;
    };
    for body in bodies {
        let Some(identity) = body.get("identity").and_then(|i| i.as_str()) else {
            continue;
        };
        let fn_name = identity
            .rsplit("::")
            .next()
            .unwrap_or(identity)
            .to_owned();
        let mut asserts = BTreeSet::new();
        if let Some(blocks) = body.get("blocks").and_then(|b| b.as_array()) {
            for bb in blocks {
                if let Some(term) = bb.get("terminator")
                    && term.get("kind").and_then(|k| k.as_str()) == Some("assert")
                {
                    let label = format_assert_term(term);
                    asserts.insert(label);
                }
            }
        }
        map.insert(fn_name, asserts.into_iter().collect());
    }
    map
}

fn format_assert_term(term: &serde_json::Value) -> String {
    for key in ["msg", "assert_kind", "message"] {
        if let Some(ak) = term.get(key) {
            if let Some(s) = ak.as_str() {
                return s.to_owned();
            }
            if let Some(obj) = ak.as_object() {
                if let Some(kind) = obj.get("kind").and_then(|k| k.as_str()) {
                    if let Some(op) = obj.get("op").and_then(|o| o.as_str()) {
                        return format!("{kind}({op})");
                    }
                    return kind.to_owned();
                }
                if let Some((k, v)) = obj.iter().next() {
                    if let Some(s) = v.as_str() {
                        return format!("{k}({s})");
                    }
                    return k.clone();
                }
            }
        }
    }
    "runtime_assert".to_owned()
}

/// Compile and execute a standalone native Rust boundary counterexample prober
/// with `-C overflow-checks=yes` for every function in `funcs` that had at
/// least one MIR overflow/div-by-zero assertion.
pub fn probe_counterexamples(
    funcs: &[&IsolatedFunction],
    mir_asserts: &BTreeMap<String, Vec<String>>,
    rustc_bin: &Path,
) -> BTreeMap<String, Counterexample> {
    let mut found = BTreeMap::new();
    let targets: Vec<&IsolatedFunction> = funcs
        .iter()
        .copied()
        .filter(|f| {
            !f.params.is_empty()
                && (!f.contracts.postconditions.is_empty()
                    || match mir_asserts.get(&f.isolated_name) {
                        Some(asserts) => !asserts.is_empty(),
                        // If overflow-capture could not inspect `probe_fn_source` (e.g.
                        // due to `checked_*.is_none_or(|v| ...)`), still probe it directly!
                        None => true,
                    })
        })
        .collect();
    if targets.is_empty() {
        return found;
    }

    let Ok(tmp) = tempfile::tempdir() else {
        return found;
    };
    let rs_path = tmp.path().join("probe.rs");
    let bin_path = tmp.path().join("probe_bin");

    let mut src = String::from(
        "#![allow(dead_code, unused_variables, unused_mut, unused_assignments, non_upper_case_globals, clippy::all)]\n\
         use std::panic::{AssertUnwindSafe, catch_unwind};\n\n",
    );

    let mut seen_decls = BTreeSet::new();
    for f in &targets {
        for decl in &f.support_decls {
            if seen_decls.insert(decl.clone()) {
                src.push_str(decl);
                src.push('\n');
            }
        }
    }
    src.push('\n');
    for f in &targets {
        src.push_str(&f.probe_fn_source);
        src.push_str("\n\n");
    }

    src.push_str(
        "fn extract_panic(e: Box<dyn std::any::Any + Send>) -> String {\n\
         \x20   if let Some(s) = e.downcast_ref::<&str>() { (*s).to_owned() }\n\
         \x20   else if let Some(s) = e.downcast_ref::<String>() { s.clone() }\n\
         \x20   else { \"runtime panic\".to_owned() }\n\
         }\n\n\
         fn splitmix64(mut x: u64) -> u64 {\n\
         \x20   x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);\n\
         \x20   let mut z = x;\n\
         \x20   z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);\n\
         \x20   z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);\n\
         \x20   z ^ (z >> 31)\n\
         }\n\n\
         fn main() {\n\
         \x20   std::panic::set_hook(Box::new(|_| {}));\n",
    );

    for f in &targets {
        src.push_str(&emit_probe_block(f));
    }
    src.push_str("}\n");

    if fs::write(&rs_path, &src).is_err() {
        return found;
    }

    let compile = Command::new(rustc_bin)
        .arg("--edition=2024")
        .arg("-C")
        .arg("overflow-checks=yes")
        .arg("-C")
        .arg("panic=unwind")
        .arg("-o")
        .arg(&bin_path)
        .arg(&rs_path)
        .output();
    let Ok(comp_out) = compile else {
        return found;
    };
    if !comp_out.status.success() {
        return found;
    }

    let Ok(run_out) = Command::new(&bin_path).output() else {
        return found;
    };
    let stdout = String::from_utf8_lossy(&run_out.stdout);
    for line in stdout.lines() {
        if let Some(rest) = line.strip_prefix("COUNTEREXAMPLE\t") {
            let mut parts = rest.splitn(3, '\t');
            if let (Some(name), Some(args), Some(msg)) =
                (parts.next(), parts.next(), parts.next())
            {
                found.insert(
                    name.to_owned(),
                    Counterexample {
                        args: args.to_owned(),
                        panic_message: msg.to_owned(),
                    },
                );
            }
        }
    }
    found
}

fn boundary_values_expr(ty: &str) -> &'static str {
    match ty {
        "u8" => "&[0u8, 1, 2, 3, 4, 8, 16, 64, 127, 128, 254, 255]",
        "u16" => "&[0u16, 1, 2, 3, 4, 8, 16, 255, 256, 32767, 32768, 65534, 65535]",
        "u32" => "&[0u32, 1, 2, 3, 4, 8, 16, 64, 255, 256, 1024, u32::MAX / 2, u32::MAX - 256, u32::MAX - 255, u32::MAX - 10, u32::MAX - 1, u32::MAX]",
        "u64" => "&[0u64, 1, 2, 3, 4, 8, 16, 64, 255, 256, 1024, u64::MAX / 2, u64::MAX - 256, u64::MAX - 255, u64::MAX - 10, u64::MAX - 1, u64::MAX]",
        "u128" => "&[0u128, 1, 2, 16, 255, 256, u128::MAX / 2, u128::MAX - 256, u128::MAX - 1, u128::MAX]",
        "usize" => "&[0usize, 1, 2, 3, 4, 8, 16, 64, 255, 256, 1024, usize::MAX / 2, usize::MAX - 256, usize::MAX - 255, usize::MAX - 10, usize::MAX - 1, usize::MAX]",
        "i8" => "&[i8::MIN, i8::MIN + 1, -16, -2, -1, 0, 1, 2, 16, 126, i8::MAX]",
        "i16" => "&[i16::MIN, i16::MIN + 1, -256, -16, -2, -1, 0, 1, 2, 16, 256, i16::MAX - 1, i16::MAX]",
        "i32" => "&[i32::MIN, i32::MIN + 1, -1024, -256, -16, -2, -1, 0, 1, 2, 3, 4, 8, 16, 64, 255, 256, i32::MAX / 2, i32::MAX - 256, i32::MAX - 1, i32::MAX]",
        "i64" => "&[i64::MIN, i64::MIN + 1, -1024, -256, -16, -2, -1, 0, 1, 2, 16, 256, i64::MAX / 2, i64::MAX - 256, i64::MAX - 1, i64::MAX]",
        "i128" => "&[i128::MIN, i128::MIN + 1, -256, -1, 0, 1, 256, i128::MAX - 1, i128::MAX]",
        "isize" => "&[isize::MIN, isize::MIN + 1, -256, -16, -2, -1, 0, 1, 2, 16, 256, isize::MAX / 2, isize::MAX - 256, isize::MAX - 1, isize::MAX]",
        "bool" => "&[false, true]",
        _ => "&[()]",
    }
}

fn emit_probe_block(f: &IsolatedFunction) -> String {
    let fname = &f.isolated_name;
    let arity = f.params.len();
    let mut code = String::new();
    code.push_str("    {\n");
    code.push_str("        let mut hit = false;\n");
    for (i, p) in f.params.iter().enumerate() {
        let vals = if let Some(n) = p.enum_variant_count
            && p.ty == "u32"
            && n > 0
        {
            let elems: Vec<String> = (0..n.min(32)).map(|k| format!("{k}u32")).collect();
            format!("&[{}]", elems.join(", "))
        } else {
            boundary_values_expr(&p.ty).to_owned()
        };
        code.push_str(&format!("        let vals_{i}: &[{}] = {vals};\n", p.ty));
    }

    let call_args: Vec<String> = (0..arity).map(|i| format!("a{i}")).collect();
    let bind_params: Vec<String> = f
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| format!("let {} = a{i};", p.name))
        .collect();
    let pre_guard = if f.contracts.preconditions.is_empty() {
        String::new()
    } else {
        format!(
            "if !({}) {{ continue; }} ",
            f.contracts.preconditions.join(" && ")
        )
    };
    let post_checks: String = f
        .contracts
        .postconditions
        .iter()
        .map(|pc| {
            let escaped = pc.replace('\\', "\\\\").replace('"', "\\\"");
            format!(
                "if !({pc}) {{ panic!(\"postcondition violated: {escaped}\"); }} "
            )
        })
        .collect();
    let fmt_parts: Vec<String> = f
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| format!("{}={{a{i}:?}}", p.display_name))
        .collect();
    let fmt_str = fmt_parts.join(", ");

    if arity <= 3 {
        // Exhaustive Cartesian product over dense boundary values.
        for i in 0..arity {
            let indent = "    ".repeat(i + 2);
            code.push_str(&format!(
                "{indent}for &a{i} in vals_{i} {{\n{indent}    if hit {{ break; }}\n"
            ));
        }
        let inner_indent = "    ".repeat(arity + 2);
        let binds = bind_params.join(" ");
        code.push_str(&format!(
            "{inner_indent}{binds}\n\
             {inner_indent}{pre_guard}\n\
             {inner_indent}if let Err(e) = catch_unwind(AssertUnwindSafe(|| {{ let result = {fname}({}); let _ = result; {post_checks}}})) {{\n\
             {inner_indent}    println!(\"COUNTEREXAMPLE\\t{fname}\\t{fmt_str}\\t{{}}\", extract_panic(e));\n\
             {inner_indent}    hit = true;\n\
             {inner_indent}}}\n",
            call_args.join(", ")
        ));
        for i in (0..arity).rev() {
            let indent = "    ".repeat(i + 2);
            code.push_str(&format!("{indent}}}\n"));
        }
    } else {
        // Deterministic boundary-biased sampling for >= 4 arguments (2048 trials).
        let binds = bind_params.join(" ");
        code.push_str("        let mut seed: u64 = 0x1234_5678_9ABC_DEF0;\n");
        code.push_str("        for _ in 0..4096usize {\n");
        code.push_str("            if hit { break; }\n");
        for i in 0..arity {
            code.push_str(&format!(
                "            seed = splitmix64(seed);\n\
                 \x20           let a{i} = vals_{i}[(seed as usize) % vals_{i}.len()];\n"
            ));
        }
        code.push_str(&format!(
            "            {binds}\n\
             \x20           {pre_guard}\n\
             \x20           if let Err(e) = catch_unwind(AssertUnwindSafe(|| {{ let result = {fname}({}); let _ = result; {post_checks}}})) {{\n\
             \x20               println!(\"COUNTEREXAMPLE\\t{fname}\\t{fmt_str}\\t{{}}\", extract_panic(e));\n\
             \x20               hit = true;\n\
             \x20           }}\n",
            call_args.join(", ")
        ));
        code.push_str("        }\n");
    }

    code.push_str("    }\n");
    code
}
