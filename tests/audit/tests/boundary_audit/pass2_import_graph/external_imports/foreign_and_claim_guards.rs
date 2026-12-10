// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Foreign-import header and empty `reqConsts` guards in Pass 2.

use super::*;

fn compile_trusted_boundary_into(checker: &mut Checker, tb_lib: &Path) {
    fs::create_dir_all(tb_lib.join("TrustedBoundary")).unwrap();
    let inspector_path = checker.admitted().unwrap().inspector.clone();
    let control_dir = inspector_path.parent().unwrap().to_path_buf();
    let tb_path = env::join_paths([tb_lib]).unwrap();
    for rel in cargo_anneal::bundle::TRUSTED_BOUNDARY_SUBMODULES {
        let leaf = rel
            .strip_prefix("trusted/audit/TrustedBoundary/")
            .and_then(|s| s.strip_suffix(".lean"))
            .unwrap();
        let src = control_dir.join("TrustedBoundary").join(format!("{leaf}.lean"));
        let out = tb_lib.join("TrustedBoundary").join(format!("{leaf}.olean"));
        checker
            .process_with_path(
                &format!("compile-TrustedBoundary.{leaf}"),
                &[
                    "-j1".to_string(),
                    "-M4096".to_string(),
                    "-t0".to_string(),
                    "-R".to_string(),
                    control_dir.to_string_lossy().into_owned(),
                    "-o".to_string(),
                    out.to_string_lossy().into_owned(),
                    src.to_string_lossy().into_owned(),
                ],
                Some(&tb_path),
            )
            .unwrap();
    }
    let tb_olean = tb_lib.join("TrustedBoundary.olean");
    checker
        .process_with_path(
            "compile-TrustedBoundary",
            &[
                "-j1".to_string(),
                "-M4096".to_string(),
                "-t0".to_string(),
                "-R".to_string(),
                control_dir.to_string_lossy().into_owned(),
                "-o".to_string(),
                tb_olean.to_string_lossy().into_owned(),
                inspector_path.to_string_lossy().into_owned(),
            ],
            Some(&tb_path),
        )
        .unwrap();
}

pub(super) fn assert_foreign_import_and_empty_req_consts_rejected(
    checker: &mut Checker,
    stage: &Path,
) {
    // 6. `checkHeaderImports` defensive `"foreign import"` rejection on a
    // `ModuleData` whose header imports a module absent from `roles`.
    let tb_lib = stage.join("tb-lib");
    compile_trusted_boundary_into(checker, &tb_lib);
    let driver = stage.join("check_foreign_import.lean");
    fs::write(
        &driver,
        "import TrustedBoundary\n\
         open TrustedBoundary\n\
         #eval show IO Unit from do\n\
           let roles : Std.HashMap Lean.Name RepoOrigin := {}\n\
           let md : Lean.ModuleData := {\n\
             isModule := false\n\
             imports := #[{ module := `Unlisted.Ghost }]\n\
             constNames := #[]\n\
             constants := #[]\n\
             extraConstNames := #[]\n\
             entries := #[]\n\
           }\n\
           checkHeaderImports roles `Trusted.Forged (.repo (.trusted .vetted)) \
             md RepoOrigin.importViolation?\n",
    )
    .unwrap();
    let tb_path = env::join_paths([&tb_lib]).unwrap();
    let err_foreign_imp = checker
        .process_with_path(
            "check-foreign-import",
            &["-j1".to_string(), "-M4096".to_string(), driver.to_string_lossy().into_owned()],
            Some(&tb_path),
        )
        .unwrap_err();
    assert!(
        err_foreign_imp.message.contains("policy:foreign import Unlisted.Ghost in Trusted.Forged"),
        "expected checkHeaderImports foreign-import rejection, got: {err_foreign_imp}"
    );

    // 7. `requireClaimProof` rejects an empty `reqConsts` list at runtime
    // with policy exit code `1`.
    let driver_req = stage.join("check_empty_req_consts.lean");
    fs::write(
        &driver_req,
        "import TrustedBoundary\n\
         open TrustedBoundary\n\
         #eval show IO Unit from do\n\
           let env ← Lean.mkEmptyEnvironment\n\
           let locals : Std.HashMap Lean.Name Lean.ConstantInfo := {}\n\
           requireClaimProof env locals `Trusted.Correspondence \
             `Anneal.MirCorrespondenceProof `Trusted.Correspondence.EmptyReq \
             none `Anneal.MirCorrespondenceProof.empty_req []\n",
    )
    .unwrap();
    let err_empty_req = checker
        .process_with_path(
            "check-empty-req-consts",
            &["-j1".to_string(), "-M4096".to_string(), driver_req.to_string_lossy().into_owned()],
            Some(&tb_path),
        )
        .unwrap_err();
    assert!(
        err_empty_req.message.contains(
            "policy:claim Trusted.Correspondence.EmptyReq requires a non-empty required-constants list"
        ),
        "expected requireClaimProof empty reqConsts rejection, got: {err_empty_req}"
    );
}

#[test]
fn check_header_imports_role_pairs_edge_and_claim_proof_guards() {
    let fix = TempFixture::new(None);
    let mut checker = fix.checker();
    checker.set_require_mir_wp(false);
    checker.run().unwrap();

    let stage = checker.stage().to_path_buf();
    let tb_lib = stage.join("tb-lib");
    compile_trusted_boundary_into(&mut checker, &tb_lib);

    // Compile tiny claim/proof modules so `requireClaimProof` sees real
    // `getModuleIdxFor?` origins across `OtherMod`/`ClaimMod`/`ProofMod`.
    let mod_src = stage.join("src/claim-mods");
    let mods: [(&str, &[&str], &str); 3] = [
        (
            "OtherMod",
            &[],
            "prelude\nimport Init.Core\nnamespace OtherMod\ndef req : Nat := 1\n\
             def claim : Prop := True\ntheorem proof : True := True.intro\nend OtherMod\n",
        ),
        (
            "ClaimMod",
            &["OtherMod"],
            "prelude\nimport Init.Core\nimport OtherMod\nnamespace ClaimMod\n\
             def okClaim : Prop := OtherMod.req = OtherMod.req\n\
             def argClaim (_ : Nat) : Prop := OtherMod.req = OtherMod.req\n\
             def missingReq : Prop := True\n\
             def polyClaim.{u} : Prop := Sort u = Sort u\n\
             def nonProp : Nat := 1\n\
             theorem thmAsClaim : True := True.intro\nend ClaimMod\n",
        ),
        (
            "ProofMod",
            &["ClaimMod"],
            "prelude\nimport Init.Core\nimport ClaimMod\nnamespace ProofMod\n\
             theorem okProof : ClaimMod.okClaim := rfl\n\
             theorem okArgProof : ClaimMod.argClaim OtherMod.req := rfl\n\
             def defnAsProof : Prop := True\n\
             theorem polyProof.{u} : Sort u = Sort u := rfl\n\
             theorem wrongType : True := True.intro\nend ProofMod\n",
        ),
    ];
    for (m, imps, body) in mods {
        compile_forged_module(&mut checker, &mod_src, &tb_lib, imps, m, body);
    }

    let driver = stage.join("check_all_guards.lean");
    fs::write(
        &driver,
        r#"import TrustedBoundary
import ProofMod
open TrustedBoundary
def mustFail (label : String) (needle : String) (act : IO Unit) : IO Unit := do
  let failed ← try
    act
    pure false
  catch e =>
    let msg := e.toString
    if msg.startsWith "policy:" && (msg.splitOn needle).length > 1 then
      pure true
    else
      throw <| IO.userError s!"{label}: unexpected error: {msg}"
  unless failed do
    throw <| IO.userError s!"{label}: expected failure containing '{needle}', got ok"

def runAll (env : Lean.Environment) : IO Unit := do
  let cRoles : Std.HashMap Lean.Name CorrOrigin := ({} : Std.HashMap Lean.Name CorrOrigin)
    |>.insert `F .foundation |>.insert `SF .sysrootFoundation |>.insert `VM .vendorMiri
    |>.insert `V (.repo (.trusted .vetted))
    |>.insert `C (.repo (.trusted (.candidate `mir_ast)))
    |>.insert `T (.repo .theory)
  let rRoles : Std.HashMap Lean.Name RepoOrigin := ({} : Std.HashMap Lean.Name RepoOrigin)
    |>.insert `F .foundation |>.insert `V (.repo (.trusted .vetted))
    |>.insert `C (.repo (.trusted (.candidate `mir_ast)))
    |>.insert `T (.repo .theory)
  let mkMd (imps : Array Lean.Name) : Lean.ModuleData := {
    isModule := false, imports := imps.map fun m => { module := m },
    constNames := #[], constants := #[], extraConstNames := #[], entries := #[] }

  -- Positive header-import paths (`checkHeaderImports` + role pairs).
  checkHeaderImports cRoles `V (.repo (.trusted .vetted)) (mkMd #[`F, `V]) CorrOrigin.importViolation?
  checkHeaderImports cRoles `C (.repo (.trusted (.candidate `mir_ast))) (mkMd #[`F, `SF, `VM, `V, `C]) CorrOrigin.importViolation?
  checkHeaderImports rRoles `C (.repo (.trusted (.candidate `mir_ast))) (mkMd #[`F, `V, `C]) RepoOrigin.importViolation?
  checkHeaderImports rRoles `T (.repo .theory) (mkMd #[`F, `V, `C, `T]) RepoOrigin.importViolation?

  -- Untested `CorrOrigin.importViolation?` and `RepoOrigin.importViolation?` rejections.
  let mustC m src imp msg := mustFail msg msg <| checkHeaderImports cRoles m src (mkMd #[imp]) CorrOrigin.importViolation?
  let mustR m src imp msg := mustFail msg msg <| checkHeaderImports rRoles m src (mkMd #[imp]) RepoOrigin.importViolation?
  mustC `F .foundation `SF "foundation module F cannot import SF"
  mustC `V (.repo (.trusted .vetted)) `SF "vetted module V cannot import non-foundation module SF"
  mustC `V (.repo (.trusted .vetted)) `VM "vetted module V cannot import non-foundation module VM"
  mustC `V (.repo (.trusted .vetted)) `C "vetted module V cannot import candidate:mir_ast module C"
  mustC `C (.repo (.trusted (.candidate `mir_ast))) `T "Trusted module C cannot import non-Trusted module T"
  mustR `F .foundation `C "foundation module F cannot import C"
  mustR `V (.repo (.trusted .vetted)) `C "vetted module V cannot import candidate:mir_ast module C"
  mustR `V (.repo (.trusted .vetted)) `T "Trusted module V cannot import non-Trusted module T"

  -- Untested `CorrOrigin.edgeViolation?` and `RepoOrigin.edgeViolation?` assertions.
  let assertSome (lbl needle : String) (res : Option String) : IO Unit := do
    match res with
    | some msg =>
      unless (msg.splitOn needle).length > 1 do
        throw <| IO.userError s!"{lbl}: expected '{needle}', got '{msg}'"
    | none => throw <| IO.userError s!"{lbl}: expected violation, got none"
  assertSome "ce-f-sf" "authority violation" (CorrOrigin.edgeViolation? `c .foundation `d `SF .sysrootFoundation)
  assertSome "ce-sf-vm" "authority violation" (CorrOrigin.edgeViolation? `c .sysrootFoundation `d `VM .vendorMiri)
  assertSome "ce-vm-r" "authority violation" (CorrOrigin.edgeViolation? `c .vendorMiri `d `V (.repo (.trusted .vetted)))
  assertSome "ce-v-sf" "non-foundation" (CorrOrigin.edgeViolation? `c (.repo (.trusted .vetted)) `d `SF .sysrootFoundation)
  assertSome "ce-v-c" "candidate:mir_ast" (CorrOrigin.edgeViolation? `c (.repo (.trusted .vetted)) `d `C (.repo (.trusted (.candidate `mir_ast))))
  assertSome "ce-c-t" "non-Trusted" (CorrOrigin.edgeViolation? `c (.repo (.trusted (.candidate `mir_ast))) `d `T (.repo .theory))
  assertSome "re-f-c" "authority violation" (RepoOrigin.edgeViolation? `c .foundation `d `C (.repo (.trusted (.candidate `mir_ast))))
  assertSome "re-v-c" "candidate:mir_ast" (RepoOrigin.edgeViolation? `c (.repo (.trusted .vetted)) `d `C (.repo (.trusted (.candidate `mir_ast))))
  assertSome "re-c-t" "non-Trusted" (RepoOrigin.edgeViolation? `c (.repo (.trusted (.candidate `mir_ast))) `d `T (.repo .theory))

  -- All `requireClaimProof` positive and negative branches.
  let mut locals : Std.HashMap Lean.Name Lean.ConstantInfo := {}
  for (n, ci) in env.constants.toList do
    locals := locals.insert n ci
  requireClaimProof env locals `ClaimMod `ProofMod `ClaimMod.okClaim none `ProofMod.okProof [`OtherMod.req]
  requireClaimProof env locals `ClaimMod `ProofMod `ClaimMod.argClaim (some `OtherMod.req) `ProofMod.okArgProof [`OtherMod.req]
  let chkC c a? p msg := mustFail msg msg <| requireClaimProof env locals `ClaimMod `ProofMod c a? p [`OtherMod.req]
  chkC `ClaimMod.Missing none `ProofMod.okProof "missing required claim ClaimMod.Missing"
  chkC `ClaimMod.thmAsClaim none `ProofMod.okProof "expected ClaimMod.thmAsClaim to be a definition"
  chkC `ClaimMod.polyClaim none `ProofMod.okProof "claim ClaimMod.polyClaim must have no universe parameters"
  chkC `OtherMod.claim none `ProofMod.okProof "expected OtherMod.claim to be defined in ClaimMod, found OtherMod"
  chkC `ClaimMod.nonProp none `ProofMod.okProof "expected ClaimMod.nonProp to have type Prop"
  chkC `ClaimMod.missingReq none `ProofMod.okProof "claim ClaimMod.missingReq body must reference OtherMod.req"
  chkC `ClaimMod.okClaim none `ProofMod.Missing "missing required theorem ProofMod.Missing"
  chkC `ClaimMod.okClaim none `ProofMod.defnAsProof "expected ProofMod.defnAsProof to be a theorem"
  chkC `ClaimMod.okClaim none `ProofMod.polyProof "theorem ProofMod.polyProof must have no universe parameters"
  chkC `ClaimMod.okClaim none `OtherMod.proof "expected OtherMod.proof to be defined in ProofMod, found OtherMod"
  chkC `ClaimMod.okClaim none `ProofMod.wrongType "theorem ProofMod.wrongType must prove ClaimMod.okClaim directly"
  chkC `ClaimMod.argClaim (some `OtherMod.req) `ProofMod.wrongType "theorem ProofMod.wrongType must prove ClaimMod.argClaim OtherMod.req directly"

#eval show Lean.Elab.Command.CommandElabM Unit from do
  runAll (← Lean.getEnv)
"#,
    )
    .unwrap();

    let tb_path = env::join_paths([&tb_lib]).unwrap();
    let args = ["-j1".into(), "-M4096".into(), driver.to_string_lossy().into_owned()];
    checker.process_with_path("check-all-guards", &args, Some(&tb_path)).unwrap();
}
