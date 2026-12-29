//! Nonce-tagged Lean 4 driver for the two-environment Challenge vs Solution check.
//!
//! The elaboration program lives here so the comparator module stays the Rust
//! orchestrator: scan, hash, parse, and run.

use super::{require_lean_ident, ComparatorConfig};

/// Generate a nonce-tagged Lean 4 driver checking Challenge vs Solution declarations in two
/// separate Lean `Environment`s. Rejects non-identifier names, enforces non-circularity,
/// Challenge ownership, strict declaration kinds, structural universe/binder-alpha equality
/// of types and definition values, non-trivial bound non-vacuity witnesses (no `False`
/// hypotheses and no `True`/`PUnit`/`Unit` types), and `Lean.collectAxioms` on every entry
/// in `solution_module`.
pub fn comparator_lean_driver(config: &ComparatorConfig, nonce: &str) -> Result<String, String> {
    require_lean_ident("challenge_module", &config.challenge_module)?;
    require_lean_ident("solution_module", &config.solution_module)?;
    for name in &config.theorem_names {
        require_lean_ident("theorem", name)?;
    }
    for name in &config.definition_names {
        require_lean_ident("definition", name)?;
    }
    for name in &config.require_non_vacuity {
        require_lean_ident("non_vacuity", name)?;
    }

    let mut body = String::new();
    body.push_str("import Lean\n");
    body.push_str("open Lean\n\n");
    body.push_str(
        r#"private def canonExprLevelParams (lparams : List Name) (e : Expr) : Expr :=
  let dummyLevels := (List.range lparams.length).map fun i => Level.param (Name.mkSimple s!"_u{i}")
  e.instantiateLevelParams lparams dummyLevels

private partial def exprAlphaEq : Expr → Expr → Bool
  | .mdata _ a, b => exprAlphaEq a b
  | a, .mdata _ b => exprAlphaEq a b
  | .bvar i, .bvar j => i == j
  | .fvar a, .fvar b => a == b
  | .sort u, .sort v => u.normalize == v.normalize
  | .const n1 ls1, .const n2 ls2 =>
    n1 == n2 && ls1.length == ls2.length &&
      (ls1.zip ls2).all fun (a, b) => a.normalize == b.normalize
  | .app f1 a1, .app f2 a2 => exprAlphaEq f1 f2 && exprAlphaEq a1 a2
  | .lam _ t1 b1 bi1, .lam _ t2 b2 bi2 => bi1 == bi2 && exprAlphaEq t1 t2 && exprAlphaEq b1 b2
  | .forallE _ t1 b1 bi1, .forallE _ t2 b2 bi2 => bi1 == bi2 && exprAlphaEq t1 t2 && exprAlphaEq b1 b2
  | .letE _ t1 v1 b1 _, .letE _ t2 v2 b2 _ => exprAlphaEq t1 t2 && exprAlphaEq v1 v2 && exprAlphaEq b1 b2
  | .lit a, .lit b => a == b
  | .proj s1 i1 e1, .proj s2 i2 e2 => s1 == s2 && i1 == i2 && exprAlphaEq e1 e2
  | _, _ => false

private partial def hasFalseHyp : Expr → Bool
  | .mdata _ b => hasFalseHyp b
  | .forallE _ dom body _ =>
    match dom.consumeMData with
    | .const ``False _ => true
    | _ => hasFalseHyp body
  | _ => false

private partial def isTrivialWitnessType : Expr → Bool
  | .mdata _ b => isTrivialWitnessType b
  | .forallE _ _ b _ => isTrivialWitnessType b
  | .const nm _ => nm == ``True || nm == ``PUnit || nm == ``Unit
  | _ => false

private def collectSortedAxioms (env : Environment) (nm : Name) : IO (List String) := do
  let ctx : Core.Context := { fileName := "<omega_comparator>", fileMap := default }
  let st : Core.State := { env := env }
  match ← ((Core.CoreM.run (Lean.collectAxioms nm) ctx st).toBaseIO) with
  | .ok (axs, _) => return (axs.qsort Name.lt).toList.map toString
  | .error e => throw (IO.userError (← e.toMessageData.toString))

private def resolveTargetNames (envCh envSol : Environment) (chIdx : ModuleIdx) (chMod solMod nm : Name) : IO (Name × ConstantInfo × Name × ConstantInfo) := do
  let qCh := if chMod.isPrefixOf nm then nm else chMod ++ nm
  let qSol := if solMod.isPrefixOf nm then nm else solMod ++ nm
  let (chName, cCh) ←
    match envCh.find? nm with
    | some ci =>
      if envCh.getModuleIdxFor? nm == some chIdx then pure (nm, ci)
      else throw (IO.userError s!"declaration `{nm}` is not owned by challenge module")
    | none =>
      match envCh.find? qCh with
      | some ci =>
        if envCh.getModuleIdxFor? qCh == some chIdx then pure (qCh, ci)
        else throw (IO.userError s!"declaration `{qCh}` is not owned by challenge module")
      | none => throw (IO.userError s!"missing declaration in challenge: {nm}")
  let solCand := if chName == nm then nm else qSol
  let (solName, cSol) ←
    match envSol.find? solCand with
    | some ci => pure (solCand, ci)
    | none =>
      match envSol.find? nm with
      | some ci => pure (nm, ci)
      | none => throw (IO.userError s!"missing declaration in solution: {solCand}")
  return (chName, cCh, solName, cSol)

private def checkTheoremPair (envCh envSol : Environment) (chIdx : ModuleIdx) (chMod solMod nm : Name) : IO (List String) := do
  let (_chName, cCh, solName, cSol) ← resolveTargetNames envCh envSol chIdx chMod solMod nm
  let .thmInfo thCh := cCh
    | throw (IO.userError s!"challenge `{nm}` is not a theorem declaration")
  let .thmInfo thSol := cSol
    | throw (IO.userError s!"solution `{nm}` is not a theorem declaration")
  if thCh.levelParams.length != thSol.levelParams.length then
    throw (IO.userError s!"theorem `{nm}` universe arity mismatch")
  let tCh := canonExprLevelParams thCh.levelParams thCh.type
  let tSol := canonExprLevelParams thSol.levelParams thSol.type
  if !exprAlphaEq tCh tSol then
    throw (IO.userError s!"theorem `{nm}` type does not match challenge")
  collectSortedAxioms envSol solName

private def checkDefPair (envCh envSol : Environment) (chIdx : ModuleIdx) (chMod solMod nm : Name) : IO (List String) := do
  let (_chName, cCh, solName, cSol) ← resolveTargetNames envCh envSol chIdx chMod solMod nm
  let .defnInfo dCh := cCh
    | throw (IO.userError s!"challenge `{nm}` is not a definition")
  let .defnInfo dSol := cSol
    | throw (IO.userError s!"solution `{nm}` is not a definition")
  if dCh.levelParams.length != dSol.levelParams.length then
    throw (IO.userError s!"definition `{nm}` universe arity mismatch")
  if dCh.safety != dSol.safety then
    throw (IO.userError s!"definition `{nm}` safety mismatch")
  let tCh := canonExprLevelParams dCh.levelParams dCh.type
  let tSol := canonExprLevelParams dSol.levelParams dSol.type
  if !exprAlphaEq tCh tSol then
    throw (IO.userError s!"definition `{nm}` type does not match challenge")
  let vCh := canonExprLevelParams dCh.levelParams dCh.value
  let vSol := canonExprLevelParams dSol.levelParams dSol.value
  if !exprAlphaEq vCh vSol then
    throw (IO.userError s!"definition `{nm}` value does not match challenge")
  collectSortedAxioms envSol solName

private def checkNonVacuityPair (envCh envSol : Environment) (chIdx : ModuleIdx) (chMod solMod nm : Name) : IO (List String) := do
  let (_chName, cCh, solName, cSol) ← resolveTargetNames envCh envSol chIdx chMod solMod nm
  if isTrivialWitnessType cCh.type then
    throw (IO.userError s!"non-vacuity witness `{nm}` has trivial True/Unit type")
  if hasFalseHyp cCh.type then
    throw (IO.userError s!"non-vacuity witness `{nm}` has vacuous False hypothesis")
  match cSol with
  | .thmInfo _ | .defnInfo _ => pure ()
  | _ => throw (IO.userError s!"non-vacuity witness `{nm}` in solution must be theorem or def")
  if cCh.levelParams.length != cSol.levelParams.length then
    throw (IO.userError s!"non-vacuity witness `{nm}` universe arity mismatch")
  let tCh := canonExprLevelParams cCh.levelParams cCh.type
  let tSol := canonExprLevelParams cSol.levelParams cSol.type
  if !exprAlphaEq tCh tSol then
    throw (IO.userError s!"non-vacuity witness `{nm}` type does not match challenge")
  if hasFalseHyp tSol then
    throw (IO.userError s!"non-vacuity witness `{nm}` in solution has vacuous False hypothesis")
  collectSortedAxioms envSol solName

"#,
    );
    body.push_str("def main : IO Unit := do\n");
    body.push_str("  initSearchPath (← findSysroot)\n");
    body.push_str(&format!(
        "  let envCh ← importModules #[{{ module := `{0} }}] {{}} 0\n",
        config.challenge_module
    ));
    body.push_str(&format!(
        "  let envSol ← importModules #[{{ module := `{0} }}] {{}} 0\n",
        config.solution_module
    ));
    body.push_str(&format!(
        "  let some chIdx := envCh.getModuleIdx? `{}\n    | throw (IO.userError \"challenge module missing\")\n",
        config.challenge_module
    ));
    body.push_str(&format!(
        "  let some _solIdx := envSol.getModuleIdx? `{}\n    | throw (IO.userError \"solution module missing\")\n",
        config.solution_module
    ));
    body.push_str(&format!(
        "  if (envSol.getModuleIdx? `{}).isSome then\n    throw (IO.userError \"solution module must not import challenge module\")\n",
        config.challenge_module
    ));
    for (idx, thm) in config.theorem_names.iter().enumerate() {
        body.push_str(&format!(
            "  let axs_thm_{idx} ← checkTheoremPair envCh envSol chIdx `{0} `{1} `{thm}\n  IO.println s!\"{nonce}\\tTHM\\t{thm}\\t{{\",\".intercalate axs_thm_{idx}}}\"\n",
            config.challenge_module, config.solution_module
        ));
    }
    for (idx, defn) in config.definition_names.iter().enumerate() {
        body.push_str(&format!(
            "  let axs_def_{idx} ← checkDefPair envCh envSol chIdx `{0} `{1} `{defn}\n  IO.println s!\"{nonce}\\tDEF\\t{defn}\\t{{\",\".intercalate axs_def_{idx}}}\"\n",
            config.challenge_module, config.solution_module
        ));
    }
    for (idx, witness) in config.require_non_vacuity.iter().enumerate() {
        body.push_str(&format!(
            "  let axs_nv_{idx} ← checkNonVacuityPair envCh envSol chIdx `{0} `{1} `{witness}\n  IO.println s!\"{nonce}\\tNV\\t{witness}\\t{{\",\".intercalate axs_nv_{idx}}}\"\n",
            config.challenge_module, config.solution_module
        ));
    }
    body.push_str(&format!("  IO.println s!\"{nonce}\\tEND\\tOK\"\n"));
    body.push_str("\n#eval main\n");
    Ok(body)
}
