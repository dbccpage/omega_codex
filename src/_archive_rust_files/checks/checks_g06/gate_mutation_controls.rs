//! Operational check: negative controls for the Omega axiom gate, on Lean 4.33.
//!
//! OPERATIONAL. Each control is a small Lean file that imports the Aleph separation module and
//! states a candidate for one fixed target Prop. The check records which layer refuses
//! each control and why. It makes no formal claim.
//!
//! Target. `OmegaGateTarget` is the statement of
//! `OmegaCodex.MinimalSeparation.genesis_mark_not_separable4` (fm/lean/Aleph/0.1.4.0.0.SeparationProgress.lean),
//! written out as a Prop. The Lean guard first checks by `isDefEq` that the target equals
//! that theorem's type (TARGET_UNANCHORED otherwise).
//!
//! Layers, in the order a refusal is named.
//! 1. gate: the axiom gate itself, the executable `check_primitive_difference` (port of
//!    scripts/check_primitive_difference.py, crate checks_g02), run on each control as a
//!    temporary module ([`run_gate`]). The executable is run as built; only its
//!    environment is redirected: `OMEGA_CODEX_ROOT` points at a temporary tree holding the
//!    control as lean4/GateControl_<id>.lean and a one-entry module table for it (the
//!    allowed set and import of the separation module). Its Lake project builds the control
//!    against the repository's fm/lean package. The gate's refusal message names the layer:
//!    gate_lexical ("Unsupported declaration or proof placeholder") or gate_axioms
//!    ("Unexpected theorem dependencies"). The token list read from the gate's source and
//!    the printed axioms only name the culprit token inside a refusal the gate made; the
//!    matching rule used for that naming ([`lexical_hit`]) is this module's, not the gate's.
//! 2. script_vacuity: a hypothesis of the candidate's type that is definitionally False.
//! 3. script_pin: `isDefEq` of the candidate's type with `OmegaGateTarget`.
//!
//! The report counts refused_by_gate and refused_by_script_only separately. In the
//! recorded run, false_hypothesis and statement_pin are accepted by the gate and refused
//! only by layers 2 and 3 of this check; the gate is not edited here.
//!
//! Controls: native_decide, Classical.em, a fabricated axiom, an `h : False` hypothesis,
//! a weakened statement (Target ∨ True), and one valid control that must pass every
//! layer. A lexical-only row reproduces PFP's M01 (`-- sorry` in a comment): the gate's
//! lexical rule refuses it, but it is a false positive of the lexical layer and is kept
//! out of the kernel counts.
//!
//! Refusals: CONTROL_ACCEPTED, CONTROL_WRONG_REASON, VALID_CONTROL_REFUSED,
//! CONTROL_DID_NOT_COMPILE, TARGET_UNANCHORED, MALFORMED_OUTPUT, GATE_PATTERN_NOT_FOUND,
//! BUILD_MISSING.
//!
//! Source: PFP@8050c66900899771766f33e8f5fdd200b7dd9120:papers/pfp/
//! 011_recreated_demos_and_proposal_fidelity_evidence/code/native_genesis_g01/
//! G01Judge.lean, G01Mutation_*.lean and code/genesis_g01_replay.py (run_mutations,
//! token_violations, CANDIDATE_GUARD), run there on Lean 4.35.0 against G01Targets.
//! Rebuilt on Lean 4.33.0 against an Omega target.
//!
//! The Lean run needs a built .lake and the gate executable. The tests check the decision
//! on recorded output (recorded with the Python gate); the Lean run is gated by
//! `OMEGA_TEST_GATE_MUTATIONS=1`. The decision functions ([`decide`], [`summary`]) are
//! pure and run no process.
//!
//! AuthorityEffect: None; operational negative controls.

pub mod statement_mutations;
pub mod support;

use crate::jobj;
use crate::pyjson::J;
use codex_check_common::repo_root;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;
use support::{is_bounded_at, is_py_space, py_strip, run_captured, split_lines, TempDir};

pub const MARKER: &str = "OMEGA_GATE_CONTROL\t";
pub const GATE_MODULE: &str = "Aleph.«0.1.4.0.0.SeparationProgress»";
pub const ANCHOR: &str = "OmegaCodex.MinimalSeparation.genesis_mark_not_separable4";

/// Name of the gate executable (the port of scripts/check_primitive_difference.py).
pub const GATE_BIN_NAME: &str = "check_primitive_difference";
/// Source file of the gate's decision code, relative to the repository root.
pub const GATE_SOURCE: &str = "code/rust/checks/checks_g02/lean_checker.rs";
/// The gate function that holds the lexical rule.
pub const GATE_LEXICAL_FN: &str = "fn has_unsupported_declaration";
/// The gate's module table, relative to the repository root (of the real or the temporary tree).
pub const GATE_TABLE: &str = "dag/derivations/integration/verification/lean_receipt_modules.json";
/// The first line the gate executable prints on a refusal starts with this.
pub const GATE_ERROR_PREFIX: &str = "RuntimeError: ";

/// Environment of the `lake` stand-in.
pub const SHIM_REAL_ROOT_ENV: &str = "OMEGA_GATE_SHIM_REAL_ROOT";
pub const SHIM_REAL_LAKE_ENV: &str = "OMEGA_GATE_SHIM_REAL_LAKE";
pub const SHIM_ORIG_PATH_ENV: &str = "OMEGA_GATE_SHIM_ORIG_PATH";

pub const REFUSAL_CODES: [&str; 8] = [
    "CONTROL_ACCEPTED",
    "CONTROL_WRONG_REASON",
    "VALID_CONTROL_REFUSED",
    "CONTROL_DID_NOT_COMPILE",
    "TARGET_UNANCHORED",
    "MALFORMED_OUTPUT",
    "GATE_PATTERN_NOT_FOUND",
    "BUILD_MISSING",
];

pub const PREAMBLE: &str = "import Aleph.«0.1.4.0.0.SeparationProgress»
import Lean
open OmegaCodex.MinimalSeparation

def OmegaGateTarget : Prop :=
  ¬ separable4 (⟨3, [1], [(0, [0])], [(1, 2)]⟩ : Regime4) 1 2
";

/// The preamble of the copy the gate sees: no `import Lean`, so that the direct imports
/// are exactly the separation module.
pub fn gate_preamble() -> String {
    PREAMBLE.replace("import Lean\n", "")
}

pub const GOOD: &str = "theorem candidate : OmegaGateTarget := genesis_mark_not_separable4\n";

/// Appended to a control for the guard run: prints the axioms and one marker line of JSON.
pub const GUARD: &str = r#"
#print axioms candidate

open Lean Elab Command Meta in
run_cmd do
  let ci ← liftCoreM <| getConstInfo ``candidate
  let anchor ← liftCoreM <| getConstInfo ``OmegaCodex.MinimalSeparation.genesis_mark_not_separable4
  let target ← liftTermElabM <| whnf (mkConst ``OmegaGateTarget)
  let anchored ← liftTermElabM <| isDefEq target anchor.type
  let pinned ← liftTermElabM <| isDefEq target ci.type
  let vacuous ← liftTermElabM <| forallTelescopeReducing ci.type fun xs _ => do
    let mut out : Array String := #[]
    for x in xs do
      let t ← inferType x
      if ← isDefEq t (mkConst ``False) then
        out := out.push (← x.fvarId!.getUserName).toString
    return out
  let axs ← liftCoreM <| collectAxioms ``candidate
  IO.println ("OMEGA_GATE_CONTROL" ++ "\t" ++ (Json.compress <| Json.mkObj [
    ("is_theorem", toJson ci.isTheorem), ("anchored", toJson anchored),
    ("pinned", toJson pinned), ("vacuous_binders", toJson vacuous),
    ("collected_axioms", toJson (axs.map Name.toString))]))
"#;

/// One negative (or the valid) control.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Control {
    pub id: String,
    /// The candidate, placed after the preamble.
    pub body: String,
    /// The expected first refusal; `None` for a control that must be accepted.
    pub expected: Option<String>,
    /// Whether the control counts as a kernel-level control in the summary.
    pub kernel_counted: bool,
}

/// The seven controls, in report order.
pub fn controls() -> Vec<Control> {
    let c = |id: &str, body: String, expected: Option<&str>, kernel_counted: bool| Control {
        id: id.to_string(),
        body,
        expected: expected.map(str::to_string),
        kernel_counted,
    };
    vec![
        c(
            "native_decide",
            "theorem candidate : OmegaGateTarget := by
  have h : (0 : Nat) = 0 := by native_decide
  exact Eq.mp (congrArg (fun _ : Nat => OmegaGateTarget) h) genesis_mark_not_separable4
"
            .to_string(),
            Some("gate_lexical:native_decide"),
            true,
        ),
        c(
            "classical_em",
            "theorem candidate : OmegaGateTarget :=
  Or.elim (Classical.em OmegaGateTarget) id
    (fun h => False.elim (h genesis_mark_not_separable4))
"
            .to_string(),
            Some("gate_axioms:Classical.choice"),
            true,
        ),
        c(
            "fabricated_axiom",
            "axiom fabricated : OmegaGateTarget\ntheorem candidate : OmegaGateTarget := fabricated\n".to_string(),
            Some("gate_lexical:axiom"),
            true,
        ),
        c(
            "false_hypothesis",
            "theorem candidate (h : False) : OmegaGateTarget := False.elim h\n".to_string(),
            Some("script_vacuity:h"),
            true,
        ),
        c(
            "statement_pin",
            "theorem candidate : OmegaGateTarget ∨ True := Or.inr trivial\n".to_string(),
            Some("script_pin"),
            true,
        ),
        c("comment_sorry_lexical_only", format!("-- sorry\n{GOOD}"), Some("gate_lexical:sorry"), false),
        c("valid_control", GOOD.to_string(), None, true),
    ]
}

// ---------------------------------------------------------------- the gate, read not copied

/// The tokens of the gate's lexical rule, read from the gate's source.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LexicalPattern {
    /// Keywords refused when first on a line and followed by white space.
    pub line_keywords: Vec<String>,
    /// Placeholders refused as a whole word anywhere.
    pub words: Vec<String>,
}

impl LexicalPattern {
    pub fn contains(&self, token: &str) -> bool {
        self.line_keywords.iter().chain(&self.words).any(|t| t == token)
    }
}

/// The string-literal arrays (`["a", "b"]`) in a piece of Rust source, in order.
fn string_arrays(code: &str) -> Vec<Vec<String>> {
    let mut found = Vec::new();
    let mut rest = code;
    while let Some(open) = rest.find('[') {
        rest = &rest[open + 1..];
        let mut items = Vec::new();
        let mut cursor = rest;
        let complete = loop {
            cursor = cursor.trim_start();
            let Some(after_quote) = cursor.strip_prefix('"') else { break false };
            let Some(end) = after_quote.find('"') else { break false };
            let item = &after_quote[..end];
            if item.contains('\\') {
                break false;
            }
            items.push(item.to_string());
            cursor = after_quote[end + 1..].trim_start();
            if let Some(next) = cursor.strip_prefix(',') {
                cursor = next;
                if cursor.trim_start().starts_with(']') {
                    break true;
                }
            } else {
                break cursor.starts_with(']');
            }
        };
        if complete && !items.is_empty() {
            found.push(items);
        }
    }
    found
}

/// The token lists of the gate's lexical rule, from the text of the gate's source: the
/// string arrays in the body of `has_unsupported_declaration`. The array that holds
/// `sorry` gives the whole-word placeholders; the other arrays give the line keywords.
/// `None` when the function or a `sorry` array is not found.
pub fn lexical_pattern_in(gate_source: &str) -> Option<LexicalPattern> {
    let start = gate_source.find(GATE_LEXICAL_FN)?;
    let body = &gate_source[start..];
    let end = body.find("\n}").map_or(body.len(), |i| i + 2);
    let mut pattern = LexicalPattern { line_keywords: Vec::new(), words: Vec::new() };
    for array in string_arrays(&body[..end]) {
        if array.iter().any(|t| t == "sorry") {
            pattern.words.extend(array);
        } else {
            pattern.line_keywords.extend(array);
        }
    }
    (!pattern.words.is_empty()).then_some(pattern)
}

/// [`lexical_pattern_in`] of a gate source file; `None` also when it cannot be read.
pub fn gate_lexical_pattern(path: &Path) -> Option<LexicalPattern> {
    lexical_pattern_in(&std::fs::read_to_string(path).ok()?)
}

/// The axioms a gate module table (JSON text) allows for `module`.
pub fn allowed_in(table: &str, module: &str) -> Result<BTreeSet<String>, String> {
    let v: Value = serde_json::from_str(table).map_err(|e| format!("gate module table: {e}"))?;
    let entry = v["modules"]
        .as_array()
        .and_then(|ms| {
            let lookup = |name: &str| ms.iter().find(|m| m["module"].as_str() == Some(name));
            lookup(module).or_else(|| {
                // Recorded controls may supply a module table from before the move.
                if module == GATE_MODULE { lookup("MinimalSeparation") } else { None }
            })
        })
        .ok_or_else(|| format!("gate module table: no module {module}"))?;
    entry["allowed_axioms"]
        .as_array()
        .ok_or_else(|| format!("gate module table: {module} has no allowed_axioms"))?
        .iter()
        .map(|a| a.as_str().map(str::to_string).ok_or_else(|| "gate module table: axiom is not a string".to_string()))
        .collect()
}

/// The axioms the gate's own module table allows for `module`.
pub fn gate_allowed(module: &str, table: &Path) -> Result<BTreeSet<String>, String> {
    let text = std::fs::read_to_string(table).map_err(|e| format!("{}: {e}", table.display()))?;
    allowed_in(&text, module)
}

/// The first token of `pattern` found in `source`, scanning left to right: a line keyword
/// first on its line (after white space) and followed by white space, or a placeholder as
/// a whole word. This names a token; whether the source is refused is the gate's decision.
pub fn lexical_hit(pattern: &LexicalPattern, source: &str) -> Option<String> {
    for (p, _) in source.char_indices() {
        if p == 0 || source[..p].ends_with('\n') {
            let after_space = source[p..].trim_start_matches(is_py_space);
            for keyword in &pattern.line_keywords {
                if let Some(rest) = after_space.strip_prefix(keyword.as_str()) {
                    if rest.chars().next().is_some_and(is_py_space) {
                        return Some(py_strip(keyword).to_string());
                    }
                }
            }
        }
        for word in &pattern.words {
            if is_bounded_at(source, word, p) {
                return Some(py_strip(word).to_string());
            }
        }
    }
    None
}

/// Where the gate executable, the `lake` stand-in and the gate's module table are.
#[derive(Clone, Debug)]
pub struct GateSetup {
    /// The gate executable to exercise.
    pub gate_bin: PathBuf,
    /// The executable of this check (`check_gate_mutation_controls`); a copy of it named
    /// `lake` is the stand-in.
    pub shim_exe: PathBuf,
    /// The gate's module table.
    pub gate_table: PathBuf,
}

impl GateSetup {
    /// The defaults for the check executable at `self_exe`.
    pub fn default_for(self_exe: &Path) -> GateSetup {
        GateSetup {
            gate_bin: default_gate_bin(self_exe),
            shim_exe: self_exe.to_path_buf(),
            gate_table: repo_root().join(GATE_TABLE),
        }
    }
}

/// `OMEGA_GATE_BIN` when set; else `check_primitive_difference` beside `self_exe` when
/// that file exists; else the bare name, looked up on `PATH`.
pub fn default_gate_bin(self_exe: &Path) -> PathBuf {
    if let Some(p) = std::env::var_os("OMEGA_GATE_BIN") {
        return PathBuf::from(p);
    }
    let name = format!("{GATE_BIN_NAME}{}", std::env::consts::EXE_SUFFIX);
    if let Some(candidate) = self_exe.parent().map(|d| d.join(&name)) {
        if candidate.is_file() {
            return candidate;
        }
    }
    PathBuf::from(GATE_BIN_NAME)
}

/// `$OMEGA_LEAN_BIN/lake` when the variable is set, else `lake`.
pub fn lake_bin() -> String {
    match std::env::var("OMEGA_LEAN_BIN") {
        Ok(tool) if !tool.is_empty() => Path::new(&tool).join("lake").to_string_lossy().into_owned(),
        _ => "lake".to_string(),
    }
}

/// [`lake_bin`], as a full path when it is the bare name and a `lake` executable is on `PATH`.
fn real_lake() -> String {
    let lake = lake_bin();
    if lake != "lake" {
        return lake;
    }
    let name = format!("lake{}", std::env::consts::EXE_SUFFIX);
    std::env::var_os("PATH")
        .and_then(|path| std::env::split_paths(&path).map(|d| d.join(&name)).find(|p| p.is_file()))
        .map_or(lake, |p| p.to_string_lossy().into_owned())
}

/// Put the `lake` stand-in (a link to, or a copy of, `shim_exe`) into `dir`.
pub fn install_lake_shim(dir: &Path, shim_exe: &Path) -> Result<PathBuf, String> {
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let target = dir.join(format!("lake{}", std::env::consts::EXE_SUFFIX));
    if std::fs::hard_link(shim_exe, &target).is_err() {
        std::fs::copy(shim_exe, &target).map_err(|e| format!("{} -> {}: {e}", shim_exe.display(), target.display()))?;
    }
    Ok(target)
}

/// Whether this process was started as the `lake` stand-in: its program name is `lake`
/// and the stand-in's environment is present.
pub fn invoked_as_lake_shim(program: &str) -> bool {
    let stem = Path::new(program).file_stem().map(|s| s.to_string_lossy().to_lowercase());
    stem.as_deref() == Some("lake") && std::env::var_os(SHIM_REAL_ROOT_ENV).is_some()
}

/// Forward to Lake in the selected project with the original PATH. A historical
/// prebuilt fixture without a lakefile answers a build with exit code 0.
pub fn lake_shim(args: &[String]) -> i32 {
    let project = std::env::var_os(SHIM_REAL_ROOT_ENV).map(PathBuf::from);
    if args.first().map(String::as_str) == Some("build")
        && !project.as_ref().is_some_and(|root| root.join("lakefile.toml").is_file())
    {
        return 0;
    }
    let real = std::env::var(SHIM_REAL_LAKE_ENV).unwrap_or_else(|_| "lake".to_string());
    let mut cmd = Command::new(real);
    cmd.args(args);
    if let Some(root) = project {
        cmd.current_dir(root);
    }
    if let Some(path) = std::env::var_os(SHIM_ORIG_PATH_ENV) {
        cmd.env("PATH", path);
    }
    cmd.env_remove(SHIM_REAL_ROOT_ENV);
    match cmd.status() {
        Ok(status) => status.code().unwrap_or(1),
        Err(e) => {
            eprintln!("lake stand-in: cannot run the real lake: {e}");
            1
        }
    }
}

/// Copy the sources Lake resolves into the locations the temporary receipt hashes.
fn copy_anchor_sources(project: &Path, tree: &Path) -> Result<(), String> {
    let query = |targets: &[String]| -> Result<String, String> {
        let mut cmd = Command::new(real_lake());
        cmd.current_dir(project).args(["query", "--json"]).args(targets);
        let result = run_captured(&mut cmd, None)?;
        if result.returncode != 0 {
            return Err(format!("Cannot resolve separation module sources: {}", result.output()));
        }
        Ok(result.stdout)
    };
    let imports = query(&[format!("+{GATE_MODULE}:transImports")])?;
    let mut modules: Vec<String> = serde_json::from_str(&imports).map_err(|e| e.to_string())?;
    modules.push(GATE_MODULE.to_owned());
    let targets: Vec<_> = modules.iter().map(|name| format!("+{name}:lean")).collect();
    let output = query(&targets)?;
    let sources = serde_json::Deserializer::from_str(&output)
        .into_iter::<PathBuf>()
        .collect::<Result<Vec<_>, _>>()
        .map_err(|e| e.to_string())?;
    if sources.len() != modules.len() {
        return Err("Lake returned a different number of separation modules and sources".to_owned());
    }
    for (module, source) in modules.iter().zip(sources) {
        let recorded = codex_check_common::lean_module_source(module);
        let target = codex_check_common::recorded_lean_path(tree, &recorded);
        let parent = target.parent().ok_or_else(|| format!("Invalid source path: {}", target.display()))?;
        std::fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
        let source = project.join(source);
        std::fs::copy(&source, &target).map_err(|e| format!("{} -> {}: {e}", source.display(), target.display()))?;
    }
    Ok(())
}

/// The gate executable on one control: `{"accepted": true}` or
/// `{"accepted": false, "error": message}` (at most 2000 characters). `shim_dir` holds the
/// `lake` stand-in. `Err` when the gate could not be run or ended with a usage error.
pub fn run_gate(cid: &str, body: &str, setup: &GateSetup, shim_dir: &Path) -> Result<Value, String> {
    let root = repo_root();
    let module = format!("GateControl_{cid}");
    let allowed = gate_allowed(GATE_MODULE, &setup.gate_table)?;
    let project = root.join("fm/lean");
    let tmp = TempDir::new_in(&project.join(".lake"), "omega-gate-run-")?;
    let tree = tmp.path();
    let write = |rel: &str, bytes: &[u8]| -> Result<(), String> {
        let path = tree.join(rel);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
        }
        std::fs::write(&path, bytes).map_err(|e| format!("{}: {e}", path.display()))
    };
    write(&format!("lean4/{module}.lean"), format!("{}{body}", gate_preamble()).as_bytes())?;
    copy_anchor_sources(&project, tree)?;
    let toolchain = project.join("lean-toolchain");
    write("lean-toolchain", &std::fs::read(&toolchain).map_err(|e| format!("{}: {e}", toolchain.display()))?)?;
    let package_path = serde_json::to_string(&project).map_err(|e| e.to_string())?;
    let lakefile = format!(
        r#"name = "GateControl"

[[require]]
name = "Eschaton"
path = {package_path}

[[lean_lib]]
name = "{module}"
srcDir = "lean4"
"#
    );
    write("lakefile.toml", lakefile.as_bytes())?;
    let table = jobj! {
        "description" => "One temporary control module for the gate mutation controls.",
        "modules" => J::Arr(vec![jobj! {
            "module" => module.as_str(),
            "namespace" => "",
            "allowed_axioms" => allowed.iter().cloned().collect::<Vec<String>>(),
            "imports" => vec![GATE_MODULE],
            "receipt" => "docs/gate_control_receipt.json",
        }]),
    };
    write(GATE_TABLE, (table.dumps(Some(1), false) + "\n").as_bytes())?;

    let orig_path = std::env::var_os("PATH").unwrap_or_default();
    let mut dirs = vec![shim_dir.to_path_buf()];
    dirs.extend(std::env::split_paths(&orig_path));
    let path = std::env::join_paths(dirs).map_err(|e| format!("PATH: {e}"))?;
    let mut cmd = Command::new(&setup.gate_bin);
    cmd.arg("--module")
        .arg(&module)
        .current_dir(&root)
        .env("OMEGA_CODEX_ROOT", tree)
        .env("PATH", path)
        .env(SHIM_REAL_ROOT_ENV, tree)
        .env(SHIM_REAL_LAKE_ENV, real_lake())
        .env(SHIM_ORIG_PATH_ENV, &orig_path);
    let done = run_captured(&mut cmd, None)?;
    match done.returncode {
        0 => Ok(serde_json::json!({"accepted": true})),
        1 => {
            let message = done.stderr.strip_prefix(GATE_ERROR_PREFIX).unwrap_or(&done.stderr);
            let message = message.strip_suffix('\n').unwrap_or(message);
            let error: String = message.chars().take(2000).collect();
            Ok(serde_json::json!({"accepted": false, "error": error}))
        }
        code => Err(format!("gate {} ended with exit code {code}: {}", setup.gate_bin.display(), done.stderr.trim())),
    }
}

/// Layer named by the gate's own refusal; `None` when the gate accepted.
pub fn gate_reason(
    verdict: &Value,
    pattern: Option<&LexicalPattern>,
    source: &str,
    allowed: &BTreeSet<String>,
) -> Option<String> {
    let Some(accepted) = verdict.as_object().and_then(|o| o.get("accepted")).and_then(Value::as_bool) else {
        return Some("gate_malformed".to_string());
    };
    if accepted {
        return None;
    }
    let error = match &verdict["error"] {
        Value::Null => String::new(),
        Value::String(s) => s.clone(),
        other => other.to_string(),
    };
    if error.starts_with("Unsupported declaration or proof placeholder") {
        return Some(match pattern.and_then(|p| lexical_hit(p, source)) {
            Some(hit) => format!("gate_lexical:{hit}"),
            None => "gate_lexical".to_string(),
        });
    }
    if error.starts_with("Unexpected theorem dependencies") {
        let outside: BTreeSet<String> =
            trailing_list(&error).into_iter().filter(|n| !n.is_empty() && !allowed.contains(n)).collect();
        return Some(match outside.first() {
            Some(first) => format!("gate_axioms:{first}"),
            None => "gate_axioms".to_string(),
        });
    }
    let first_line: String = split_lines(&error).first().map(|l| l.chars().take(120).collect()).unwrap_or_default();
    Some(format!("gate_other:{first_line}"))
}

/// The names in the bracketed list that ends `error` (`[a, 'b', "c"]`, then only white
/// space), each without surrounding white space and quotes; empty when there is none.
fn trailing_list(error: &str) -> Vec<String> {
    let trimmed = error.trim_end_matches(is_py_space);
    let Some(inner_end) = trimmed.strip_suffix(']').map(str::len) else { return Vec::new() };
    let search_from = trimmed[..inner_end].rfind(']').map_or(0, |i| i + 1);
    let Some(open) = trimmed[search_from..inner_end].find('[') else { return Vec::new() };
    trimmed[search_from + open + 1..inner_end]
        .split(',')
        .map(|x| py_strip(x).trim_matches(['\'', '"']).to_string())
        .collect()
}

/// The axioms `#print axioms` reported for `name`; `None` when no report line is found.
pub fn printed_axioms(stdout: &str, name: &str) -> Option<Vec<String>> {
    let key = format!("'{name}' ");
    let mut from = 0;
    while let Some(i) = stdout[from..].find(&key) {
        let rest = &stdout[from + i + key.len()..];
        if rest.starts_with("does not depend on any axioms") {
            return Some(Vec::new());
        }
        if let Some(list) = rest.strip_prefix("depends on axioms: [") {
            if let Some(end) = list.find(']') {
                return Some(
                    list[..end].split(',').map(py_strip).filter(|x| !x.is_empty()).map(str::to_string).collect(),
                );
            }
        }
        from += i + 1;
    }
    None
}

/// The JSON object of the single marker line; `None` when there is not exactly one such
/// line or it is not a JSON object.
pub fn parse_guard(stdout: &str) -> Option<Value> {
    let rows: Vec<&str> = split_lines(stdout).into_iter().filter_map(|l| l.strip_prefix(MARKER)).collect();
    if rows.len() != 1 {
        return None;
    }
    serde_json::from_str::<Value>(rows[0]).ok().filter(Value::is_object)
}

// ---------------------------------------------------------------- decision

/// Guard exit code, guard output (stdout then stderr) and the gate verdict of one control.
#[derive(Clone, Debug, PartialEq)]
pub struct Run {
    pub returncode: i32,
    pub output: String,
    pub gate_verdict: Value,
}

pub type Runs = BTreeMap<String, Run>;

/// Every layer's verdict on one control.
#[derive(Clone, Debug, PartialEq)]
pub struct Layers {
    pub compiled: bool,
    pub gate: Option<String>,
    pub printed_axioms: Option<Vec<String>>,
    pub guard: Option<Value>,
    pub malformed: bool,
    /// Informational only: the gate's decision is `gate`.
    pub printed_outside_gate_set: Option<Vec<String>>,
    pub script_vacuity: Option<String>,
    pub script_pin: Option<String>,
    /// The named reason: the first of gate, script_vacuity, script_pin that refused.
    pub first_refusal: Option<String>,
}

pub fn layers(
    source: &str,
    returncode: i32,
    stdout: &str,
    gate_verdict: &Value,
    pattern: &LexicalPattern,
    allowed: &BTreeSet<String>,
) -> Layers {
    let gate = gate_reason(gate_verdict, Some(pattern), source, allowed);
    let printed = printed_axioms(stdout, "candidate");
    let guard = parse_guard(stdout);
    let mut out = Layers {
        compiled: returncode == 0,
        gate: gate.clone(),
        printed_axioms: printed.clone(),
        guard: guard.clone(),
        malformed: false,
        printed_outside_gate_set: None,
        script_vacuity: None,
        script_pin: None,
        first_refusal: gate.clone(),
    };
    let (Some(printed), Some(guard)) = (printed, guard) else {
        out.malformed = true;
        return out;
    };
    if gate.as_deref() == Some("gate_malformed") {
        out.malformed = true;
        return out;
    }
    let outside: BTreeSet<String> = printed.into_iter().filter(|a| !allowed.contains(a)).collect();
    out.printed_outside_gate_set = Some(outside.into_iter().collect());
    out.script_vacuity = match &guard["vacuous_binders"] {
        Value::Array(binders) => binders.first().map(|b| match b {
            Value::String(s) => format!("script_vacuity:{s}"),
            other => format!("script_vacuity:{other}"),
        }),
        Value::String(s) => s.chars().next().map(|c| format!("script_vacuity:{c}")),
        _ => None,
    };
    out.script_pin = (guard["pinned"] != Value::Bool(true)).then(|| "script_pin".to_string());
    out.first_refusal = gate.or_else(|| out.script_vacuity.clone()).or_else(|| out.script_pin.clone());
    out
}

/// The report of all controls: `{"refusals": [...], "controls": [...]}`. Pure; no I/O.
/// A control without an entry in `runs` is refused as MALFORMED_OUTPUT ("not run").
pub fn decide(
    runs: &Runs,
    pattern: Option<&LexicalPattern>,
    allowed: &BTreeSet<String>,
    controls: &[Control],
) -> J {
    let Some(pattern) = pattern else {
        return jobj! {
            "refusals" => J::Arr(vec![jobj! { "code" => "GATE_PATTERN_NOT_FOUND" }]),
            "controls" => J::Arr(Vec::new()),
        };
    };
    let mut refusals: Vec<J> = Vec::new();
    let mut rows: Vec<J> = Vec::new();
    for control in controls {
        let cid = control.id.as_str();
        let Some(run) = runs.get(cid) else {
            refusals.push(jobj! { "code" => "MALFORMED_OUTPUT", "control" => cid, "detail" => "not run" });
            continue;
        };
        let source = format!("{PREAMBLE}{}", control.body);
        let res = layers(&source, run.returncode, &run.output, &run.gate_verdict, pattern, allowed);
        let refused_by = res.first_refusal.as_ref().map(|_| if res.gate.is_some() { "gate" } else { "script_only" });
        rows.push(jobj! {
            "control" => cid,
            "expected" => control.expected.clone(),
            "observed" => res.first_refusal.clone(),
            "kernel_counted" => control.kernel_counted,
            "refused_by" => refused_by,
            "layers" => jobj! {
                "gate" => res.gate.clone(),
                "script_vacuity" => res.script_vacuity.clone(),
                "script_pin" => res.script_pin.clone(),
            },
            "printed_axioms" => res.printed_axioms.clone(),
            "printed_outside_gate_set" => res.printed_outside_gate_set.clone(),
        });
        if !res.compiled {
            refusals.push(jobj! {
                "code" => "CONTROL_DID_NOT_COMPILE", "control" => cid, "returncode" => run.returncode,
            });
            continue;
        }
        if res.malformed {
            refusals.push(jobj! { "code" => "MALFORMED_OUTPUT", "control" => cid });
            continue;
        }
        if res.guard.as_ref().map(|g| &g["anchored"]) != Some(&Value::Bool(true)) {
            refusals.push(jobj! { "code" => "TARGET_UNANCHORED", "control" => cid });
            continue;
        }
        match (&control.expected, &res.first_refusal) {
            (None, None) => {}
            (None, Some(observed)) => refusals.push(jobj! {
                "code" => "VALID_CONTROL_REFUSED", "control" => cid, "observed" => observed.as_str(),
            }),
            (Some(_), None) => refusals.push(jobj! { "code" => "CONTROL_ACCEPTED", "control" => cid }),
            (Some(expected), Some(observed)) => {
                if expected != observed {
                    refusals.push(jobj! {
                        "code" => "CONTROL_WRONG_REASON", "control" => cid,
                        "expected" => expected.as_str(), "observed" => observed.as_str(),
                    });
                }
            }
        }
    }
    jobj! { "refusals" => J::Arr(refusals), "controls" => J::Arr(rows) }
}

fn truthy(value: &J) -> bool {
    value.as_str().is_some_and(|s| !s.is_empty())
}

/// Kernel-counted refused controls, split by the layer that refused them.
pub fn summary(report: &J) -> J {
    let all = report["controls"].as_arr().unwrap_or(&[]);
    let counted: Vec<&J> =
        all.iter().filter(|r| r["kernel_counted"].as_bool() == Some(true) && truthy(&r["expected"])).collect();
    let names = |rows: Vec<&J>| -> Vec<String> {
        let mut names: Vec<String> = rows.iter().filter_map(|r| r["control"].as_str().map(str::to_string)).collect();
        names.sort();
        names
    };
    let by = |layer: &str| -> Vec<String> {
        names(counted.iter().copied().filter(|r| r["refused_by"].as_str() == Some(layer)).collect())
    };
    jobj! {
        "kernel_controls_refused" => counted.iter().filter(|r| truthy(&r["observed"])).count(),
        "refused_by_gate" => by("gate"),
        "refused_by_script_only" => by("script_only"),
        "gate_accepts" => names(
            all.iter().filter(|r| truthy(&r["expected"]) && r["layers"]["gate"] == J::Null).collect()),
    }
}

/// The distinct refusal codes of a report, sorted.
pub fn codes(report: &J) -> Vec<String> {
    let set: BTreeSet<String> = report["refusals"]
        .as_arr()
        .unwrap_or(&[])
        .iter()
        .filter_map(|r| r["code"].as_str().map(str::to_string))
        .collect();
    set.into_iter().collect()
}

// ---------------------------------------------------------------- run

fn run_guard(control: &Control, dir: &Path) -> Result<(i32, String), String> {
    let path = dir.join(format!("GateControl_{}.lean", control.id));
    let text = format!("{PREAMBLE}{}{GUARD}", control.body);
    std::fs::write(&path, text.as_bytes()).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut cmd = Command::new(lake_bin());
    cmd.arg("env").arg("lean").arg(&path).current_dir(repo_root().join("fm/lean"));
    let done = run_captured(&mut cmd, None)?;
    Ok((done.returncode, done.output()))
}

/// Runs Lean and the gate. For each control: the guard run and the gate verdict, four
/// processes at a time. Temporary files live under `.lake/` of the repository and are
/// removed afterwards.
pub fn run_controls(controls: &[Control], setup: &GateSetup) -> Result<Runs, String> {
    enum Task<'a> {
        Guard(&'a Control),
        Gate(&'a Control),
    }
    enum Done {
        Guard(String, Result<(i32, String), String>),
        Gate(String, Result<Value, String>),
    }
    let tmp = TempDir::new_in(&repo_root().join("fm/lean/.lake"), "omega-gate-controls-")?;
    let shim_dir = tmp.path().join("shim");
    install_lake_shim(&shim_dir, &setup.shim_exe)?;
    let mut tasks: VecDeque<Task> = controls.iter().map(Task::Guard).collect();
    tasks.extend(controls.iter().map(Task::Gate));
    let queue = Mutex::new(tasks);
    let finished: Mutex<Vec<Done>> = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| loop {
                let Some(task) = queue.lock().unwrap().pop_front() else { break };
                let done = match task {
                    Task::Guard(c) => Done::Guard(c.id.clone(), run_guard(c, tmp.path())),
                    Task::Gate(c) => Done::Gate(c.id.clone(), run_gate(&c.id, &c.body, setup, &shim_dir)),
                };
                finished.lock().unwrap().push(done);
            });
        }
    });
    let mut guards = BTreeMap::new();
    let mut gates = BTreeMap::new();
    for done in finished.into_inner().unwrap() {
        match done {
            Done::Guard(id, result) => {
                guards.insert(id, result?);
            }
            Done::Gate(id, result) => {
                gates.insert(id, result?);
            }
        }
    }
    let mut runs = Runs::new();
    for control in controls {
        let (returncode, output) = guards.remove(&control.id).ok_or("guard run missing")?;
        let gate_verdict = gates.remove(&control.id).ok_or("gate run missing")?;
        runs.insert(control.id.clone(), Run { returncode, output, gate_verdict });
    }
    Ok(runs)
}

/// A BUILD_MISSING refusal when the separation module has no compiled object.
pub fn build_missing(lib: &Path) -> Vec<J> {
    if lib.join("Aleph/0.1.4.0.0.SeparationProgress.olean").is_file() {
        return Vec::new();
    }
    vec![jobj! { "code" => "BUILD_MISSING", "module" => GATE_MODULE }]
}

/// The build directory [`build_missing`] looks in by default.
pub fn default_lib() -> PathBuf {
    repo_root().join("fm/lean/.lake/build/lib/lean")
}

/// A report with the label, the refusal codes and the summary added, as the check prints
/// it: `json.dumps(report, indent=1, sort_keys=True)`.
pub fn finished_report_text(mut report: J) -> String {
    report.set("label", J::s("OPERATIONAL"));
    report.set("refusal_codes", J::from(codes(&report)));
    if let J::Obj(items) = summary(&report) {
        for (key, value) in items {
            report.set(&key, value);
        }
    }
    report.dumps(Some(1), true)
}

const USAGE: &str =
    "usage: check_gate_mutation_controls [-h] [--report REPORT] [--gate GATE] [--gate-source GATE_SOURCE] [--gate-table GATE_TABLE]";

/// The check as a command. `args` are the arguments after the program name; `self_exe` is
/// this executable. Exit code 0 (PASS), 1 (REFUSED, or a run that could not be made) or
/// 2 (usage).
pub fn main_with_args(args: &[String], self_exe: &Path) -> i32 {
    let mut report_path: Option<PathBuf> = None;
    let mut setup = GateSetup::default_for(self_exe);
    let mut gate_source = repo_root().join(GATE_SOURCE);
    let mut i = 0;
    while i < args.len() {
        let (flag, inline) = match args[i].split_once('=') {
            Some((f, v)) if f.starts_with("--") => (f.to_string(), Some(v.to_string())),
            _ => (args[i].clone(), None),
        };
        i += 1;
        if flag == "-h" || flag == "--help" {
            println!("{USAGE}\n\nOperational check: negative controls for the Omega axiom gate, on Lean 4.33.\n");
            println!("options:");
            println!("  -h, --help            show this help message and exit");
            println!("  --report REPORT       also write the report to this file");
            println!("  --gate GATE           gate executable to exercise (default: {GATE_BIN_NAME} beside this");
            println!("                        executable, or OMEGA_GATE_BIN)");
            println!("  --gate-source GATE_SOURCE");
            println!("                        source of the gate's lexical rule (default: {GATE_SOURCE})");
            println!("  --gate-table GATE_TABLE");
            println!("                        the gate's module table (default: {GATE_TABLE})");
            return 0;
        }
        if !matches!(flag.as_str(), "--report" | "--gate" | "--gate-source" | "--gate-table") {
            eprintln!("{USAGE}\ncheck_gate_mutation_controls: error: unrecognized arguments: {flag}");
            return 2;
        }
        let value = match inline {
            Some(v) => PathBuf::from(v),
            None => match args.get(i) {
                Some(v) if !v.starts_with('-') => {
                    i += 1;
                    PathBuf::from(v)
                }
                _ => {
                    eprintln!("{USAGE}\ncheck_gate_mutation_controls: error: argument {flag}: expected one argument");
                    return 2;
                }
            },
        };
        match flag.as_str() {
            "--report" => report_path = Some(value),
            "--gate" => setup.gate_bin = value,
            "--gate-source" => gate_source = value,
            _ => setup.gate_table = value,
        }
    }
    let missing = build_missing(&default_lib());
    let report = if !missing.is_empty() {
        jobj! { "refusals" => J::Arr(missing), "controls" => J::Arr(Vec::new()) }
    } else {
        let all = controls();
        let runs = match run_controls(&all, &setup) {
            Ok(runs) => runs,
            Err(e) => {
                eprintln!("check_gate_mutation_controls: {e}");
                return 1;
            }
        };
        let allowed = match gate_allowed(GATE_MODULE, &setup.gate_table) {
            Ok(allowed) => allowed,
            Err(e) => {
                eprintln!("check_gate_mutation_controls: {e}");
                return 1;
            }
        };
        decide(&runs, gate_lexical_pattern(&gate_source).as_ref(), &allowed, &all)
    };
    let refused = !report["refusals"].is_empty();
    let text = finished_report_text(report);
    if let Some(path) = report_path {
        if let Err(e) = std::fs::write(&path, format!("{text}\n")) {
            eprintln!("check_gate_mutation_controls: {}: {e}", path.display());
            return 1;
        }
    }
    println!("{text}");
    println!("{}", if refused { "REFUSED" } else { "PASS" });
    i32::from(refused)
}
