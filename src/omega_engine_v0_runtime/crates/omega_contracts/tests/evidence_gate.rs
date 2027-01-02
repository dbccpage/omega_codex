//! EC-16b: the evidence gate refuses MISSING, STALE and FAILED evidence by
//! name and recovers when each injection is reverted. A fake toolchain stands
//! in for Lean and cargo so the tests are hermetic; the same injections against
//! a real Lean package are recorded in `omega_contracts/evidence/INJECTIONS.md`.

use omega_contracts::evidence_manifest::{bind, check, refuses, render, Finding, Kind, LeanBuild, Toolchain};
use serde_json::{json, Value};
use std::path::{Path, PathBuf};

struct Fake;

#[test]
fn checker_implementation_drift_invalidates_cached_correspondence() {
    let root = tree("checker_drift", None);
    std::fs::write(root.join("checker.py"), "# checker version 1\n").unwrap();
    let mut spec: Value = serde_json::from_str(&std::fs::read_to_string(root.join(SPEC)).unwrap()).unwrap();
    spec["obligations"][0]["correspondence"]["inputs"] = json!([RUST, "checker.py"]);
    std::fs::write(root.join(SPEC), render(&spec)).unwrap();
    clean(&bind_to_disk(&root));
    std::fs::write(root.join("checker.py"), "# checker version 2\n").unwrap();
    assert!(named(&check(&root, SPEC, MANIFEST, &Fake), Kind::Stale, "T1", "correspondence.inputs"));
}

#[test]
fn malformed_lean_export_cannot_pass_by_defaulting_to_no_axioms() {
    let root = tree("malformed_export", None);
    edit(&root, LEAN, "import Pilot.Base", "import Pilot.Base\n-- MALFORMED_EXPORT");
    assert!(named(&bind_to_disk(&root), Kind::Failed, "T1", "lean"));
}

#[test]
fn unbound_external_lean_import_and_missing_toolchain_refuse_cache() {
    let root = tree("unbound_lean", None);
    clean(&bind_to_disk(&root));
    edit(&root, LEAN, "import Pilot.Base", "import Mathlib.Data.Nat.Basic\nimport Pilot.Base");
    assert!(named(&check(&root, SPEC, MANIFEST, &Fake), Kind::Missing, "T1", "lean.inputs"));
    edit(&root, LEAN, "import Mathlib.Data.Nat.Basic\nimport Pilot.Base", "import Pilot.Base");
    std::fs::remove_file(root.join("lean/lean-toolchain")).unwrap();
    assert!(named(&check(&root, SPEC, MANIFEST, &Fake), Kind::Missing, "T1", "lean.inputs"));
}

#[test]
fn manifest_statuses_cannot_invent_or_erase_evidence() {
    let root = tree("forged_status", None);
    clean(&bind_to_disk(&root));
    let original: Value = serde_json::from_str(&std::fs::read_to_string(root.join(MANIFEST)).unwrap()).unwrap();
    for part in ["lean", "correspondence"] {
        let mut forged = original.clone();
        forged["obligations"][1][part]["status"] = json!("PASSED");
        forged["obligations"][1]["statuses"][part] = json!("PASSED");
        std::fs::write(root.join(MANIFEST), render(&forged)).unwrap();
        assert!(named(&check(&root, SPEC, MANIFEST, &Fake), Kind::Malformed, "EXE", part));
    }
    for field in ["build_exit", "build_log_sha256", "module", "theorems"] {
        let mut forged = original.clone();
        forged["obligations"][0]["lean"].as_object_mut().unwrap().remove(field);
        std::fs::write(root.join(MANIFEST), render(&forged)).unwrap();
        assert!(named(&check(&root, SPEC, MANIFEST, &Fake), Kind::Malformed, "T1", "lean"), "{field}");
    }
    for field in ["axioms", "statement_sha256", "theorem"] {
        for index in [0, 1] {
            let mut forged = original.clone();
            forged["obligations"][0]["lean"]["theorems"][index].as_object_mut().unwrap().remove(field);
            std::fs::write(root.join(MANIFEST), render(&forged)).unwrap();
            assert!(named(&check(&root, SPEC, MANIFEST, &Fake), Kind::Malformed, "T1", "lean"), "{field} {index}");
        }
    }
    let mut forged = original.clone();
    forged["obligations"][0]["lean"]["theorems"].as_array_mut().unwrap().pop();
    std::fs::write(root.join(MANIFEST), render(&forged)).unwrap();
    assert!(named(&check(&root, SPEC, MANIFEST, &Fake), Kind::Malformed, "T1", "lean"), "a dropped theorem");
    let mut forged = original.clone();
    forged["obligations"].as_array_mut().unwrap().push(original["obligations"][0].clone());
    std::fs::write(root.join(MANIFEST), render(&forged)).unwrap();
    assert!(named(&check(&root, SPEC, MANIFEST, &Fake), Kind::Malformed, "-", "obligations"));
}

#[test]
fn empty_and_duplicate_spec_obligations_are_refused() {
    let root = tree("bad_spec_ids", None);
    let original: Value = serde_json::from_str(&std::fs::read_to_string(root.join(SPEC)).unwrap()).unwrap();
    for obligations in [json!([]), json!([original["obligations"][0], original["obligations"][0]])] {
        let mut spec = original.clone();
        spec["obligations"] = obligations;
        std::fs::write(root.join(SPEC), render(&spec)).unwrap();
        assert!(bind(&root, SPEC, &Fake).is_err());
    }
}

impl Toolchain for Fake {
    fn rustc_vv(&self) -> Result<String, String> {
        Ok("rustc 1.0.0 (fake)\nhost: x86_64-unknown-linux-gnu\n".into())
    }
    fn cargo_closure(&self, _: &Path, package: &str) -> Result<(Vec<String>, Vec<String>), String> {
        Ok((vec![format!("{package}@0.1.0 path")], vec!["default".into()]))
    }
    fn lean_build(&self, dir: &Path, module: &str) -> Result<LeanBuild, String> {
        let text = std::fs::read_to_string(dir.join(format!("{}.lean", module.replace('.', "/")))).unwrap();
        Ok(LeanBuild { exit: if text.contains("BROKEN") { 1 } else { 0 }, log: b"built\n".to_vec() })
    }
    fn lean_export(&self, dir: &Path, _: &Path, module: &str, theorems: &[String]) -> Result<Value, String> {
        let text = std::fs::read_to_string(dir.join(format!("{}.lean", module.replace('.', "/")))).unwrap();
        let mut rows = Vec::new();
        for theorem in theorems {
            if text.contains("MALFORMED_EXPORT") {
                rows.push(json!({"theorem": theorem, "statement": "True", "axioms": [null]}));
                continue;
            }
            let short = theorem.rsplit('.').next().unwrap();
            let line = text.lines().find(|l| l.starts_with(&format!("theorem {short} "))).ok_or("not found")?;
            let statement = line.split(":=").next().unwrap().trim_start_matches(&format!("theorem {short} "));
            let axioms: Vec<&str> = if line.contains("Classical.em") { vec!["Classical.choice", "propext"] } else { vec![] };
            rows.push(json!({"theorem": theorem, "statement": statement, "axioms": axioms}));
        }
        Ok(json!({"module": module, "theorems": rows}))
    }
    fn run(&self, root: &Path, argv: &[String]) -> Result<i32, String> {
        let source = std::fs::read_to_string(root.join(&argv[1])).unwrap();
        let ok = source.contains(".max(");
        std::fs::write(root.join(&argv[2]), format!("{{\"agrees\": {ok}}}\n")).unwrap();
        Ok(if ok { 0 } else { 1 })
    }
}

const SPEC: &str = "evidence/pilot.evidence_spec.json";
const MANIFEST: &str = "evidence/pilot.evidence_manifest.json";
const LEAN: &str = "lean/Pilot/Cost.lean";
const RUST: &str = "src/cost.rs";
const CONTRACT: &str = "contracts/cost.contract.yaml";
const GOOD_THEOREM: &str = "theorem suite_cost_le (a b : Nat) (h : a ≤ b) : a ≤ b + 1 := Nat.le_succ_of_le h\n\
                            theorem suite_cost_pos (a : Nat) : a < a + 1 := Nat.lt_succ_self a\n";

fn tree(name: &str, expected_statement: Option<(&str, &str)>) -> PathBuf {
    let root = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("evidence_gate").join(name);
    let _ = std::fs::remove_dir_all(&root);
    let write = |rel: &str, text: &str| {
        let path = root.join(rel);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    };
    write("lean/lakefile.toml", "name = \"pilot\"\n\n[[lean_lib]]\nname = \"Pilot\"\n");
    write("lean/Pilot.lean", "import Pilot.Cost\n");
    write("lean/lean-toolchain", "leanprover/lean4:v4.24.0\n");
    write(LEAN, &format!("import Pilot.Base\nnamespace Pilot.Cost\n{GOOD_THEOREM}end Pilot.Cost\n"));
    write("lean/Pilot/Base.lean", "def base : Nat := 0\n");
    write(RUST, "pub fn global(a: u32, b: u32) -> u32 { a.max(b) }\n");
    write(CONTRACT, "contract_id: urn:omega:rust:pilot:cost:v1.0.0\nfile: src/cost.rs\n");
    write("Cargo.lock", "# lock\n");
    write("Cargo.toml", "[workspace]\n");
    write("codex_pin.json", "{\"codex\": {\"commit\": \"abc\", \"claims\": [\"GEN-WDP-47\"], \"files\": []}}\n");
    write("evidence/EvidenceExport.lean", "-- export\n");
    let spec = json!({
        "schema": "omega.evidence_spec.v1",
        "operation": "observation-cost/verify",
        "codex_pin": "codex_pin.json",
        "rust": {"workspace_manifest": "Cargo.toml", "cargo_lock": "Cargo.lock", "package": "pilot", "profile": "release"},
        "allowed_axioms": ["propext", "Quot.sound"],
        "lean_export_script": "evidence/EvidenceExport.lean",
        "obligations": [
            {"id": "T1", "contracts": [CONTRACT], "rust_sources": [RUST],
             "lean": {"package_dir": "lean", "module": "Pilot.Cost", "theorems": [
                 {"name": "Pilot.Cost.suite_cost_le", "expected_statement_sha256": expected_statement.map(|e| e.0)},
                 {"name": "Pilot.Cost.suite_cost_pos", "expected_statement_sha256": expected_statement.map(|e| e.1)}]},
             "correspondence": {"command": ["corr", RUST, "evidence/corr.json"], "inputs": [RUST], "record": "evidence/corr.json"}},
            {"id": "EXE", "contracts": [CONTRACT], "rust_sources": [RUST], "owed": ["EXE-01"]}
        ]
    });
    write(SPEC, &serde_json::to_string_pretty(&spec).unwrap());
    root
}

fn bind_to_disk(root: &Path) -> Vec<Finding> {
    let (manifest, missing) = bind(root, SPEC, &Fake).expect("spec loads");
    assert!(missing.is_empty(), "{missing:?}");
    std::fs::write(root.join(MANIFEST), render(&manifest)).unwrap();
    check(root, SPEC, MANIFEST, &Fake)
}

fn edit(root: &Path, rel: &str, from: &str, to: &str) {
    let path = root.join(rel);
    let text = std::fs::read_to_string(&path).unwrap();
    assert!(text.contains(from), "{rel} lacks {from}");
    std::fs::write(&path, text.replacen(from, to, 1)).unwrap();
}

fn named(findings: &[Finding], kind: Kind, obligation: &str, field: &str) -> bool {
    findings.iter().any(|f| f.kind == kind && f.obligation == obligation && f.field == field)
}

fn clean(findings: &[Finding]) {
    assert!(!refuses(findings, false), "{findings:#?}");
    assert!(named(findings, Kind::Owed, "EXE", "lean"), "owed evidence is reported: {findings:#?}");
    assert!(refuses(findings, true), "--require-complete refuses owed evidence");
}

fn by_id<'a>(manifest: &'a Value, id: &str) -> &'a Value {
    manifest["obligations"].as_array().unwrap().iter().find(|o| o["id"] == id).unwrap()
}

fn statement_sha(root: &Path, index: usize) -> String {
    let manifest: Value = serde_json::from_str(&std::fs::read_to_string(root.join(MANIFEST)).unwrap()).unwrap();
    by_id(&manifest, "T1")["lean"]["theorems"][index]["statement_sha256"].as_str().unwrap().to_owned()
}

#[test]
fn clean_tree_binds_passes_and_is_a_cache() {
    let root = tree("clean", None);
    clean(&bind_to_disk(&root));
    let first = std::fs::read_to_string(root.join(MANIFEST)).unwrap();
    clean(&bind_to_disk(&root));
    assert_eq!(first, std::fs::read_to_string(root.join(MANIFEST)).unwrap(), "bind is byte-deterministic");
    let m: Value = serde_json::from_str(&first).unwrap();
    let t1 = by_id(&m, "T1");
    assert_eq!(t1["statuses"], json!({"structural": "RESOLVED", "lean": "PASSED", "correspondence": "PASSED", "replay": "NOT_IN_BUILD_MANIFEST"}));
    let closure: Vec<&str> = t1["lean"]["inputs"]["import_closure"].as_array().unwrap().iter()
        .map(|f| f["path"].as_str().unwrap()).collect();
    assert_eq!(closure, ["lean/Pilot/Base.lean", "lean/Pilot/Cost.lean"], "the closure follows package imports");
    assert_eq!(by_id(&m, "EXE")["statuses"]["lean"], "OWED");
}

#[test]
fn injection_1_broken_proof_keeping_its_name_fails_the_lean_status() {
    let root = tree("inj1", None);
    clean(&bind_to_disk(&root));
    edit(&root, LEAN, ":= Nat.le_succ_of_le h", ":= BROKEN");
    let cached = check(&root, SPEC, MANIFEST, &Fake);
    assert!(named(&cached, Kind::Stale, "T1", "lean.inputs"), "{cached:#?}");
    let rebound = bind_to_disk(&root);
    assert!(rebound.iter().any(|f| f.kind == Kind::Failed && f.obligation == "T1" && f.field == "lean"
        && f.detail.starts_with("LEAN_BUILD_FAILED")), "{rebound:#?}");
    edit(&root, LEAN, ":= BROKEN", ":= Nat.le_succ_of_le h");
    clean(&bind_to_disk(&root));
}

#[test]
fn injection_2_weakened_hypothesis_changes_the_statement_digest() {
    let probe = tree("inj2_probe", None);
    bind_to_disk(&probe);
    let good = (statement_sha(&probe, 0), statement_sha(&probe, 1));
    let root = tree("inj2", Some((&good.0, &good.1)));
    clean(&bind_to_disk(&root));
    edit(&root, LEAN, "(h : a ≤ b) : a ≤ b + 1", "(h : a ≤ b + 1) : a ≤ b + 2");
    assert!(named(&check(&root, SPEC, MANIFEST, &Fake), Kind::Stale, "T1", "lean.inputs"));
    let rebound = bind_to_disk(&root);
    assert!(rebound.iter().any(|f| f.kind == Kind::Failed && f.field == "lean"
        && f.detail.starts_with("STATEMENT_CHANGED Pilot.Cost.suite_cost_le")), "{rebound:#?}");
    edit(&root, LEAN, "(h : a ≤ b + 1) : a ≤ b + 2", "(h : a ≤ b) : a ≤ b + 1");
    clean(&bind_to_disk(&root));
    // The second theorem of the same obligation is held to its digest too.
    edit(&root, LEAN, "(a : Nat) : a < a + 1", "(a : Nat) : a < a + 2");
    let rebound = bind_to_disk(&root);
    assert!(rebound.iter().any(|f| f.kind == Kind::Failed && f.obligation == "T1" && f.field == "lean.statement_sha256"
        && f.detail.starts_with("STATEMENT_CHANGED Pilot.Cost.suite_cost_pos")), "{rebound:#?}");
    edit(&root, LEAN, "(a : Nat) : a < a + 2", "(a : Nat) : a < a + 1");
    clean(&bind_to_disk(&root));
}

#[test]
fn duplicate_or_empty_theorem_lists_are_refused() {
    let root = tree("bad_theorems", None);
    let original: Value = serde_json::from_str(&std::fs::read_to_string(root.join(SPEC)).unwrap()).unwrap();
    let first = original["obligations"][0]["lean"]["theorems"][0].clone();
    for theorems in [json!([]), json!([first, first])] {
        let mut spec = original.clone();
        spec["obligations"][0]["lean"]["theorems"] = theorems;
        std::fs::write(root.join(SPEC), render(&spec)).unwrap();
        assert!(bind(&root, SPEC, &Fake).is_err());
    }
}

#[test]
fn injection_3_rust_source_or_contract_edit_is_stale() {
    let root = tree("inj3", None);
    clean(&bind_to_disk(&root));
    edit(&root, RUST, "pub fn global", "/// documented\npub fn global");
    let f = check(&root, SPEC, MANIFEST, &Fake);
    assert!(named(&f, Kind::Stale, "T1", "rust_sources") && named(&f, Kind::Stale, "EXE", "rust_sources"), "{f:#?}");
    assert!(f.iter().any(|x| x.detail.contains("src/cost.rs")), "the file is named");
    edit(&root, RUST, "/// documented\npub fn global", "pub fn global");
    clean(&check(&root, SPEC, MANIFEST, &Fake));
    edit(&root, CONTRACT, "v1.0.0", "v1.0.1");
    assert!(named(&check(&root, SPEC, MANIFEST, &Fake), Kind::Stale, "T1", "contracts"));
    edit(&root, CONTRACT, "v1.0.1", "v1.0.0");
    clean(&check(&root, SPEC, MANIFEST, &Fake));
}

#[test]
fn injection_4_old_manifest_is_stale() {
    let root = tree("inj4", None);
    clean(&bind_to_disk(&root));
    let old = std::fs::read_to_string(root.join(MANIFEST)).unwrap();
    edit(&root, "Cargo.lock", "# lock", "# lock 2");
    clean(&bind_to_disk(&root));
    let new = std::fs::read_to_string(root.join(MANIFEST)).unwrap();
    std::fs::write(root.join(MANIFEST), &old).unwrap();
    assert!(named(&check(&root, SPEC, MANIFEST, &Fake), Kind::Stale, "-", "rust.cargo_lock"));
    std::fs::write(root.join(MANIFEST), &new).unwrap();
    clean(&check(&root, SPEC, MANIFEST, &Fake));
}

#[test]
fn injection_5_name_preserving_behaviour_mutation_is_stale_then_fails_correspondence() {
    let root = tree("inj5", None);
    clean(&bind_to_disk(&root));
    edit(&root, RUST, "a.max(b)", "a.min(b)");
    assert!(named(&check(&root, SPEC, MANIFEST, &Fake), Kind::Stale, "T1", "rust_sources"));
    let rebound = bind_to_disk(&root);
    assert!(rebound.iter().any(|f| f.kind == Kind::Failed && f.obligation == "T1" && f.field == "correspondence"
        && f.detail.starts_with("CORRESPONDENCE_FAILED")), "{rebound:#?}");
    edit(&root, RUST, "a.min(b)", "a.max(b)");
    clean(&bind_to_disk(&root));
}

#[test]
fn injection_6_deleted_manifest_is_missing() {
    let root = tree("inj6", None);
    clean(&bind_to_disk(&root));
    let kept = std::fs::read_to_string(root.join(MANIFEST)).unwrap();
    std::fs::remove_file(root.join(MANIFEST)).unwrap();
    let f = check(&root, SPEC, MANIFEST, &Fake);
    assert_eq!(f.len(), 1);
    assert!(named(&f, Kind::Missing, "-", "manifest"), "{f:#?}");
    std::fs::write(root.join(MANIFEST), kept).unwrap();
    clean(&check(&root, SPEC, MANIFEST, &Fake));
}

#[test]
fn a_disallowed_axiom_fails_by_name() {
    let root = tree("axiom", None);
    clean(&bind_to_disk(&root));
    edit(&root, LEAN, ":= Nat.le_succ_of_le h", ":= Nat.le_succ_of_le h -- Classical.em");
    let f = bind_to_disk(&root);
    assert!(f.iter().any(|x| x.kind == Kind::Failed && x.detail.starts_with("AXIOM_NOT_ALLOWED")), "{f:#?}");
}

#[test]
fn a_new_package_import_enters_the_closure() {
    let root = tree("closure", None);
    clean(&bind_to_disk(&root));
    std::fs::write(root.join("lean/Pilot/Extra.lean"), "def extra : Nat := 1\n").unwrap();
    edit(&root, LEAN, "import Pilot.Base\n", "import Pilot.Base\nimport Pilot.Extra\n");
    let f = check(&root, SPEC, MANIFEST, &Fake);
    assert!(f.iter().any(|x| x.kind == Kind::Stale && x.field == "lean.inputs" && x.detail.contains("Extra.lean")), "{f:#?}");
}

#[test]
fn cargo_tree_closure_drops_local_paths_and_keeps_sources() {
    let text = "omega_x v0.1.0 (/home/a/omega_x)|default,std\nserde v1.0.0|\nomega_y v0.1.0 (C:\\Users\\a\\omega_y)|\n\
                serde v1.0.0 (*)|\nfoo v0.2.0 (https://github.com/o/foo#abc)|\nbar_macros v1.0.0 (proc-macro)|\n";
    let (lines, features) = omega_contracts::evidence_manifest::tree_closure(text);
    assert_eq!(lines, ["bar_macros v1.0.0", "foo v0.2.0 (https://github.com/o/foo#abc)",
        "omega_x v0.1.0 (path)", "omega_y v0.1.0 (path)", "serde v1.0.0"]);
    assert_eq!(features, ["default", "std"]);
}
