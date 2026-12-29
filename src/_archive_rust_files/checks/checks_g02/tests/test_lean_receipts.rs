//! Reviewed receipt checks, import-closure checks, and real Lean mutations run in a copy of
//! the Lean workspace (ported from tests/test_lean_receipts.py).
//!
//! Three kinds of test:
//! * file-only tests (always run): receipt comparison, stored receipts against current
//!   source hashes and import closures, the import parser, and the mutation table's anchors
//!   and theorem counts against the current sources;
//! * real-Lean tests, gated by OMEGA_TEST_LEAN_MUTATIONS=1 (without it they print a SKIP
//!   line and return): each mutated module is built and censused in a temporary workspace
//!   under .lake/mutation-tests, never in the repository's lean4/. They run one at a time;
//! * tests against the DAG validator of crate checks_g03 (a dependency of this crate). The validator is given one
//!   edited file through `checks_g03::source::Source::with_override`; nothing is copied.
//!
//! The mutation table is tests/data/lean_receipt_mutations.json.
//!
//! Not ported: nothing was dropped. Changed: the Python compared the key sets of two
//! dictionaries (modules, receipts); the two are one table now, so that test checks instead
//! that module names and receipt paths are each distinct.

use checks_g02::lean_checker::{
    check, dependency_sets, import_closure, lean_imported_modules, module_config, module_source_rel, modules,
    theorem_full_names, verify_receipt, ModuleConfig,
};
use checks_g02::tempdir::{copy_tree, TempDir};
use codex_check_common::{read_json, recorded_lean_path, recorded_path, repo_path, repo_root, sha256_hex};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::sync::Mutex;

fn reviewed(config: &ModuleConfig) -> Value {
    read_json(&config.receipt).unwrap()
}

fn zero_equivalence() -> (ModuleConfig, Value) {
    let config = module_config("ZeroEquivalence").unwrap();
    let receipt = reviewed(&config);
    (config, receipt)
}

fn closure_value(root: &Path, module: &str) -> Value {
    json!(import_closure(root, module))
}

// ---------------------------------------------------------------------------------------
// ReceiptTests
// ---------------------------------------------------------------------------------------

#[test]
fn retired_lean_copy_cannot_supply_a_relocated_receipt() {
    let scratch = TempDir::new("omega-relocated-lean-").unwrap();
    let root = scratch.path();
    let recorded = "lean4/Computation/SignedSumCount.lean";
    let former = "fm/lean/math/Computation/SignedSumCount.lean";
    let canonical = root.join("fm/lean/Math/Computation/SignedSumCount.lean");
    let retired = root.join(recorded);
    std::fs::create_dir_all(retired.parent().unwrap()).unwrap();
    std::fs::create_dir_all(canonical.parent().unwrap()).unwrap();
    std::fs::write(&retired, b"-- original\n").unwrap();
    std::fs::write(&canonical, b"-- changed\n").unwrap();
    std::fs::write(root.join("lean4/ReceiptConsumer.lean"), b"import Computation.SignedSumCount\n").unwrap();

    assert_eq!(recorded_path(root, &retired), canonical);
    assert_eq!(recorded_lean_path(root, &recorded.replace('/', "\\")), canonical);
    assert_eq!(recorded_lean_path(root, former), canonical);
    assert_eq!(recorded_path(root, former.replace('/', "\\")), canonical);
    let closure = import_closure(root, "ReceiptConsumer");
    assert_eq!(closure.get(recorded), Some(&sha256_hex(b"-- changed\n")));

    std::fs::remove_file(&canonical).unwrap();
    assert_eq!(recorded_path(root, recorded), canonical);
    assert_eq!(recorded_lean_path(root, former), canonical);
    assert_eq!(recorded_lean_path(root, recorded), canonical);
    assert!(!import_closure(root, "ReceiptConsumer").contains_key(recorded));
}

#[test]
fn mub_import_closure_uses_the_public_pairing_source() {
    let scratch = TempDir::new("omega-mub-pairing-").unwrap();
    let root = scratch.path();
    let active = "fm/lean/Math/MUB/TwoCirculant.lean";
    let pairing = "fm/lean/Math/MUB/SzollosiLaurentPairing.lean";
    for (relative, source) in [
        (active, "import SzollosiLaurentPairing\n"),
        (pairing, "import Std\n"),
        ("lean4/Tfqm/SzollosiLaurentPairing.lean", "-- retired copy\n"),
        ("fm/lean/mub/Tfqm/SzollosiLaurentPairing.lean", "-- retired pairing\n"),
        ("lean4/MUB/TwoCirculant.lean", "import SzollosiLaurentPairing\n"),
    ] {
        let path = root.join(relative);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, source).unwrap();
    }
    assert_eq!(module_source_rel("MUB.TwoCirculant"), active);
    assert_eq!(module_source_rel("TwoCirculant"), active);
    assert_eq!(module_source_rel("Tfqm.SzollosiLaurentPairing"), pairing);
    assert_eq!(module_source_rel("MUB.SzollosiLaurentPairing"), pairing);
    assert_eq!(module_source_rel("SzollosiLaurentPairing"), pairing);
    assert_eq!(module_source_rel("DitaTorus"), "fm/lean/Math/MUB/DitaTorus.lean");
    assert_eq!(module_source_rel("DitaTorus_Cover"), "fm/lean/Math/MUB/DitaTorus_Cover.lean");
    assert_eq!(import_closure(root, "TwoCirculant"),
               BTreeMap::from([(pairing.to_owned(), sha256_hex(b"import Std\n"))]));
    std::fs::remove_file(root.join(active)).unwrap();
    assert!(import_closure(root, "TwoCirculant").is_empty());
}

#[test]
fn test_platform_text_and_dependency_order_do_not_change_contract() {
    let (config, receipt) = zero_equivalence();
    let mut linux = receipt.clone();
    linux["lean_version"] = json!("Lean (version 4.33.0, x86_64-unknown-linux-gnu, commit same, Release)");
    let mut reversed_some = false;
    for axioms in linux["dependencies"].as_object_mut().unwrap().values_mut() {
        let list = axioms.as_array_mut().unwrap();
        reversed_some |= list.len() > 1;
        list.reverse();
    }
    assert!(reversed_some, "no theorem with two axioms: the order half of this test is empty");
    assert_ne!(linux, receipt);
    verify_receipt(&linux, &receipt, &config).unwrap();
}

#[test]
fn test_all_registered_receipts_match_source_hashes_and_schema() {
    let table = modules().unwrap();
    assert!(!table.is_empty());
    let names: BTreeSet<&str> = table.iter().map(|m| m.module.as_str()).collect();
    let receipts: BTreeSet<&str> = table.iter().map(|m| m.receipt.as_str()).collect();
    assert_eq!(names.len(), table.len());
    assert_eq!(receipts.len(), table.len(), "two modules share a receipt path");
    for config in &table {
        let module = &config.module;
        let rel_source = module_source_rel(module);
        assert!(repo_path(&config.receipt).exists(), "Missing receipt for {module}");
        let receipt = reviewed(config);
        assert_eq!(receipt["source"], json!(rel_source), "{module}");
        let bytes = std::fs::read(repo_path(&rel_source)).unwrap();
        assert_eq!(receipt["source_sha256"], json!(sha256_hex(&bytes)), "{module}");
        let count = receipt["dependencies"].as_object().unwrap().len();
        assert_eq!(receipt["theorems_checked"], json!(count), "{module}");
        verify_receipt(&receipt.clone(), &receipt, config).unwrap_or_else(|e| panic!("{module}: {e}"));
    }
}

#[test]
fn test_contract_changes_fail_closed() {
    let (config, receipt) = zero_equivalence();
    let zeros = "0".repeat(64);
    type Mutation = Box<dyn Fn(&mut Value)>;
    let z = zeros.clone();
    let z2 = zeros.clone();
    let z3 = zeros.clone();
    let mutations: Vec<(&str, Mutation)> = vec![
        ("source", Box::new(|r| r["source"] = json!("fm/lean/PrimitiveDifference.lean"))),
        ("hash", Box::new(move |r| r["source_sha256"] = json!(z))),
        ("import", Box::new(move |r| r["direct_imports"]["fm/lean/PrimitiveDifference.lean"] = json!(z2))),
        ("closure", Box::new(move |r| r["import_closure"]["fm/lean/PrimitiveDifference.lean"] = json!(z3))),
        ("closure dropped", Box::new(|r| {
            r.as_object_mut().unwrap().remove("import_closure").expect("field present");
        })),
        ("toolchain", Box::new(|r| r["toolchain"] = json!("leanprover/lean4:v4.34.0"))),
        ("version", Box::new(|r| r["lean_version"] = json!("Lean (version 4.34.0, Linux)"))),
        ("count", Box::new(|r| r["theorems_checked"] = json!(61))),
        ("name", Box::new(|r| r["dependencies"]["extra_theorem"] = json!([]))),
        ("dependencies", Box::new(|r| r["dependencies"]["zeroRel_equivalence"] = json!(["propext"]))),
        ("axiom policy", Box::new(|r| r["allowed_axioms"] = json!(["propext", "Quot.sound", "Classical.choice"]))),
        ("duplicate dependencies", Box::new(|r| r["dependencies"]["zeroRel_equivalence"] = json!(["propext", "propext"]))),
    ];
    // each mutation must change the receipt, or its refusal would say nothing
    assert!(receipt["dependencies"]["zeroRel_equivalence"].is_array());
    for (name, mutate) in &mutations {
        let mut changed = receipt.clone();
        mutate(&mut changed);
        assert_ne!(changed, receipt, "{name}: mutation is a no-op");
        assert!(verify_receipt(&changed, &receipt, &config).is_err(), "{name}: accepted");
    }
}

// ---------------------------------------------------------------------------------------
// ImportClosureTests: a change two imports down must invalidate the receipt, even when the
// direct import is unchanged.
// ---------------------------------------------------------------------------------------

#[test]
fn test_closure_contains_transitive_sources() {
    let closure = import_closure(&repo_root(), "Computation.BinaryCoding");
    assert!(closure.contains_key("fm/lean/Studies/ProfilePreorderAndGenerator.lean"));
    assert!(closure.contains_key("fm/lean/TorsorAndOperations.lean"));
    assert!(closure.contains_key("fm/lean/Studies/ZeroEquivalence.lean"));
    assert!(!closure.contains_key("lean4/Computation/BinaryCoding.lean"));
}

#[test]
fn test_every_receipt_records_its_current_closure() {
    let root = repo_root();
    for config in modules().unwrap() {
        let receipt = reviewed(&config);
        assert_eq!(receipt["import_closure"], closure_value(&root, &config.module), "{}", config.module);
        let closure = receipt["import_closure"].as_object().unwrap();
        if let Some(direct) = receipt.get("direct_imports").and_then(Value::as_object) {
            for key in direct.keys() {
                assert!(closure.contains_key(key), "{}: direct import {key} outside the closure", config.module);
            }
        }
    }
}

fn copy_lean_sources(root: &Path) {
    copy_tree(&repo_path("lean4"), &root.join("lean4")).unwrap();
    for name in [
        "Computation", "FiniteToContinuum", "BornObserver", "NumberTheory",
        "ProjectionObstruction/CAQD",
    ] {
        let rel = format!("fm/lean/Math/{name}");
        copy_tree(&repo_path(&rel), &root.join(&rel)).unwrap();
    }
    let mub_dst = root.join("fm/lean/Math/MUB");
    std::fs::create_dir_all(&mub_dst).unwrap();
    for entry in std::fs::read_dir(repo_path("fm/lean/Math/MUB")).unwrap() {
        let path = entry.unwrap().path();
        if let Some(name) = path.file_name().and_then(|n| n.to_str()) {
            if name == "DitaTorus.lean" || (name.starts_with("DitaTorus_") && name.ends_with(".lean")) {
                std::fs::copy(&path, mub_dst.join(name)).unwrap();
            }
        }
    }
}

#[test]
fn scratch_caqd_module_keeps_its_reviewed_import_closure() {
    let scratch = TempDir::new("omega-caqd-closure-").unwrap();
    copy_lean_sources(scratch.path());
    let audit = "ProjectionObstruction/CAQD/AxiomAudit.lean";
    let canonical = scratch.path().join("fm/lean/Math").join(audit);
    assert!(canonical.is_file());
    assert_eq!(recorded_lean_path(scratch.path(), &format!("lean4/{audit}")), canonical);
    let module = "ProjectionObstruction.CAQD.ShortTimeRate";
    let receipt = reviewed(&module_config(module).unwrap());
    assert_eq!(closure_value(scratch.path(), module), receipt["import_closure"]);
}

/// A fixture root with a copy of lean4/ in which TorsorAndOperations (imported by
/// ProfilePreorderAndGenerator, not by BinaryCoding) has a trailing comment added.
fn root_with_transitive_edit() -> TempDir {
    let tmp = TempDir::new("omega-closure-").unwrap();
    copy_lean_sources(tmp.path());
    let target = tmp.path().join("fm/lean/TorsorAndOperations.lean");
    let mut bytes = std::fs::read(&target).unwrap();
    bytes.extend_from_slice(b"\n-- transitive edit that still compiles\n");
    std::fs::write(&target, bytes).unwrap();
    tmp
}

#[test]
fn test_transitive_change_fails_receipt() {
    let config = module_config("Computation.BinaryCoding").unwrap();
    let expected = reviewed(&config);
    let tmp = root_with_transitive_edit();
    let mut actual = expected.clone();
    actual["import_closure"] = closure_value(tmp.path(), &config.module);
    assert_eq!(actual["direct_imports"], expected["direct_imports"]);
    assert_ne!(actual["import_closure"], expected["import_closure"]);
    let err = verify_receipt(&actual, &expected, &config).unwrap_err();
    assert!(err.contains("import_closure"), "{err}");
}

mod with_dag_validator {
    use super::*;
    use checks_g03::pyjson::J;
    use checks_g03::source::Source;
    use checks_g03::validate::{lean_import_closure_files, validate_dag_data, Options};

    const MODULE: &str = "Computation.BinaryCoding";

    fn dag_text() -> String {
        std::fs::read_to_string(repo_path("dag/derivation_dag.json")).unwrap()
    }

    fn validate(data: &J, src: &Source) -> Result<(), String> {
        validate_dag_data(data, src, Options::default()).map(|_| ())
    }

    /// The control for the refusals below: the committed DAG validates as it stands.
    #[test]
    fn test_unedited_repository_validates() {
        validate(&J::parse(&dag_text()).unwrap(), &Source::repo()).unwrap();
    }

    #[test]
    fn retired_agda_document_cannot_supply_owe_350() {
        // The Agda check was retired on 2026-12-25; the v1 citation agda/README.md
        // now resolves to the Lean reconstruction ledger, so a missing ledger is
        // what the validator must report.
        let src = Source::repo()
            .with_override("agda/README.md", b"retired location")
            .with_missing("dag/derivations/owe_350_r7_presentation_paths/agda_lean_reconstruction_ledger.md");
        let error = validate(&J::parse(&dag_text()).unwrap(), &src).unwrap_err();
        assert_eq!(error, "Node OWE-350 references missing doc_ref: dag/derivations/owe_350_r7_presentation_paths/agda_lean_reconstruction_ledger.md");
    }

    #[test]
    fn test_transitive_change_fails_dag_validation() {
        // TorsorAndOperations is imported by ProfilePreorderAndGenerator, not by BinaryCoding.
        let rel = "fm/lean/TorsorAndOperations.lean";
        let mut bytes = std::fs::read(repo_path(rel)).unwrap();
        bytes.extend_from_slice(b"\n-- transitive edit that still compiles\n");
        let src = Source::repo().with_override(rel, bytes);
        let mut data = read_json("dag/derivation_dag.json").unwrap();
        // Only this module's receipt in the inventory: its direct imports are unchanged, so
        // only the closure can catch the edit (the inventory is checked before the nodes).
        let kept: Vec<Value> = data["lean_inventory"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|e| e["module"] == json!(MODULE))
            .cloned()
            .collect();
        assert_eq!(kept.len(), 1);
        data["lean_inventory"] = Value::Array(kept);
        let err = validate(&J::parse(&data.to_string()).unwrap(), &src).unwrap_err();
        let want = "computation_binary_coding_verification.json import_closure SHA-256 mismatch for fm/lean/TorsorAndOperations.lean";
        assert!(err.contains(want), "{err}");
    }

    #[test]
    fn recovered_observer_import_binds_the_original_source_bytes() {
        let module = module_config("Reasoning.FiniteCheckers").unwrap();
        let receipt = reviewed(&module);
        let rel = module_source_rel("ObserverHierarchy");
        assert!(receipt["import_closure"][&rel].is_string());
        assert!(receipt["direct_imports"].get(&rel).is_none());
        let mut bytes = std::fs::read(repo_path(&rel)).unwrap();
        bytes.extend_from_slice(b"\n-- changed archive source\n");
        let changed = Source::repo().with_override(&rel, bytes);
        let err = validate(&J::parse(&dag_text()).unwrap(), &changed).unwrap_err();
        assert!(err.contains(&format!("import_closure SHA-256 mismatch for {rel}")), "{err}");
    }

    #[test]
    fn scoped_project_receipt_binds_its_lake_configuration() {
        let module = module_config("Reasoning.RecoveredStructures").unwrap();
        let lakefile = module.scoped_lakefile.as_deref().unwrap();
        let bytes = std::fs::read(repo_path(lakefile)).unwrap();
        assert_eq!(reviewed(&module)["scoped_lakefile_sha256"], sha256_hex(&bytes));
        let changed = Source::repo().with_override(lakefile, [bytes.as_slice(), b"\n"].concat());
        let error = validate(&J::parse(&dag_text()).unwrap(), &changed).unwrap_err();
        assert!(error.contains("scoped Lake configuration mismatch"), "{error}");
    }

    #[test]
    fn unused_scoped_module_cannot_borrow_an_imported_source() {
        let config = module_config("Reasoning.RegimeControls").unwrap();
        let receipt = reviewed(&config);
        let mut sources = config.scoped_import_sources.clone();
        sources.insert("UnimportedModule".into(), sources["WitnessedDifference.Core"].clone());
        let mut dag = read_json("dag/derivation_dag.json").unwrap();
        dag["lean_inventory"] = json!([{
            "module": config.module, "source": receipt["source"], "receipt": config.receipt,
            "scoped_project": true, "scoped_import_sources": sources,
            "theorems_checked": receipt["theorems_checked"], "allowed_axioms": config.allowed_axioms,
        }]);
        let error = validate(&J::parse(&dag.to_string()).unwrap(), &Source::repo()).unwrap_err();
        assert_eq!(error, "Scoped import source UnimportedModule is outside the closure of Reasoning.RegimeControls");
    }

    #[test]
    fn recovered_structures_discharge_the_assigned_claims() {
        let dag = read_json("dag/derivation_dag.json").unwrap();
        let nodes: BTreeMap<_, _> = dag["nodes"].as_array().unwrap().iter()
            .map(|node| (node["id"].as_str().unwrap(), node)).collect();
        let edges = dag["edges"].as_array().unwrap();
        let statements = std::fs::read_to_string(repo_path(
            "fm/lean/ProofChecks/DerivationSources/Integration/Parallel5043054354/Statements.lean"
        )).unwrap();
        let groups: Vec<_> = statements.split("\n-- OWE-").skip(1).collect();
        assert_eq!(groups.len(), 50);
        for (number, group) in (4305..=4354).zip(groups) {
            let target = format!("OWE-{number}");
            let owner_number = if number == 4314 { 16400 } else { 16520 + number - 4305 };
            let owner = format!("DER-{owner_number}");
            assert!(group.starts_with(&format!("{number} · {owner} · ")));
            let obligation = nodes[target.as_str()];
            assert_eq!(obligation["status_detail"], "DISCHARGED_PROOF_OBLIGATION");
            let links: Vec<_> = edges.iter().filter(|e| e["to"] == target && e["kind"] == "extends_to").collect();
            assert_eq!(links.len(), 1, "{target}");
            assert_eq!(links[0]["from"], owner);
            let result = nodes[owner.as_str()];
            assert_eq!(result["status_detail"], "LEAN4_VERIFIED");
            let artifacts = &result["artifacts"];
            let prefix = format!("@{}.", artifacts["lean_module"].as_str().unwrap());
            let checked: Vec<_> = group.lines().filter_map(|line| line.trim().strip_prefix(&prefix)).collect();
            assert_eq!(json!(checked), artifacts["lean_theorems"], "{owner}");
            let source = obligation["artifacts"]["doc_refs"][0].as_str().unwrap();
            let digest = sha256_hex(&std::fs::read(repo_path(source)).unwrap());
            assert!(obligation["statement"].as_str().unwrap().contains(&format!("(sha256 {})", &digest[..12])));
        }
    }

    /// Validate the repository DAG with one receipt presented in an edited form.
    fn validate_with_receipt(mutate: impl Fn(&mut Value)) -> Result<(), String> {
        let config = module_config(MODULE).unwrap();
        let mut tampered = reviewed(&config);
        mutate(&mut tampered);
        let src = Source::repo().with_override(&config.receipt, tampered.to_string().into_bytes());
        validate(&J::parse(&dag_text()).unwrap(), &src)
    }

    #[test]
    fn test_dag_validator_rejects_omission_of_transitive_import() {
        let removed = "fm/lean/TorsorAndOperations.lean";
        let receipt = reviewed(&module_config(MODULE).unwrap());
        assert!(receipt["import_closure"].get(removed).is_some());
        assert!(receipt["direct_imports"].get(removed).is_none());
        let err = validate_with_receipt(|r| {
            r["import_closure"].as_object_mut().unwrap().remove(removed);
        })
        .unwrap_err();
        assert!(err.contains("import_closure omits transitive import fm/lean/TorsorAndOperations.lean"), "{err}");
    }

    #[test]
    fn test_dag_validator_rejects_a_source_outside_the_closure() {
        let extra = "lean4/Computation/Rewriting.lean";
        assert!(!import_closure(&repo_root(), MODULE).contains_key(extra));
        let digest = sha256_hex(&std::fs::read(repo_path(extra)).unwrap());
        let err = validate_with_receipt(|r| r["import_closure"][extra] = json!(digest)).unwrap_err();
        assert!(err.contains("import_closure lists lean4/Computation/Rewriting.lean"), "{err}");
    }

    #[test]
    fn test_validator_parser_follows_every_import_form() {
        for form in IMPORT_FORMS {
            let tmp = scratch_root(form);
            let closure: Vec<String> = import_closure(tmp.path(), "ScratchRoot").into_keys().collect();
            assert_eq!(closure.len(), 2, "{form}");
            assert_eq!(lean_import_closure_files(tmp.path(), "ScratchRoot"), closure, "{form}");
        }
    }

    #[test]
    fn quoted_keyword_and_numeric_module_names_bind_transitive_sources() {
        let tmp = TempDir::new("omega-quoted-imports-").unwrap();
        let lean = tmp.path().join("lean4");
        std::fs::create_dir(&lean).unwrap();
        std::fs::write(lean.join("ScratchRoot.lean"), "import «05_witness»\n").unwrap();
        std::fs::write(lean.join("05_witness.lean"), "import «all»\n").unwrap();
        let leaf = lean.join("all.lean");
        std::fs::write(&leaf, "def witness := 1\n").unwrap();

        let sources = ["lean4/05_witness.lean", "lean4/all.lean"];
        let recorded = import_closure(tmp.path(), "ScratchRoot");
        assert_eq!(recorded.keys().map(String::as_str).collect::<Vec<_>>(), sources);
        assert_eq!(lean_import_closure_files(tmp.path(), "ScratchRoot"), sources);
        std::fs::write(&leaf, "def witness := 2\n").unwrap();
        assert_ne!(recorded["lean4/all.lean"], import_closure(tmp.path(), "ScratchRoot")["lean4/all.lean"]);
    }

    #[test]
    fn test_checker_and_validator_read_the_same_closure() {
        let root = repo_root();
        let physical_sources = |paths: Vec<String>| {
            paths.iter().map(|path| recorded_lean_path(&root, path)).collect::<BTreeSet<_>>()
        };
        for config in modules().unwrap() {
            let checked = import_closure(&root, &config.module).into_keys().collect();
            let validated = lean_import_closure_files(&root, &config.module);
            assert_eq!(physical_sources(checked), physical_sources(validated), "{}", config.module);
        }
    }
}

// ---------------------------------------------------------------------------------------
// ImportClosureCompletenessTests (the parser half; the validator half is above)
// ---------------------------------------------------------------------------------------

const IMPORT_FORMS: [&str; 6] = [
    "import {m}",
    "public import {m}",
    "meta import {m}",
    "public meta import {m}",
    "import all {m}",
    "  import {m} -- trailing comment",
];

fn scratch_root(form: &str) -> TempDir {
    let tmp = TempDir::new("omega-scratch-").unwrap();
    let lean = tmp.path().join("lean4");
    std::fs::create_dir(&lean).unwrap();
    std::fs::write(lean.join("ScratchRoot.lean"), "module\n\nimport ScratchMiddle\n").unwrap();
    std::fs::write(lean.join("ScratchMiddle.lean"), form.replace("{m}", "ScratchLeaf") + "\n").unwrap();
    std::fs::write(lean.join("ScratchLeaf.lean"), "def witness := 1\n").unwrap();
    tmp
}

#[test]
fn test_closure_parser_follows_every_import_form() {
    for form in IMPORT_FORMS {
        let tmp = scratch_root(form);
        let closure: Vec<String> = import_closure(tmp.path(), "ScratchRoot").into_keys().collect();
        assert_eq!(closure, ["lean4/ScratchLeaf.lean", "lean4/ScratchMiddle.lean"], "{form}");
    }
    assert_eq!(lean_imported_modules("import «l1c_lp_cochains»"), ["l1c_lp_cochains"]);
    let flat = "Aleph.«0.1.4.0.0.SeparationProgress»";
    assert_eq!(lean_imported_modules(&format!("import {flat} B.C")), [flat, "B.C"]);
    let nested = "AnomalonCosmos.U1.«19L57G1».Core";
    assert_eq!(lean_imported_modules(&format!("import {nested} «05_witness» B.«Plain».C")),
               [nested, "«05_witness»", "B.Plain.C"]);
    assert_eq!(codex_check_common::lean_module_components(nested).unwrap(),
               ["AnomalonCosmos", "U1", "19L57G1", "Core"]);
    assert_eq!(module_source_rel(flat), "fm/lean/Aleph/0.1.4.0.0.SeparationProgress.lean");
    assert!(lean_imported_modules("import Aleph.«unclosed.1 Invalid.").is_empty());
    assert_eq!(lean_imported_modules("import A B.C -- D\nimport all\n-- import E\nimporting F\n"), ["A", "B.C"]);
    let previous = module_config("MinimalSeparation").unwrap();
    assert_eq!(previous.module, flat);
    let scoped = module_config("Reasoning.RegimeControls").unwrap();
    assert_eq!(scoped.scoped_import_sources["WitnessedDifference.Core"],
        "fm/lean/Math/Imported/WitnessedDifference/WitnessedDifference/Core.lean");
    assert!(codex_check_common::validate_scoped_import("X", "../old/X.lean").is_err());
}

// ---------------------------------------------------------------------------------------
// The mutation table, checked against the current sources without Lean
// ---------------------------------------------------------------------------------------

fn mutation_cases() -> Vec<Value> {
    let data = read_json("code/rust/checks/checks_g02/tests/data/lean_receipt_mutations.json").unwrap();
    data["cases"].as_array().unwrap().clone()
}

fn original_source(module: &str) -> String {
    String::from_utf8(std::fs::read(repo_path(&module_source_rel(module))).unwrap()).unwrap()
}

/// Apply one variant's edit; panics when its anchor is not in the source.
fn mutated_source(original: &str, variant: &Value, context: &str) -> String {
    match variant["edit"].as_str().unwrap() {
        "replace_first" => {
            let target = variant["target"].as_str().unwrap();
            assert!(original.contains(target), "{context}: target text is not in the source");
            original.replacen(target, variant["replacement"].as_str().unwrap(), 1)
        }
        "truncate_at_marker" => {
            let marker = variant["marker"].as_str().unwrap();
            let at = original.find(marker).unwrap_or_else(|| panic!("{context}: marker is not in the source"));
            original[..at].to_string() + variant["tail"].as_str().unwrap()
        }
        other => panic!("{context}: unknown edit {other}"),
    }
}

fn stated_count(variant: &Value, reviewed_count: i64) -> i64 {
    match &variant["theorems_checked"] {
        Value::String(s) if s == "reviewed" => reviewed_count,
        Value::String(s) if s == "reviewed_minus_1" => reviewed_count - 1,
        other => other.as_i64().expect("theorems_checked"),
    }
}

/// Every anchor is in its source, every variant changes the source, and the stated theorem
/// count is the number of line-initial `theorem` declarations of the mutated text (so the
/// table has not drifted from the sources). Whether a mutant builds is not checked here.
#[test]
fn test_mutation_table_matches_current_sources() {
    let cases = mutation_cases();
    assert_eq!(cases.len(), 27);
    let mut variants_seen = 0;
    let mut labels = BTreeSet::new();
    for case in &cases {
        let module = case["module"].as_str().unwrap();
        let config = module_config(module).unwrap();
        let expected = reviewed(&config);
        let reviewed_count = expected["theorems_checked"].as_i64().unwrap();
        let original = original_source(module);
        assert_eq!(theorem_full_names(&original, &config.namespace).len() as i64, reviewed_count, "{module}");
        for variant in case["variants"].as_array().unwrap() {
            let label = variant["label"].as_str().unwrap();
            let context = format!("{module} {label}");
            assert!(labels.insert(context.clone()), "{context}: duplicate");
            let mutated = mutated_source(&original, variant, &context);
            assert_ne!(mutated, original, "{context}");
            let count = theorem_full_names(&mutated, &config.namespace).len() as i64;
            assert_eq!(count, stated_count(variant, reviewed_count), "{context}: stated theorem count");
            if let Some(dep) = variant.get("dependency") {
                let theorem = dep["theorem"].as_str().unwrap();
                assert!(expected["dependencies"].get(theorem).is_some(), "{context}: {theorem} not in the receipt");
                if let Some(list) = dep.get("reviewed_list") {
                    assert_eq!(&expected["dependencies"][theorem], list, "{context}");
                }
            }
            variants_seen += 1;
        }
    }
    assert_eq!(variants_seen, 54);
}

// ---------------------------------------------------------------------------------------
// CompilableMutationTests: real Lean, gated
// ---------------------------------------------------------------------------------------

static LEAN_LOCK: Mutex<()> = Mutex::new(());

#[test]
fn scoped_project_checks_lakes_resolved_import_source() {
    if !lean_mutations_enabled("scoped_project_checks_lakes_resolved_import_source") {
        return;
    }
    let _serial = LEAN_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = TempDir::new_in(&repo_path(".lake/mutation-tests"), "scoped-import-").unwrap();
    let root = tmp.path();
    std::fs::copy(repo_path("lean-toolchain"), root.join("lean-toolchain")).unwrap();
    for dir in ["lean4", "alternate"] {
        std::fs::create_dir(root.join(dir)).unwrap();
        std::fs::write(root.join(dir).join("FixtureInput.lean"), "theorem input_ok : True := trivial\n").unwrap();
    }
    std::fs::write(root.join("lean4/FixtureResult.lean"),
        "import FixtureInput\nnamespace FixtureResult\ntheorem result_ok : True := input_ok\nend FixtureResult\n").unwrap();
    let set_input_root = |dir: &str| {
        let project = format!(
            "name = \"scoped_fixture\"\n[[lean_lib]]\nname = \"FixtureResult\"\nsrcDir = \"lean4\"\n\
             [[lean_lib]]\nname = \"FixtureInput\"\nsrcDir = \"{dir}\"\n"
        );
        std::fs::write(root.join("lakefile.toml"), project).unwrap();
    };
    let config = ModuleConfig {
        module: "FixtureResult".into(), namespace: "FixtureResult.".into(),
        allowed_axioms: BTreeSet::new(), imports: vec!["FixtureInput".into()],
        receipt: "FixtureResult.json".into(), standalone: false, scoped_lakefile: Some("lakefile.toml".into()),
        aliases: Vec::new(),
        scoped_import_sources: Default::default(),
    };
    set_input_root("lean4");
    assert_eq!(check(root, &config).unwrap().value()["theorems_checked"], 1);
    set_input_root("alternate");
    let error = check(root, &config).err().expect("Lake selected a different import source");
    assert!(error.contains("Scoped Lake source path mismatch for FixtureInput"), "{error}");
}

fn lean_mutations_enabled(test: &str) -> bool {
    if std::env::var("OMEGA_TEST_LEAN_MUTATIONS").as_deref() == Ok("1") {
        return true;
    }
    println!("SKIP {test}: real Lean mutation tests need OMEGA_TEST_LEAN_MUTATIONS=1");
    false
}

/// A Lake workspace under .lake/mutation-tests holding a copy of lean4/ and the three Lake
/// files; removed on drop.
fn make_temp_workspace() -> TempDir {
    let tmp = TempDir::new_in(&repo_path(".lake/mutation-tests"), "omega-mutation-").unwrap();
    for name in ["lean-toolchain", "lakefile.toml", "lake-manifest.json"] {
        std::fs::copy(repo_path(name), tmp.path().join(name)).unwrap();
    }
    copy_lean_sources(tmp.path());
    tmp
}

fn as_set(value: &Value) -> BTreeSet<String> {
    value.as_array().unwrap().iter().map(|a| a.as_str().unwrap().to_string()).collect()
}

fn run_mutation_cases(test: &str) {
    if !lean_mutations_enabled(test) {
        return;
    }
    let _serial = LEAN_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let cases: Vec<Value> = mutation_cases().into_iter().filter(|c| c["test"] == json!(test)).collect();
    assert!(!cases.is_empty(), "no mutation case is filed under {test}");
    let workspace = make_temp_workspace();
    let root = workspace.path();
    for case in &cases {
        let module = case["module"].as_str().unwrap();
        let config = module_config(module).unwrap();
        let expected = reviewed(&config);
        let reviewed_count = expected["theorems_checked"].as_i64().unwrap();
        let original = original_source(module);
        let path = recorded_lean_path(root, &module_source_rel(module));
        for variant in case["variants"].as_array().unwrap() {
            let context = format!("{module} {}", variant["label"].as_str().unwrap());
            std::fs::write(&path, mutated_source(&original, variant, &context)).unwrap();
            // The altered source really compiles.
            let actual = check(root, &config).unwrap_or_else(|e| panic!("{context}: {e}")).value();
            assert_eq!(actual["theorems_checked"], json!(stated_count(variant, reviewed_count)), "{context}");
            if let Some(dep) = variant.get("dependency") {
                let theorem = dep["theorem"].as_str().unwrap();
                let got = &actual["dependencies"][theorem];
                if let Some(list) = dep.get("reviewed_list") {
                    assert_eq!(&expected["dependencies"][theorem], list, "{context}");
                }
                if let Some(list) = dep.get("actual_list") {
                    assert_eq!(got, list, "{context}");
                }
                if let Some(set) = dep.get("actual_set") {
                    assert_eq!(as_set(got), as_set(set), "{context}");
                }
                if let Some(member) = dep.get("actual_contains") {
                    assert!(got.as_array().unwrap().contains(member), "{context}");
                }
            }
            assert!(verify_receipt(&actual, &expected, &config).is_err(), "{context}: mutant accepted");
            if case["accepts_own_regeneration"] == json!(true) {
                // Deliberate regeneration can accept drift, but needs mathematical review.
                verify_receipt(&actual, &actual.clone(), &config).unwrap_or_else(|e| panic!("{context}: {e}"));
            }
        }
        std::fs::write(&path, original.as_bytes()).unwrap();
    }
}

#[test]
fn test_crlf_source_census_preserves_theorem_dependencies() {
    let test = "test_crlf_source_census_preserves_theorem_dependencies";
    if !lean_mutations_enabled(test) {
        return;
    }
    let _serial = LEAN_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let (config, expected) = zero_equivalence();
    let source = original_source("ZeroEquivalence");
    assert!(!source.contains('\r'));
    let workspace = make_temp_workspace();
    let raw = source.replace('\n', "\r\n").into_bytes();
    std::fs::write(workspace.path().join("fm/lean/Studies/ZeroEquivalence.lean"), &raw).unwrap();
    let actual = check(workspace.path(), &config).unwrap().value();
    assert_eq!(actual["source_sha256"], json!(sha256_hex(&raw)));
    assert_eq!(actual["theorems_checked"], expected["theorems_checked"]);
    let sets: BTreeMap<_, _> = dependency_sets(&actual).unwrap();
    assert_eq!(sets, dependency_sets(&expected).unwrap());
}

/// The unmutated module, censused in a fresh workspace copy, reproduces its reviewed receipt.
#[test]
fn test_unmutated_census_reproduces_the_reviewed_receipt() {
    let test = "test_unmutated_census_reproduces_the_reviewed_receipt";
    if !lean_mutations_enabled(test) {
        return;
    }
    let _serial = LEAN_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let (config, expected) = zero_equivalence();
    let workspace = make_temp_workspace();
    let actual = check(workspace.path(), &config).unwrap().value();
    verify_receipt(&actual, &expected, &config).unwrap();
}

#[test]
fn test_unused_theorem_removal_and_weakening_are_rejected() {
    run_mutation_cases("test_unused_theorem_removal_and_weakening_are_rejected");
}

#[test]
fn test_profile_preorder_der25_theorem_removal_and_weakening_are_rejected() {
    run_mutation_cases("test_profile_preorder_der25_theorem_removal_and_weakening_are_rejected");
}

#[test]
fn test_local_global_der27_theorem_removal_and_weakening_are_rejected() {
    run_mutation_cases("test_local_global_der27_theorem_removal_and_weakening_are_rejected");
}

#[test]
fn test_torsor_der29_and_internal_metatheory_der28_mutations_are_rejected() {
    run_mutation_cases("test_torsor_der29_and_internal_metatheory_der28_mutations_are_rejected");
}

#[test]
fn test_wdp_slice_der34_to_der37_theorem_removal_and_weakening_are_rejected() {
    run_mutation_cases("test_wdp_slice_der34_to_der37_theorem_removal_and_weakening_are_rejected");
}

#[test]
fn test_layer6_scheduling_and_algebraic_ast_mutations_are_rejected() {
    run_mutation_cases("test_layer6_scheduling_and_algebraic_ast_mutations_are_rejected");
}

#[test]
fn test_layer6_foundations_transport_and_batches_ast_mutations_are_rejected() {
    run_mutation_cases("test_layer6_foundations_transport_and_batches_ast_mutations_are_rejected");
}

#[test]
fn test_wave2_and_projection_obstruction_ast_mutations_are_rejected() {
    run_mutation_cases("test_wave2_and_projection_obstruction_ast_mutations_are_rejected");
}

#[test]
fn test_shortened_quadrature_grid_is_rejected() {
    run_mutation_cases("test_shortened_quadrature_grid_is_rejected");
}

#[test]
fn test_restricted_power_rule_is_rejected() {
    run_mutation_cases("test_restricted_power_rule_is_rejected");
}
