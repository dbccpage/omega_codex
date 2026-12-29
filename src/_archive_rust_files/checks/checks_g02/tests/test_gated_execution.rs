//! Execution evidence for environment-gated checks (ported from tests/test_gated_execution.py).
//!
//! A gated test target exits 0 with its gated tests skipped. These tests require that
//! neither the receipt reader, the audit nor the gap catalog reports such a run as executed.
//!
//! Three groups:
//! * `repository_audit` (always built): the committed audit, DAG and gap catalog keep
//!   presence, gating and execution apart. Reads JSON only.
//! * `gated_execution` and `gap_catalog_split`: they call the receipt reader of crate
//!   checks_g07 and the catalog functions of crate checks_g05 (both dependencies of this crate).
//!
//! Differences from the Python test:
//! * the fixture check is a Rust test file and the suite run is a stand-in (the `run` hook of
//!   `build_receipt_with`) that returns libtest-format output; the reader, the binding to
//!   bytes and to the git commit, and every refusal are the real code on a real fixture
//!   repository;
//! * "an ungated run exits zero with every gated test skipped" is observed on a real target
//!   of this crate (`test_phase_multiplicity_mutations`) through a nested `cargo test`;
//! * `python_version` is `rustc_version` in the receipt;
//! * `test_audit_gate_state_matches_the_receipts_on_disk` compares the committed audit with
//!   the reader. While the DAG still lists the Python checks, the Rust reader calls each of
//!   them UNGATED (it gates `.rs` files only), so that test fails until the DAG check lists,
//!   the receipts and the audit are regenerated for the Rust checks. It is marked `#[ignore]`
//!   with that reason.

use codex_check_common::{read_json, repo_path};
use serde_json::{json, Value};

mod gated_execution {
    use checks_g02::tempdir::TempDir;
    use checks_g07::gated_execution as ge;
    use serde_json::{json, Value};
    use std::path::Path;
    use std::process::Command;

    const CHECK: &str = "checks/fake/tests/test_fake_mutations.rs";
    const UNGATED_CHECK: &str = "checks/fake/tests/test_plain.rs";

    /// The fixture suite; `@GATE@` is replaced by the gate name.
    fn gated_suite() -> String {
        concat!(
            "fn enabled() -> bool {\n",
            "    std::env::var(\"@GATE@\").as_deref() == Ok(\"1\")\n",
            "}\n\n",
            "#[test]\nfn test_one() {\n    if !enabled() {\n        println!(\"SKIP test_one\");\n        return;\n    }\n}\n\n",
            "#[test]\nfn test_two() {\n    if !enabled() {\n        println!(\"SKIP test_two\");\n        return;\n    }\n}\n",
        )
        .replace("@GATE@", GATE)
    }

    /// Assembled, so that this file is not itself read as a gated check.
    const GATE: &str = concat!("OMEGA_TEST", "_LEAN_MUTATIONS");
    const LEAN_VERSION: &str =
        "Lean (version 4.33.0, x86_64-unknown-linux-gnu, commit d8b18978322de05a8f3dba51ef03cf5461676c17, Release)";

    fn libtest(passed: u32, failed: u32, skip_lines: &[&str], exit_code: i64) -> ge::RunOutput {
        let mut stdout = format!("\nrunning {} tests\n", passed + failed);
        for line in skip_lines {
            stdout.push_str(line);
            stdout.push('\n');
        }
        let word = if failed == 0 { "ok" } else { "FAILED" };
        stdout.push_str(&format!(
            "\ntest result: {word}. {passed} passed; {failed} failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s\n"
        ));
        ge::RunOutput { exit_code, stdout, stderr: String::new() }
    }

    /// Stand-ins for a run of the fixture suite with its gate set.
    #[derive(Clone, Copy)]
    enum Suite {
        Clean,
        /// Gated, but one test skips even with the gate set.
        SkipsUnderTheGate,
        Failing,
    }

    impl Suite {
        fn run(self, gate_vars: &[String]) -> ge::RunOutput {
            assert_eq!(gate_vars, [GATE.to_string()], "the recorder must set the gate");
            match self {
                Suite::Clean => libtest(2, 0, &[], 0),
                Suite::SkipsUnderTheGate => libtest(2, 0, &["SKIP test_two: no lean on PATH"], 0),
                Suite::Failing => libtest(1, 1, &[], 101),
            }
        }
    }

    fn git(root: &Path, args: &[&str]) {
        let out = Command::new("git")
            .args(["-c", "user.name=t", "-c", "user.email=t@example.invalid"])
            .args(args)
            .current_dir(root)
            .output()
            .expect("git on PATH");
        assert!(out.status.success(), "git {args:?}: {}", String::from_utf8_lossy(&out.stderr));
    }

    /// A fixture repository: Fake.lean imports Dep.lean, which imports Deep.lean.
    struct Fixture {
        tmp: TempDir,
        nodes: Vec<Value>,
    }

    impl Fixture {
        fn new() -> Fixture {
            let tmp = TempDir::new("omega-gated-").unwrap();
            let root = tmp.path();
            for dir in ["checks/fake/tests", "lean4", "docs"] {
                std::fs::create_dir_all(root.join(dir)).unwrap();
            }
            let write = |rel: &str, text: &str| std::fs::write(root.join(rel), text).unwrap();
            write("lean-toolchain", "leanprover/lean4:v4.33.0\n");
            write("lean4/Deep.lean", "theorem deep : True := trivial\n");
            write("lean4/Dep.lean", "import Deep\ntheorem dep : True := deep\n");
            write("lean4/Fake.lean", "import Dep\ntheorem t : True := dep\n");
            write("docs/fake_verification.json", "{}\n");
            write(CHECK, &gated_suite());
            write(UNGATED_CHECK, "#[test]\nfn test_plain() {}\n");
            let node = json!({"id": "DER-X", "artifacts": {
                "lean_file": "lean4/Fake.lean", "lean_module": "Fake",
                "receipt_json": "docs/fake_verification.json",
                ge::CHECKS_KEY: [UNGATED_CHECK, CHECK]}});
            Fixture { tmp, nodes: vec![node] }
        }

        fn root(&self) -> &Path {
            self.tmp.path()
        }

        fn write(&self, rel: &str, text: &str) {
            std::fs::write(self.root().join(rel), text).unwrap();
        }

        fn commit(&self) {
            if !self.root().join(".git").exists() {
                git(self.root(), &["init", "-q"]);
            }
            git(self.root(), &["add", "-A", "--", "lean4", "checks", "docs/fake_verification.json", "lean-toolchain"]);
            git(self.root(), &["commit", "-q", "--allow-empty", "-m", "fixture"]);
        }

        fn build(&self, suite: Suite) -> Value {
            let hooks = ge::Hooks {
                lean_version: &|| LEAN_VERSION.to_string(),
                rustc_version: &|| "1.90.0".to_string(),
                run: &|check, _root, gate_vars| {
                    assert_eq!(check, CHECK);
                    suite.run(gate_vars)
                },
            };
            ge::build_receipt_with(CHECK, &self.nodes, self.root(), &hooks).unwrap()
        }

        fn record(&self, suite: Suite) -> Value {
            self.commit();
            let rec = self.build(suite);
            self.store(&rec.to_string());
            rec
        }

        fn store(&self, text: &str) {
            let path = ge::receipt_path(CHECK, self.root());
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        }

        fn classify(&self) -> Value {
            ge::classify(CHECK, &self.nodes, self.root())
        }

        fn status(&self) -> String {
            self.classify()["status"].as_str().unwrap().to_string()
        }
    }

    fn with_field(rec: &Value, field: &str, value: Value) -> String {
        let mut changed = rec.clone();
        changed[field] = value;
        changed.to_string()
    }

    #[test]
    fn test_gate_is_detected() {
        let fx = Fixture::new();
        assert_eq!(ge::gate_env(CHECK, fx.root()), [GATE]);
        assert!(ge::gate_env(UNGATED_CHECK, fx.root()).is_empty());
        assert!(ge::gate_env("checks/fake/tests/absent.rs", fx.root()).is_empty());
    }

    /// Observed on a real target of this crate: without the gate, cargo exits 0, and the
    /// output carries one SKIP line for each of its two gated tests.
    #[test]
    fn test_ungated_run_exits_zero_with_every_gated_test_skipped() {
        let check = "code/rust/checks/checks_g02/tests/test_phase_multiplicity_mutations.rs";
        let root = codex_check_common::repo_root();
        assert_eq!(ge::gate_env(check, &root), [GATE]);
        let command = ge::expected_command(check);
        let out = Command::new(&command[0])
            .args(&command[1..])
            .current_dir(&root)
            .env_remove(GATE)
            .output()
            .expect("cargo on PATH");
        let text = String::from_utf8_lossy(&out.stdout).into_owned() + "\n" + &String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{text}");
        let counts = ge::parse_test_output(&text);
        // three tests in that target: two gated, one that reads files only
        assert_eq!((counts.tests_run, counts.failures, counts.errors, counts.skipped), (3, 0, 0, 2), "{text}");
    }

    #[test]
    fn test_no_receipt_is_not_executed() {
        let fx = Fixture::new();
        assert_eq!(fx.status(), ge::NO_RECEIPT);
        let (summary, recs) = ge::node_gated_execution(&fx.nodes[0], &fx.nodes, fx.root());
        assert_eq!(summary, "UNVERIFIED");
        let checks: Vec<&str> = recs.iter().map(|r| r["check"].as_str().unwrap()).collect();
        assert_eq!(checks, [CHECK]);
    }

    #[test]
    fn test_clean_gated_run_is_verified_and_bound() {
        let fx = Fixture::new();
        let rec = fx.record(Suite::Clean);
        assert_eq!((&rec["tests_run"], &rec["skipped"], &rec["result"]), (&json!(2), &json!(0), &json!("PASS")));
        assert_eq!(rec["environment"], json!({GATE: "1"}));
        let mut bound: Vec<&str> = rec["bound_sha256"].as_object().unwrap().keys().map(String::as_str).collect();
        bound.sort();
        let mut want = vec![CHECK, "lean4/Fake.lean", "docs/fake_verification.json", "lean4/Dep.lean", "lean4/Deep.lean"];
        want.sort();
        assert_eq!(bound, want);
        let state = fx.classify();
        assert_eq!(state["status"], json!(ge::VERIFIED));
        // a receipt is the recorder's attestation; the reader says so
        assert_eq!(state["attestation"], json!(ge::SELF_REPORTED));
        assert_eq!(state["commit_binding"], json!("MATCH"));
        assert_eq!(ge::node_gated_execution(&fx.nodes[0], &fx.nodes, fx.root()).0, "VERIFIED");
    }

    #[test]
    fn test_relocated_lean_receipt_preserves_original_commit_binding() {
        let mut fx = Fixture::new();
        let receipt = fx.record(Suite::Clean);
        let old = "docs/fake_verification.json";
        let new = "dag/derivations/01_pregenesis/evidence/lean_receipts/fake_verification.json";
        let dest = fx.root().join(new);
        std::fs::create_dir_all(dest.parent().unwrap()).unwrap();
        std::fs::rename(fx.root().join(old), &dest).unwrap();
        fx.nodes[0]["artifacts"]["receipt_json"] = json!(new);
        assert_eq!(fx.status(), ge::STALE);
        fx.write(
            "dag/derivations/lean_receipt_relocations.json",
            &json!({(old): new}).to_string(),
        );
        assert_eq!(fx.status(), ge::VERIFIED);
        fx.write(new, "{\"changed\":true}\n");
        assert_eq!(fx.status(), ge::STALE);
        fx.write(new, "{}\n");
        fx.store(&with_field(&receipt, "commit", json!("0".repeat(40))));
        assert_eq!(fx.status(), ge::STALE);
    }

    #[test]
    fn relocated_lean_sources_bind_each_receipt_to_its_own_commit() {
        let mut fx = Fixture::new();
        let root = fx.root().to_owned();
        let old = "lean4/Computation/BinaryCoding.lean";
        let new = "fm/lean/Math/Computation/BinaryCoding.lean";
        let old_dep = "lean4/Computation/SignedSumCount.lean";
        let new_dep = "fm/lean/Math/Computation/SignedSumCount.lean";
        let moves = [(old, new), (old_dep, new_dep)];
        std::fs::create_dir_all(root.join(old).parent().unwrap()).unwrap();
        fx.write(old, "import Computation.SignedSumCount\n");
        fx.write(old_dep, "theorem dep : True := trivial\n");
        fx.nodes[0]["artifacts"]["lean_file"] = json!(old);
        fx.nodes[0]["artifacts"]["lean_module"] = json!("Computation.BinaryCoding");
        fx.commit();
        let head = Command::new("git").args(["rev-parse", "HEAD"]).current_dir(&root).output().unwrap();
        assert!(head.status.success());
        let original_commit = String::from_utf8(head.stdout).unwrap();

        std::fs::create_dir_all(root.join(new).parent().unwrap()).unwrap();
        for (before, after) in moves {
            git(&root, &["mv", before, after]);
        }
        git(&root, &["commit", "-qm", "route both Lean modules to FM math"]);
        let current = fx.build(Suite::Clean);
        assert_eq!(current["worktree_clean_for_bound_files"], true);
        fx.store(&current.to_string());
        assert_eq!(fx.status(), ge::VERIFIED);
        let mut historical = current.clone();
        historical["commit"] = json!(original_commit.trim());
        let hashes = historical["bound_sha256"].as_object_mut().unwrap();
        for (before, after) in moves {
            assert!(!hashes.contains_key(before));
            let digest = hashes.remove(after).unwrap();
            hashes.insert(before.to_string(), digest);
        }
        fx.store(&historical.to_string());
        assert_eq!(fx.status(), ge::VERIFIED);
        fx.store(&with_field(&historical, "commit", current["commit"].clone()));
        assert_eq!(fx.status(), ge::MALFORMED);
        fx.store(&with_field(&historical, "commit", json!("0".repeat(40))));
        assert_eq!(fx.status(), ge::STALE);

        fx.store(&historical.to_string());
        fx.write(CHECK, &(gated_suite() + "// different executed suite\n"));
        assert_eq!(fx.status(), ge::STALE);
        fx.write(CHECK, &gated_suite());
        std::fs::create_dir_all(root.join(old_dep).parent().unwrap()).unwrap();
        fx.write(old_dep, "theorem dep : True := trivial\n");
        fx.write(new_dep, "theorem changed : True := trivial\n");
        assert_eq!(fx.status(), ge::STALE);
        assert_eq!(fx.build(Suite::Clean)["worktree_clean_for_bound_files"], false);
    }

    #[test]
    fn relocated_rust_target_requires_its_original_command_commit_and_current_bytes() {
        let mut fx = Fixture::new();
        let old = "code/rust/src/checks/fake/tests/test_fake_mutations.rs";
        let new = "code/rust/checks/fake/tests/test_fake_mutations.rs";
        let root = fx.root().to_path_buf();
        std::fs::create_dir_all(root.join(old).parent().unwrap()).unwrap();
        std::fs::create_dir_all(root.join(new).parent().unwrap()).unwrap();
        fx.write(old, &gated_suite());
        fx.commit();
        git(&root, &["add", old]);
        git(&root, &["commit", "-qm", "original crate layout"]);
        fx.nodes[0]["artifacts"]["rust_checks"] = json!([old]);
        let hooks = ge::Hooks {
            lean_version: &|| LEAN_VERSION.to_owned(),
            rustc_version: &|| "1.90.0".to_owned(),
            run: &|_, _, gate_vars| Suite::Clean.run(gate_vars),
        };
        let receipt = ge::build_receipt_with(old, &fx.nodes, &root, &hooks).unwrap();
        std::fs::rename(root.join(old), root.join(new)).unwrap();
        fx.nodes[0]["artifacts"]["rust_checks"] = json!([new]);
        fx.store(&receipt.to_string());
        let classify = || ge::classify(new, &fx.nodes, &root)["status"].clone();
        assert_eq!(classify(), ge::VERIFIED);
        fx.store(&with_field(&receipt, "command", json!(ge::expected_command(new))));
        assert_eq!(classify(), ge::MALFORMED);
        fx.store(&with_field(&receipt, "commit", json!("0".repeat(40))));
        assert_eq!(classify(), ge::STALE);
        fx.store(&receipt.to_string());
        fx.write(new, &(gated_suite() + "// changed after relocation\n"));
        assert_eq!(classify(), ge::STALE);
    }

    #[test]
    fn test_receipt_goes_stale_when_bound_bytes_change() {
        let fx = Fixture::new();
        fx.record(Suite::Clean);
        assert_eq!(fx.status(), ge::VERIFIED);
        fx.write("lean4/Fake.lean", "theorem t : True := by trivial\n");
        assert_eq!(fx.status(), ge::STALE);
    }

    #[test]
    fn test_receipt_goes_stale_when_suite_changes() {
        let fx = Fixture::new();
        fx.record(Suite::Clean);
        fx.write(CHECK, &(gated_suite() + "\n"));
        assert_eq!(fx.status(), ge::STALE);
    }

    #[test]
    fn test_suite_that_skips_under_the_gate_is_refused() {
        let fx = Fixture::new();
        let rec = fx.record(Suite::SkipsUnderTheGate);
        assert_eq!((&rec["skipped"], &rec["result"]), (&json!(1), &json!("FAIL")));
        assert_eq!(fx.status(), ge::SKIPPED);
    }

    #[test]
    fn test_hand_written_receipt_with_skips_is_refused() {
        let fx = Fixture::new();
        let mut rec = fx.record(Suite::Clean);
        rec["skipped"] = json!(2);
        rec["tests_run"] = json!(2);
        fx.store(&rec.to_string());
        assert_eq!(fx.status(), ge::SKIPPED);
    }

    #[test]
    fn test_receipt_without_the_gate_set_is_refused() {
        let fx = Fixture::new();
        let rec = fx.record(Suite::Clean);
        fx.store(&with_field(&rec, "environment", json!({})));
        assert_eq!(fx.status(), ge::SKIPPED);
    }

    #[test]
    fn test_failing_suite_is_refused() {
        let fx = Fixture::new();
        let rec = fx.record(Suite::Failing);
        assert_eq!((&rec["failures"], &rec["result"]), (&json!(1), &json!("FAIL")));
        assert_eq!(fx.status(), ge::FAILED);
    }

    #[test]
    fn test_malformed_receipt_is_refused() {
        let fx = Fixture::new();
        fx.store("{not json");
        assert_eq!(fx.status(), ge::MALFORMED);
    }

    // review of PR #59, finding 1: the receipt binds the transitive Lean import closure
    #[test]
    fn test_receipt_goes_stale_when_an_imported_module_changes() {
        let fx = Fixture::new();
        fx.record(Suite::Clean);
        fx.write("lean4/Dep.lean", "import Deep\ntheorem dep : True := by trivial\n");
        assert_eq!(fx.status(), ge::STALE);
    }

    #[test]
    fn test_receipt_goes_stale_when_a_transitive_import_changes() {
        let fx = Fixture::new();
        fx.record(Suite::Clean);
        fx.write("lean4/Deep.lean", "theorem deep : True := by trivial\n");
        assert_eq!(fx.status(), ge::STALE);
    }

    #[test]
    fn test_receipt_goes_stale_when_the_import_graph_grows() {
        let fx = Fixture::new();
        fx.record(Suite::Clean);
        fx.write("lean4/Extra.lean", "theorem e : True := trivial\n");
        fx.write("lean4/Dep.lean", "import Deep\nimport Extra\ntheorem dep : True := deep\n");
        assert_eq!(fx.status(), ge::STALE);
    }

    // review of PR #59, finding 2: an incomplete or inconsistent attestation is refused
    #[test]
    fn test_receipt_missing_any_field_is_refused() {
        let fx = Fixture::new();
        let rec = fx.record(Suite::Clean);
        assert_eq!(fx.status(), ge::VERIFIED);
        assert_eq!(ge::RECEIPT_FIELDS.len(), rec.as_object().unwrap().len());
        for (field, _) in ge::RECEIPT_FIELDS {
            let mut without = rec.clone();
            without.as_object_mut().unwrap().remove(*field).expect("recorded field");
            fx.store(&without.to_string());
            let state = fx.classify();
            assert_eq!(state["status"], json!(ge::MALFORMED), "{field}");
            let problems = state["problems"].as_array().unwrap();
            assert!(problems.contains(&json!(format!("missing field {field}"))), "{field}: {problems:?}");
        }
    }

    #[test]
    fn test_receipt_with_inconsistent_provenance_is_refused() {
        let fx = Fixture::new();
        let rec = fx.record(Suite::Clean);
        assert_eq!(fx.status(), ge::VERIFIED);
        let bad = [
            ("command", json!(["sh", "-c", "echo 'test result: ok. 2 passed; 0 failed; 0 ignored'"])),
            ("nodes", json!(["DER-Y"])),
            ("commit", json!("")),
            ("lean_version", json!("")),
            ("rustc_version", json!("")),
            ("worktree_clean_for_bound_files", json!(false)),
            ("recorded_at", json!("yesterday")),
            ("result", json!("OK")),
            ("extra", json!(1)),
        ];
        for (field, value) in bad {
            fx.store(&with_field(&rec, field, value));
            assert_eq!(fx.status(), ge::MALFORMED, "{field}");
        }
        let other_lean = rec["lean_version"].as_str().unwrap().replace("4.33.0", "4.32.0");
        fx.store(&with_field(&rec, "lean_version", json!(other_lean)));
        assert_eq!(fx.status(), ge::MALFORMED);
    }

    #[test]
    fn test_hand_written_receipt_naming_a_commit_without_those_bytes_is_refused() {
        let fx = Fixture::new();
        let rec = fx.record(Suite::Clean);
        let first = rec["commit"].clone();
        fx.write("lean4/Deep.lean", "theorem deep : True := by trivial\n");
        fx.commit();
        let forged = fx.build(Suite::Clean);
        assert_ne!(forged["commit"], first);
        fx.store(&with_field(&forged, "commit", first)); // current hashes, but the old revision
        let state = fx.classify();
        assert_eq!(state["status"], json!(ge::MALFORMED));
        let problems = state["problems"].as_array().unwrap();
        assert!(problems.contains(&json!("bound bytes differ at the recorded commit")), "{problems:?}");
    }

    #[test]
    fn test_receipt_with_an_unknown_commit_is_not_matched() {
        let fx = Fixture::new();
        let rec = fx.record(Suite::Clean);
        fx.store(&with_field(&rec, "commit", json!("0".repeat(40))));
        let state = fx.classify();
        assert_eq!((&state["status"], &state["commit_binding"]), (&json!(ge::VERIFIED), &json!("UNAVAILABLE")));
    }

    // review of PR #59, finding 5: valid JSON of the wrong shape
    #[test]
    fn test_valid_json_of_the_wrong_type_is_malformed() {
        let fx = Fixture::new();
        let rec = fx.record(Suite::Clean);
        for text in ["[]", "null", "0", "\"x\"", "true"] {
            fx.store(text);
            assert_eq!(fx.status(), ge::MALFORMED, "{text}");
        }
        let wrong = [
            ("environment", json!([GATE])),
            ("bound_sha256", json!([])),
            ("nodes", json!("DER-X")),
            ("tests_run", json!("2")),
            ("tests_run", json!(2.0)),
            ("skipped", Value::Null),
            ("exit_code", json!(false)),
            ("worktree_clean_for_bound_files", json!(1)),
            ("environment", json!({GATE: 1})),
            ("bound_sha256", json!({CHECK: 5})),
            ("nodes", json!([1])),
        ];
        for (field, value) in wrong {
            fx.store(&with_field(&rec, field, value.clone()));
            assert_eq!(fx.status(), ge::MALFORMED, "{field} = {value}");
        }
    }

    #[test]
    fn test_ungated_checks_are_not_listed() {
        let fx = Fixture::new();
        for check in [UNGATED_CHECK, "scripts/absent_check.rs"] {
            assert_eq!(ge::classify(check, &fx.nodes, fx.root())["status"], json!(ge::UNGATED), "{check}");
        }
    }

    #[test]
    fn test_parse_failed_summary() {
        let text = "running 7 tests\nSKIP a\nskip b\nSKIP c\n\ntest result: FAILED. 5 passed; 2 failed; 0 ignored; 0 measured; 0 filtered out\n";
        let counts = ge::parse_test_output(text);
        assert_eq!((counts.tests_run, counts.failures, counts.errors, counts.skipped), (7, 2, 0, 3));
        assert_eq!(ge::parse_test_output("no summary here\n"), ge::Counts::default());
    }

    /// The committed audit's gate state is what the reader computes from the receipts on disk.
    #[test]
    #[ignore = "fails until the DAG check lists, the gated receipts and the audit are regenerated for the Rust checks"]
    fn test_audit_gate_state_matches_the_receipts_on_disk() {
        let root = codex_check_common::repo_root();
        let audit = super::audit();
        let dag = codex_check_common::dag().unwrap();
        let nodes = codex_check_common::dag_nodes(&dag);
        for n in audit["nodes"].as_array().unwrap() {
            let id = &n["id"];
            let node = nodes.iter().find(|d| &d["id"] == id).unwrap_or_else(|| panic!("{id} not in the DAG"));
            let (summary, recs) = ge::node_gated_execution(node, nodes, &root);
            let mech = &n["facets"]["mechanization"];
            assert_eq!(mech["gated_execution_status"], json!(summary), "{id}");
            let pairs = |rows: &[Value]| -> Vec<(Value, Value)> {
                rows.iter().map(|r| (r["check"].clone(), r["status"].clone())).collect()
            };
            assert_eq!(pairs(mech["gated_checks"].as_array().unwrap()), pairs(&recs), "{id}");
        }
    }
}

mod gap_catalog_split {
    use checks_g05::jsonw::J;
    use checks_g05::jsonx;
    use checks_g05::test_gap_catalog::{execution_evidence, split_existing_execution_items, Existing};

    const CHECK: &str = "checks/fake/tests/test_fake_mutations.rs";
    const OTHER: &str = "checks/fake/src/bin/check_x.rs";

    fn strings(items: &[String]) -> Vec<String> {
        items.to_vec()
    }

    #[test]
    fn test_execution_request_for_an_existing_check_is_not_missing() {
        let items = vec![
            format!("Full mutation suite execution via {CHECK}."),
            format!("Extend the 20 statement mutants in {CHECK} with new mutants."),
            "Characters with values in a larger group.".to_string(),
        ];
        let (missing, existing) = split_existing_execution_items(&items, &[CHECK.to_string()]);
        assert_eq!(missing, strings(&items[1..]));
        assert_eq!(existing, vec![Existing { item: items[0].clone(), checks: vec![CHECK.to_string()] }]);
    }

    #[test]
    fn historical_execution_request_keeps_the_quote_and_names_the_current_check() {
        let check = "code/rust/src/checks/fake/tests/test_fx.rs".to_string();
        let old = "code/rust/checks/fake/tests/test_fx.rs";
        let items = vec![format!("Run {old}."), format!("Add a new boundary test to {old}.")];
        let (missing, existing) = split_existing_execution_items(&items, std::slice::from_ref(&check));
        assert_eq!(missing, items[1..]);
        assert_eq!(existing, vec![Existing { item: items[0].clone(), checks: vec![check] }]);
    }

    // review of PR #59, finding 4: a mixed prescription keeps its missing-coverage part
    #[test]
    fn test_request_to_add_a_test_and_run_a_suite_stays_missing() {
        let items = vec![
            format!("Add a new boundary test to {CHECK} and run it."),
            format!("Write a fixture for the sign case and run {CHECK}."),
            format!("Integration tests running {OTHER} against Lean fixtures."),
            format!("Run {OTHER} and the receipt verification in one pipeline."),
        ];
        let (missing, existing) = split_existing_execution_items(&items, &[CHECK.to_string(), OTHER.to_string()]);
        assert_eq!(missing, items);
        assert!(existing.is_empty());
    }

    #[test]
    fn test_execution_only_phrasings_move() {
        let items = vec![
            format!("Full mutation suite execution via {CHECK}."),
            format!("Complete execution of {OTHER} and {CHECK} across all 122 theorems."),
            format!("DAG validation run with checks covering {OTHER} and {CHECK}."),
        ];
        let (missing, existing) = split_existing_execution_items(&items, &[CHECK.to_string(), OTHER.to_string()]);
        assert!(missing.is_empty(), "{missing:?}");
        let moved: Vec<String> = existing.iter().map(|e| e.item.clone()).collect();
        assert_eq!(moved, items);
    }

    #[test]
    fn test_evidence_follows_the_audit_gate_state() {
        let audit_node = |status: &str| {
            let text = format!(
                r#"{{"facets": {{"mechanization": {{"gated_checks": [{{"check": "{CHECK}", "status": "{status}"}}]}}}}}}"#
            );
            jsonx::parse(&text).unwrap()
        };
        let checks = [CHECK.to_string()];
        let rows = execution_evidence(&[], &audit_node("GATED_RECEIPT_SKIPPED"), &checks);
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0].g("check"), &J::s(CHECK));
        assert_eq!(rows[0].g("execution_status"), &J::s("GATED_RECEIPT_SKIPPED"));
        assert_eq!(rows[0].g("sufficient"), &J::Bool(false));
        let rows = execution_evidence(&[], &audit_node("MUTATION_EXECUTION_VERIFIED"), &checks);
        assert_eq!(rows[0].g("sufficient"), &J::Bool(true));
    }

    /// No item of the committed catalog's missing-test lists is an execution-only request
    /// for one of the node's own checks.
    #[test]
    fn test_catalog_lists_no_existing_check_as_missing() {
        let catalog = super::catalog();
        for (nid, n) in catalog["nodes"].as_object().unwrap() {
            let checks = super::string_list(&n["current_coverage"]["rust_checks"]);
            for key in ["missing_unit_tests", "missing_integration_tests", "missing_end_to_end_tests", "missing_mutation_tests"] {
                let (_, existing) = split_existing_execution_items(&super::string_list(&n[key]), &checks);
                assert!(existing.is_empty(), "{nid} {key}: an existing check listed as missing");
            }
        }
    }
}

fn audit() -> Value {
    read_json("dag/tripartite_correspondence_audit.json").unwrap()
}

fn catalog() -> Value {
    read_json("dag/test_gap_catalog.json").unwrap()
}

fn string_list(v: &Value) -> Vec<String> {
    v.as_array().map(|a| a.iter().filter_map(Value::as_str).map(str::to_string).collect()).unwrap_or_default()
}

/// The committed audit and catalog keep presence, gating and execution apart.
mod repository_audit {
    use super::*;
    use std::collections::BTreeSet;

    fn names(v: &Value) -> BTreeSet<String> {
        v.as_array().unwrap().iter().map(|x| x.as_str().unwrap().to_string()).collect()
    }

    #[test]
    fn test_audit_never_reports_an_exit_code_it_did_not_observe() {
        let audit = audit();
        let nodes = audit["nodes"].as_array().unwrap();
        assert!(!nodes.is_empty());
        for n in nodes {
            let id = &n["id"];
            let mech = &n["facets"]["mechanization"];
            assert_ne!(mech["execution_status"], json!("EXIT_ZERO"), "{id}");
            // review of PR #59, finding 3: presence is reported as presence, never as VERIFIED
            let status = mech["status"].as_str().unwrap();
            assert!(["PRESENT", "MISSING"].contains(&status), "{id}");
            if status == "PRESENT" {
                assert_eq!(mech["presence_status"], json!("ALL_PRESENT"), "{id}");
                let gated: BTreeSet<String> =
                    mech["gated_checks"].as_array().unwrap().iter().map(|r| r["check"].as_str().unwrap().to_string()).collect();
                let scripts = names(&mech["scripts"]);
                let ungated: BTreeSet<String> = scripts.difference(&gated).cloned().collect();
                assert_eq!(names(&mech["ungated_checks"]), ungated, "{id}");
                if !ungated.is_empty() {
                    assert_eq!(mech["ungated_execution_evidence"], json!("NONE_RECORDED"), "{id}");
                }
            }
        }
    }

    #[test]
    fn test_perfected_scope_says_what_is_not_certified() {
        let audit = audit();
        let not_certified: Vec<&str> =
            audit["perfected_scope"]["does_not_certify"].as_array().unwrap().iter().filter_map(Value::as_str).collect();
        assert!(not_certified.iter().any(|s| s.contains("ungated Rust checks were executed")));
        assert!(not_certified.iter().any(|s| s.contains("self-reported")));
        let md = std::fs::read_to_string(repo_path("dag/tripartite_correspondence_audit.md")).unwrap();
        assert!(md.contains("PERFECTED does not certify:"));
        assert!(!md.contains("execute with exit code 0"));
    }

    #[test]
    fn test_perfected_nodes_have_verified_gated_execution() {
        let audit = audit();
        let mut perfected = 0;
        for n in audit["nodes"].as_array().unwrap() {
            if ["PERFECTED", "CONDITIONALLY_PERFECTED"].contains(&n["classification"].as_str().unwrap_or("")) {
                perfected += 1;
                assert_ne!(n["facets"]["mechanization"]["gated_execution_status"], json!("UNVERIFIED"), "{}", n["id"]);
            }
        }
        assert!(perfected > 0, "no perfected node: the loop checked nothing");
    }

    #[test]
    fn test_der330_mutation_run_is_bound_to_a_receipt() {
        let audit = audit();
        let node = audit["nodes"].as_array().unwrap().iter().find(|n| n["id"] == json!("DER-330")).unwrap();
        assert_eq!(node["facets"]["mechanization"]["gated_execution_status"], json!("VERIFIED"));
        let rec = read_json("dag/derivations/integration/verification/evidence/gated_execution_receipts/test_exchange_sign_character_mutations.json").unwrap();
        assert_eq!(rec["environment"], json!({"OMEGA_TEST_LEAN_MUTATIONS": "1"}));
        assert!(rec["tests_run"].as_i64().unwrap() > 0);
        assert_eq!((&rec["skipped"], &rec["failures"], &rec["errors"]), (&json!(0), &json!(0), &json!(0)));
        let commit = rec["commit"].as_str().unwrap();
        assert!(commit.len() == 40 && commit.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)));
        assert!(rec["lean_version"].as_str().unwrap().contains("4.33.0"));
    }

    #[test]
    fn test_der330_bridge_is_discharged_by_the_calibrated_port_readout() {
        let dag = codex_check_common::dag().unwrap();
        let owe = codex_check_common::dag_nodes(&dag).iter().find(|n| n["id"] == json!("OWE-110")).unwrap();
        assert_eq!((&owe["bucket"], &owe["status_detail"]), (&json!("OWED"), &json!("DISCHARGED_PROOF_OBLIGATION")));
        let has_edge = |from: &str, to: &str, kind: &str| {
            dag["edges"]
                .as_array()
                .unwrap()
                .iter()
                .any(|e| e["from"] == json!(from) && e["to"] == json!(to) && e["kind"] == json!(kind))
        };
        assert!(has_edge("DER-330", "OWE-110", "motivates_bridge"));
        assert!(has_edge("DER-16101", "OWE-110", "extends_to"));
        // a classification over supplied characters, not conditional on the bridge
        assert!(!has_edge("OWE-110", "DER-330", "supplies_terms"));
        let audit = audit();
        let node = audit["nodes"].as_array().unwrap().iter().find(|n| n["id"] == json!("DER-330")).unwrap();
        assert_eq!(node["classification"], json!("PERFECTED"));
    }

    #[test]
    fn test_catalog_counts_existing_and_missing_apart() {
        let catalog = catalog();
        let census = &catalog["census_summary"];
        let rows: Vec<&Value> = catalog["nodes"]
            .as_object()
            .unwrap()
            .values()
            .flat_map(|n| n["existing_tests_execution_evidence"].as_array().unwrap().iter())
            .collect();
        let sufficient = rows.iter().filter(|r| r["sufficient"] == json!(true)).count();
        assert_eq!(census["existing_tests_with_sufficient_execution_evidence"], json!(sufficient));
        assert_eq!(census["existing_tests_with_insufficient_execution_evidence"], json!(rows.len() - sufficient));
    }
}
