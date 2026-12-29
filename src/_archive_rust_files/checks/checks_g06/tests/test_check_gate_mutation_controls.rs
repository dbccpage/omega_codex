//! Tests for the gate mutation controls (port of tests/test_check_gate_mutation_controls.py).
//! OPERATIONAL check.
//!
//! The decision is tested on Lean output and gate verdicts recorded from a Lean 4.33.0 run
//! of the seven controls (data/gate_mutation_controls_recorded_runs.json; the gate
//! verdicts were recorded from check() of scripts/check_primitive_difference.py). The Lean
//! run itself is gated by OMEGA_TEST_GATE_MUTATIONS=1 (or the repository's
//! OMEGA_TEST_LEAN_MUTATIONS=1) and needs a built .lake and the gate executable
//! `check_primitive_difference`.

use checks_g06::gate_mutation_controls as m;
use checks_g06::gate_mutation_controls::support::TempDir;
use checks_g06::gate_mutation_controls::{Control, LexicalPattern, Run, Runs};
use checks_g06::pyjson::J;
use codex_check_common::repo_root;
use serde_json::{json, Value};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

const RECORDED_RUNS: &str = include_str!("../data/gate_mutation_controls_recorded_runs.json");
const RECORDED_REPORT: &str = include_str!("../data/gate_mutation_controls_recorded_report.json");

fn recorded() -> Runs {
    let v: Value = serde_json::from_str(RECORDED_RUNS).unwrap();
    v["runs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|r| {
            (
                r["control"].as_str().unwrap().to_string(),
                Run {
                    returncode: r["returncode"].as_i64().unwrap() as i32,
                    output: r["output"].as_str().unwrap().to_string(),
                    gate_verdict: r["gate_verdict"].clone(),
                },
            )
        })
        .collect()
}

fn ok() -> Value {
    json!({"accepted": true})
}

fn pattern() -> Option<LexicalPattern> {
    m::gate_lexical_pattern(&repo_root().join(m::GATE_SOURCE))
}

fn allowed() -> BTreeSet<String> {
    m::gate_allowed(m::GATE_MODULE, &repo_root().join(m::GATE_TABLE)).unwrap()
}

fn decide(runs: &Runs) -> J {
    m::decide(runs, pattern().as_ref(), &allowed(), &m::controls())
}

fn decide_codes(runs: &Runs) -> Vec<String> {
    m::codes(&decide(runs))
}

#[derive(Default)]
struct Change<'a> {
    rc: Option<i32>,
    out: Option<&'a str>,
    replace: Option<(&'a str, &'a str)>,
    gate: Option<Value>,
}

fn with_run(cid: &str, change: Change) -> Runs {
    let mut runs = recorded();
    let run = runs.get_mut(cid).unwrap();
    if let Some(rc) = change.rc {
        run.returncode = rc;
    }
    if let Some(out) = change.out {
        run.output = out.to_string();
    }
    if let Some((old, new)) = change.replace {
        assert!(run.output.contains(old), "{cid}: nothing to replace");
        run.output = run.output.replace(old, new);
    }
    if let Some(gate) = change.gate {
        run.gate_verdict = gate;
    }
    runs
}

fn row<'a>(report: &'a J, cid: &str) -> &'a J {
    report["controls"].as_arr().unwrap().iter().find(|r| r["control"].as_str() == Some(cid)).unwrap()
}

fn strings(value: &J) -> Vec<&str> {
    value.as_arr().unwrap().iter().map(|x| x.as_str().unwrap()).collect()
}

// ---------------------------------------------------------------- GateReading

#[test]
fn test_pattern_read_from_gate_source() {
    let pattern = pattern().expect("the gate's lexical rule was not found in its source");
    for token in ["axiom", "sorry", "native_decide"] {
        assert!(pattern.contains(token), "{token}");
    }
    assert!(pattern.line_keywords.iter().any(|t| t == "axiom"));
    assert!(pattern.words.iter().any(|t| t == "native_decide"));
}

#[test]
fn test_pattern_absent_from_other_sources() {
    assert_eq!(m::lexical_pattern_in("pub fn check() {}\n"), None);
    assert_eq!(m::lexical_pattern_in("fn has_unsupported_declaration(s: &str) -> bool {\n    false\n}\n"), None);
    // Arrays after the function's closing brace are not its rule.
    let later = "fn has_unsupported_declaration(s: &str) -> bool {\n    false\n}\nconst W: [&str; 1] = [\"sorry\"];\n";
    assert_eq!(m::lexical_pattern_in(later), None);
    let found = m::lexical_pattern_in(
        "pub fn has_unsupported_declaration(s: &str) -> bool {\n    for w in [\"axiom\", \"opaque\"] { let _ = s[1..].len(); }\n    [\"sorry\", \"admit\",].iter().any(|w| s.contains(w))\n}\n",
    )
    .unwrap();
    assert_eq!(found.line_keywords, ["axiom", "opaque"]);
    assert_eq!(found.words, ["sorry", "admit"]);
    assert_eq!(m::gate_lexical_pattern(Path::new("no/such/gate.rs")), None);
}

#[test]
fn test_allowed_set_is_gate_policy() {
    let expected: BTreeSet<String> = ["propext", "Quot.sound"].iter().map(|s| s.to_string()).collect();
    assert_eq!(allowed(), expected);
    assert!(m::allowed_in("{\"modules\": []}", m::GATE_MODULE).is_err());
    let historical = serde_json::json!({"modules": [{"module": "MinimalSeparation", "allowed_axioms": ["propext"]}]});
    assert_eq!(m::allowed_in(&historical.to_string(), m::GATE_MODULE).unwrap(), BTreeSet::from(["propext".to_owned()]));
    let with_both = serde_json::json!({"modules": [
        {"module": "MinimalSeparation", "allowed_axioms": ["propext"]},
        {"module": m::GATE_MODULE, "allowed_axioms": ["Quot.sound"]}
    ]});
    assert_eq!(m::allowed_in(&with_both.to_string(), m::GATE_MODULE).unwrap(), BTreeSet::from(["Quot.sound".to_owned()]));
}

#[test]
fn test_printed_axioms_format() {
    assert_eq!(m::printed_axioms("'candidate' does not depend on any axioms\n", "candidate"), Some(vec![]));
    assert_eq!(m::printed_axioms("'other' depends on axioms: [propext]\n", "candidate"), None);
    assert_eq!(
        m::printed_axioms("x\n'candidate' depends on axioms: [propext,\n Quot.sound]\n", "candidate"),
        Some(vec!["propext".to_string(), "Quot.sound".to_string()])
    );
}

#[test]
fn test_lexical_hit_names_the_first_token() {
    let pattern = pattern().unwrap();
    let hit = |source: &str| m::lexical_hit(&pattern, source);
    assert_eq!(hit("-- sorry\ntheorem t : True := trivial\n").as_deref(), Some("sorry"));
    assert_eq!(hit("theorem t : True := by native_decide\n").as_deref(), Some("native_decide"));
    assert_eq!(hit("def x := 1\n  axiom a : False\n").as_deref(), Some("axiom"));
    assert_eq!(hit("opaque\tq : Nat\n").as_deref(), Some("opaque"));
    // Not first on its line, not followed by white space, or part of a longer word.
    assert_eq!(hit("def axiom_count := 1\n-- an axiom here\naxiom"), None);
    assert_eq!(hit("theorem sorry_not : admitted = admitted := rfl\n"), None);
    for control in m::controls() {
        let expected = control.expected.as_deref().and_then(|e| e.strip_prefix("gate_lexical:"));
        let source = format!("{}{}", m::PREAMBLE, control.body);
        assert_eq!(hit(&source).as_deref(), expected, "{}", control.id);
    }
}

#[test]
fn test_control_sources() {
    let controls = m::controls();
    let ids: Vec<&str> = controls.iter().map(|c| c.id.as_str()).collect();
    assert_eq!(
        ids,
        [
            "native_decide",
            "classical_em",
            "fabricated_axiom",
            "false_hypothesis",
            "statement_pin",
            "comment_sorry_lexical_only",
            "valid_control"
        ]
    );
    assert_eq!(controls.iter().filter(|c| c.expected.is_none()).count(), 1);
    assert!(m::PREAMBLE.contains("import Lean\n"));
    assert!(!m::gate_preamble().contains("import Lean"));
    assert!(m::gate_preamble().starts_with(&format!("import {}\nopen ", m::GATE_MODULE)));
    assert!(m::GUARD.contains(&format!("getConstInfo ``{}\n", m::ANCHOR)));
    assert!(m::GUARD.contains(&format!("(\"{}\" ++ \"\\t\" ++", m::MARKER.trim())));
    assert_eq!(m::REFUSAL_CODES.len(), 8);
}

// ---------------------------------------------------------------- Decision

#[test]
fn test_recorded_runs_pass_with_named_reasons() {
    let report = decide(&recorded());
    assert!(report["refusals"].is_empty(), "{}", report.dumps(None, false));
    let observed: Vec<(&str, Option<&str>)> = report["controls"]
        .as_arr()
        .unwrap()
        .iter()
        .map(|r| (r["control"].as_str().unwrap(), r["observed"].as_str()))
        .collect();
    assert_eq!(
        observed,
        [
            ("native_decide", Some("gate_lexical:native_decide")),
            ("classical_em", Some("gate_axioms:Classical.choice")),
            ("fabricated_axiom", Some("gate_lexical:axiom")),
            ("false_hypothesis", Some("script_vacuity:h")),
            ("statement_pin", Some("script_pin")),
            ("comment_sorry_lexical_only", Some("gate_lexical:sorry")),
            ("valid_control", None),
        ]
    );
}

#[test]
fn test_recorded_report_text_is_the_python_report() {
    // The text the Python check prints for the recorded runs (json.dumps, indent 1, sorted keys).
    let text = m::finished_report_text(decide(&recorded())) + "\n";
    assert_eq!(text, RECORDED_REPORT.replace("\r\n", "\n"));
}

#[test]
fn test_summary_splits_gate_and_script_refusals() {
    let summary = m::summary(&decide(&recorded()));
    assert_eq!(summary["kernel_controls_refused"].as_i128(), Some(5));
    assert_eq!(strings(&summary["refused_by_gate"]), ["classical_em", "fabricated_axiom", "native_decide"]);
    assert_eq!(strings(&summary["refused_by_script_only"]), ["false_hypothesis", "statement_pin"]);
    assert_eq!(strings(&summary["gate_accepts"]), ["false_hypothesis", "statement_pin"]);
}

#[test]
fn test_gate_refusal_is_the_gate_verdict_not_the_printed_axioms() {
    // The printed axioms still list Classical.choice; only the gate verdict decides.
    let report = decide(&with_run("classical_em", Change { gate: Some(ok()), ..Default::default() }));
    let row = row(&report, "classical_em");
    assert_eq!(row["layers"]["gate"], J::Null);
    assert_eq!(strings(&row["printed_outside_gate_set"]), ["Classical.choice"]);
    assert_eq!(m::codes(&report), ["CONTROL_ACCEPTED"]);
}

#[test]
fn test_printed_axioms_outside_gate_set_are_informational() {
    let report = decide(&recorded());
    assert_eq!(
        strings(&row(&report, "native_decide")["printed_outside_gate_set"]),
        ["candidate._native.native_decide.ax_1_1"]
    );
    assert_eq!(strings(&row(&report, "fabricated_axiom")["printed_outside_gate_set"]), ["fabricated"]);
}

#[test]
fn test_gate_reason_reads_both_list_styles() {
    // The Python gate printed repr(list) (single quotes); the Rust gate prints {:?} (double quotes).
    let allowed = allowed();
    let pattern = pattern();
    let reason = |error: &str| {
        m::gate_reason(&json!({"accepted": false, "error": error}), pattern.as_ref(), "", &allowed)
    };
    for list in ["['propext', 'Classical.choice', 'Quot.sound']", "[\"propext\", \"Classical.choice\", \"Quot.sound\"]"] {
        let error = format!("Unexpected theorem dependencies: candidate {list}\n");
        assert_eq!(reason(&error).as_deref(), Some("gate_axioms:Classical.choice"));
    }
    assert_eq!(
        reason("Unexpected theorem dependencies: candidate ['propext']").as_deref(),
        Some("gate_axioms")
    );
    assert_eq!(reason("Unexpected theorem dependencies: candidate").as_deref(), Some("gate_axioms"));
    assert_eq!(
        reason("Unsupported declaration or proof placeholder in module").as_deref(),
        Some("gate_lexical")
    );
    assert_eq!(reason("Unexpected Lean version\nmore").as_deref(), Some("gate_other:Unexpected Lean version"));
    assert_eq!(reason("").as_deref(), Some("gate_other:"));
    assert_eq!(m::gate_reason(&ok(), pattern.as_ref(), "", &allowed), None);
    for bad in [json!({"accepted": "yes"}), json!({}), json!(null), json!([true])] {
        assert_eq!(m::gate_reason(&bad, pattern.as_ref(), "", &allowed).as_deref(), Some("gate_malformed"));
    }
}

#[test]
fn test_injections_exact() {
    let one = |code: &str| vec![code.to_string()];
    let cases: Vec<(&str, &str, Vec<String>)> = vec![
        (
            "CONTROL_ACCEPTED",
            "classical_em_gate_axiom_test_deleted",
            decide_codes(&with_run("classical_em", Change { gate: Some(ok()), ..Default::default() })),
        ),
        (
            "CONTROL_WRONG_REASON",
            "vacuity_layer_blind",
            decide_codes(&with_run(
                "false_hypothesis",
                Change { replace: Some(("[\"h\"]", "[]")), ..Default::default() },
            )),
        ),
        (
            "VALID_CONTROL_REFUSED",
            "valid_pin_fails",
            decide_codes(&with_run(
                "valid_control",
                Change { replace: Some(("\"pinned\":true", "\"pinned\":false")), ..Default::default() },
            )),
        ),
        (
            "CONTROL_DID_NOT_COMPILE",
            "valid_exit_1",
            decide_codes(&with_run("valid_control", Change { rc: Some(1), ..Default::default() })),
        ),
        (
            "TARGET_UNANCHORED",
            "anchor_false",
            decide_codes(&with_run(
                "statement_pin",
                Change { replace: Some(("\"anchored\":true", "\"anchored\":false")), ..Default::default() },
            )),
        ),
        (
            "MALFORMED_OUTPUT",
            "gate_verdict_missing",
            decide_codes(&with_run(
                "valid_control",
                Change { gate: Some(json!({"accepted": "yes"})), ..Default::default() },
            )),
        ),
        (
            "MALFORMED_OUTPUT",
            "guard_line_missing",
            decide_codes(&with_run(
                "valid_control",
                Change { out: Some("'candidate' depends on axioms: [propext]\n"), ..Default::default() },
            )),
        ),
        (
            "MALFORMED_OUTPUT",
            "control_not_run",
            decide_codes(&{
                let mut runs = recorded();
                runs.remove("statement_pin");
                runs
            }),
        ),
        (
            "GATE_PATTERN_NOT_FOUND",
            "pattern_absent",
            m::codes(&m::decide(&recorded(), None, &allowed(), &m::controls())),
        ),
        ("BUILD_MISSING", "empty_lake_dir", {
            let tmp = TempDir::new("omega-gate-controls-test-").unwrap();
            let refusals = m::build_missing(tmp.path());
            m::codes(&J::Obj(vec![("refusals".to_string(), J::Arr(refusals))]))
        }),
    ];
    for (code, name, observed) in cases {
        assert_eq!(observed, one(code), "{name}");
    }
    for code in ["CONTROL_ACCEPTED", "GATE_PATTERN_NOT_FOUND", "BUILD_MISSING"] {
        assert!(m::REFUSAL_CODES.contains(&code));
    }
}

#[test]
fn test_wrong_gate_reason_is_refused() {
    // The gate refuses the fabricated axiom for its dependencies instead of lexically.
    let gate = json!({"accepted": false, "error": "Unexpected theorem dependencies: candidate ['fabricated', 'propext']"});
    let report = decide(&with_run("fabricated_axiom", Change { gate: Some(gate), ..Default::default() }));
    assert_eq!(m::codes(&report), ["CONTROL_WRONG_REASON"]);
    assert_eq!(report["refusals"][0]["observed"].as_str(), Some("gate_axioms:fabricated"));
    assert_eq!(report["refusals"][0]["expected"].as_str(), Some("gate_lexical:axiom"));
}

// ---------------------------------------------------------------- the executable, no Lean

fn check_exe() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_check_gate_mutation_controls"))
}

#[test]
fn test_build_missing_report_and_exit_code() {
    // A root without a built .lake: the single refusal BUILD_MISSING, and no process is run.
    let empty = TempDir::new("omega-gate-controls-root-").unwrap();
    let out = Command::new(check_exe()).env("OMEGA_CODEX_ROOT", empty.path()).output().unwrap();
    assert_eq!(out.status.code(), Some(1));
    let stdout = String::from_utf8(out.stdout).unwrap().replace("\r\n", "\n");
    let expected = "{\n \"controls\": [],\n \"gate_accepts\": [],\n \"kernel_controls_refused\": 0,\n \"label\": \"OPERATIONAL\",\n \"refusal_codes\": [\n  \"BUILD_MISSING\"\n ],\n \"refusals\": [\n  {\n   \"code\": \"BUILD_MISSING\",\n   \"module\": \"Aleph.\\u00ab0.1.4.0.0.SeparationProgress\\u00bb\"\n  }\n ],\n \"refused_by_gate\": [],\n \"refused_by_script_only\": []\n}\nREFUSED\n";
    assert_eq!(stdout, expected);
}

#[test]
fn test_usage_errors_exit_2() {
    for args in [vec!["--bogus"], vec!["--report"], vec!["--gate", "--report"]] {
        let out = Command::new(check_exe()).args(&args).output().unwrap();
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        assert!(String::from_utf8_lossy(&out.stderr).starts_with("usage: check_gate_mutation_controls"));
    }
    let help = Command::new(check_exe()).arg("--help").output().unwrap();
    assert_eq!(help.status.code(), Some(0));
}

#[test]
fn test_lake_stand_in_answers_build_as_built() {
    let tmp = TempDir::new("omega-gate-controls-shim-").unwrap();
    let shim = m::install_lake_shim(&tmp.path().join("shim"), &check_exe()).unwrap();
    assert_eq!(shim.file_stem().unwrap(), "lake");
    let out = Command::new(&shim)
        .args(["build", "GateControl_valid_control"])
        .env(m::SHIM_REAL_ROOT_ENV, tmp.path())
        .env(m::SHIM_REAL_LAKE_ENV, tmp.path().join("no-such-lake"))
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0));
    assert!(out.stdout.is_empty() && out.stderr.is_empty());
    // Any other call goes to the real lake; here that is a missing program, so it fails.
    let other = Command::new(&shim)
        .args(["env", "lean", "--version"])
        .env(m::SHIM_REAL_ROOT_ENV, tmp.path())
        .env(m::SHIM_REAL_LAKE_ENV, tmp.path().join("no-such-lake"))
        .output()
        .unwrap();
    assert_eq!(other.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&other.stderr).contains("cannot run the real lake"));
}

// ---------------------------------------------------------------- LeanControls (gated)

const SKIP: &str = "set OMEGA_TEST_GATE_MUTATIONS=1 to compile the Lean controls (needs lake build)";

fn lean_controls_enabled() -> bool {
    let on = |name: &str| std::env::var(name).as_deref() == Ok("1");
    on("OMEGA_TEST_GATE_MUTATIONS") || on("OMEGA_TEST_LEAN_MUTATIONS")
}

#[test]
fn test_live_controls() {
    if !lean_controls_enabled() {
        eprintln!("skipped: {SKIP}");
        return;
    }
    assert!(m::build_missing(&m::default_lib()).is_empty());
    let setup = m::GateSetup::default_for(&check_exe());
    let runs = m::run_controls(&m::controls(), &setup).unwrap();
    let report = decide(&runs);
    assert!(report["refusals"].is_empty(), "{}", report.dumps(Some(1), false));
    assert_eq!(strings(&m::summary(&report)["refused_by_script_only"]), ["false_hypothesis", "statement_pin"]);
}

#[test]
fn test_gate_with_axiom_test_deleted_lets_classical_em_through() {
    // The Python test rewrote the gate script with its axiom test replaced by `if False:`
    // and ran that copy. A compiled gate cannot be rewritten here: this test takes such a
    // gate executable from OMEGA_GATE_MUTANT_BIN (check_primitive_difference built with
    // the allowed-axiom test of lean_checker::check removed) and is skipped without it.
    if !lean_controls_enabled() {
        eprintln!("skipped: {SKIP}");
        return;
    }
    let Some(mutant) = std::env::var_os("OMEGA_GATE_MUTANT_BIN") else {
        eprintln!("skipped: set OMEGA_GATE_MUTANT_BIN to a gate executable built without its allowed-axiom test");
        return;
    };
    let controls: Vec<Control> =
        m::controls().into_iter().filter(|c| c.id == "classical_em" || c.id == "valid_control").collect();
    assert_eq!(controls.len(), 2);
    let mut setup = m::GateSetup::default_for(&check_exe());
    setup.gate_bin = PathBuf::from(mutant);
    let runs = m::run_controls(&controls, &setup).unwrap();
    let report = m::decide(&runs, pattern().as_ref(), &allowed(), &controls);
    let refusals: Vec<(&str, &str)> = report["refusals"]
        .as_arr()
        .unwrap()
        .iter()
        .map(|r| (r["code"].as_str().unwrap(), r["control"].as_str().unwrap()))
        .collect();
    assert_eq!(refusals, [("CONTROL_ACCEPTED", "classical_em")]);
}
