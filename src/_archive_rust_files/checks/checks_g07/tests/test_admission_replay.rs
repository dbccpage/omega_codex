//! Run the actual Lean walk and check its declared corpus with the finite oracle (former
//! tests/test_admission_replay.py).
//!
//! These tests need `lake` on PATH. Without it they fail, so a passing run means the Lean
//! comparison executed. Set `OMEGA_ALLOW_LEAN_SKIP=1` to let a machine without Lean skip them;
//! each then prints a line beginning `SKIPPED (not executed)` and returns (review of
//! 2026-11-17, finding 7: a skipped comparison must not read as an executed one). The build and the walk have a 60 second limit
//! each, so the Lean library must already be built.

use checks_g07::check_admission_replay::{run, run_walk};
use checks_g09::admission_replay_checks::{mutation_controls, verify_walk};
use checks_g09::pyjson::{parse, J};
use std::sync::OnceLock;

fn lake_on_path() -> bool {
    let Some(path) = std::env::var_os("PATH") else { return false };
    std::env::split_paths(&path).any(|dir| ["lake", "lake.exe"].iter().any(|name| dir.join(name).is_file()))
}

/// The walk output of the current Lean source, or `None` (after printing why) without lake.
fn walk(test: &str) -> Option<&'static J> {
    static WALKED: OnceLock<J> = OnceLock::new();
    if !lake_on_path() {
        if std::env::var("OMEGA_ALLOW_LEAN_SKIP").as_deref() == Ok("1") {
            eprintln!("SKIPPED (not executed) {test}: live replay checks require the pinned Lean toolchain");
            return None;
        }
        panic!("{test}: lake is not on PATH, so the Lean replay comparison cannot run; install the pinned toolchain or set OMEGA_ALLOW_LEAN_SKIP=1 to skip explicitly");
    }
    Some(WALKED.get_or_init(|| {
        // Build is explicit so stale oleans cannot stand in for current source.
        let build = run(&["lake", "build", "AdmissionReplay"]).expect("lake build AdmissionReplay");
        assert_eq!(build.code, Some(0), "{}{}", build.stdout, build.stderr);
        let output = run_walk().expect("run the walk");
        parse(&output).expect("walk output is JSON")
    }))
}

fn bounded(walk: &J) -> Vec<J> {
    walk.get("bounded").and_then(|b| b.as_arr()).expect("bounded list").clone()
}

#[test]
fn actual_lean_replay_and_independent_context_oracle() {
    let Some(walk) = walk("actual_lean_replay_and_independent_context_oracle") else { return };
    let result = verify_walk(walk).expect("the walk is accepted");
    let n = |k: &str| result.get(k).and_then(|v| v.as_i64()).expect("count");
    assert_eq!(n("accepted_bounded") + n("refused_bounded"), 365);
}

#[test]
fn corrupted_claims_rejected() {
    let Some(walk) = walk("corrupted_claims_rejected") else { return };
    match mutation_controls(walk).expect("every mutant is rejected") {
        J::Obj(results) => assert_eq!(results.len(), 5),
        other => panic!("not an object: {other:?}"),
    }
}

#[test]
fn missing_population_is_not_coverage() {
    let Some(walk) = walk("missing_population_is_not_coverage") else { return };
    let mut rows = bounded(walk);
    rows.pop();
    let mut changed = walk.clone();
    changed.set("bounded", J::Arr(rows));
    let error = verify_walk(&changed).expect_err("a missing row is refused").to_string();
    assert!(error.contains("population"), "{error}");
}

#[test]
fn repeated_row_cannot_replace_missing_case() {
    let Some(walk) = walk("repeated_row_cannot_replace_missing_case") else { return };
    let first = bounded(walk)[0].clone();
    let mut changed = walk.clone();
    changed.set("bounded", J::Arr(vec![first; 365]));
    let error = verify_walk(&changed).expect_err("a repeated row is refused").to_string();
    assert!(error.contains("coverage"), "{error}");
}
