//! Regression tests for the local CI entry point (isolation, honest verdicts)
//! and for the neighbour files it works with, read as data:
//!   anomalon/omega_engine/operations/operations/cicd/local_ci/run.ps1   anomalon/omega_engine/operations/operations/cicd/local_ci/Dockerfile   anomalon/omega_engine/operations/operations/cicd/gates.toml
//!
//! They use small temporary git repositories and scripted runners; they do not
//! start containers and do not start the selector. The selection tests of the
//! Python suite (`select_checks`) are not here: the selector is a different
//! program, ported in another crate.

use checks_g06::ci_entry as entry;
use checks_g06::ci_entry::{CiError, Paths, Rc};
use checks_g06::pyjson::J;
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

// ---------------------------------------------------------------- helpers

/// A fresh directory under the system temp directory, removed on drop.
struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> TempDir {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let n = NEXT.fetch_add(1, Ordering::SeqCst);
        let dir = std::env::temp_dir().join(format!("omega-ci-test-{}-{n}-{tag}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        TempDir(dir)
    }
    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn neighbour(rel: &str) -> String {
    let path = codex_check_common::repo_path(rel);
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

fn git(dir: &Path, args: &[&str]) -> String {
    let out = Command::new("git")
        .arg("-C")
        .arg(dir)
        .args(["-c", "user.name=CI", "-c", "user.email=ci@example.org", "-c", "core.autocrlf=false"])
        .args(args)
        .output()
        .unwrap();
    assert!(out.status.success(), "git {args:?}: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).unwrap().trim().to_string()
}

fn write(root: &Path, rel: &str, text: &str) {
    let path = root.join(rel);
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(path, text).unwrap();
}

/// A source repository with two commits and the paths of a run against it.
struct Fixture {
    _td: TempDir,
    source: PathBuf,
    paths: Paths,
    first: String,
    second: String,
}

const ODD_NAME: &str = "tests/test space \u{3bb}.py";

fn fixture(tag: &str) -> Fixture {
    let td = TempDir::new(tag);
    let source = td.path().join("source");
    std::fs::create_dir_all(&source).unwrap();
    git(&source, &["init", "-q"]);
    write(&source, "scripts/tool.py", "x = 1\n");
    git(&source, &["add", "-A"]);
    git(&source, &["commit", "-q", "-m", "base"]);
    let first = git(&source, &["rev-parse", "HEAD"]);
    write(&source, ODD_NAME, "y = 2\n");
    write(&source, "scripts/tool.py", "x = 3\n");
    git(&source, &["add", "-A"]);
    git(&source, &["commit", "-q", "-m", "change"]);
    let second = git(&source, &["rev-parse", "HEAD"]);
    let paths = Paths {
        src: source.join(".git"),
        work: td.path().join("work").join("repo"),
        out: td.path().join("out"),
        lock: td.path().join("work").join(".omega-ci.lock"),
    };
    std::fs::create_dir_all(&paths.out).unwrap();
    std::fs::create_dir_all(paths.work.parent().unwrap()).unwrap();
    Fixture { _td: td, source, paths, first, second }
}

fn strs(items: &[&str]) -> Vec<String> {
    items.iter().map(|s| s.to_string()).collect()
}

// ---------------------------------------------------------------- honest verdicts

#[test]
fn skips_are_not_passes() {
    assert_eq!(entry::classify(Rc::Code(0), "Ran 3 tests\n\nOK (skipped=2)\n", false), "SKIPPED");
    assert_eq!(entry::classify(Rc::Code(0), "==== 4 passed, 1 skipped in 0.1s ====\n", false), "SKIPPED");
    assert_eq!(entry::classify(Rc::Code(0), "Ran 3 tests\n\nOK\n", false), "PASS");
    assert_eq!(entry::classify(Rc::Code(0), "OK (skipped=2)\n", true), "PASS");
    assert_eq!(entry::classify(Rc::Code(1), "FAILED (failures=1)\n", false), "FAIL");
    assert_eq!(entry::classify(Rc::Timeout, "", false), "TIMEOUT");
}

#[test]
fn skip_patterns_need_word_boundaries() {
    assert_eq!(entry::skipped_count("OK (skipped=2)\n3 skipped, 10 skipped\n"), 15);
    assert_eq!(entry::skipped_count("unskipped=4 x7 skipped 5 skippedy skipped= 6skipped"), 0);
    assert_eq!(entry::skipped_count("12 skipped"), 12);
    assert_eq!(entry::skipped_count("skipped=0, 0 skipped"), 0);
    // What the patterns do not read: cargo's wording for tests that did not run.
    assert_eq!(entry::skipped_count("test result: ok. 3 passed; 0 failed; 2 ignored;"), 0);
}

#[test]
fn lean_items_run_with_strict_artifact_env() {
    assert_eq!(entry::STRICT_LEAN_ENV, [("OMEGA_REQUIRE_LEAN_ARTIFACTS", "1")]);
}

#[test]
fn run_ps1_verdicts() {
    let text = neighbour("anomalon/omega_engine/operations/operations/cicd/local_ci/run.ps1");
    for needle in ["\"INCOMPLETE\"", "-not $plan.complete", "\"SKIPPED\"", "missing"] {
        assert!(text.contains(needle), "{needle}");
    }
}

// ---------------------------------------------------------------- isolation

#[cfg(unix)]
#[test]
fn timeout_stops_descendants_holding_stdout() {
    let td = TempDir::new("timeout");
    let started = Instant::now();
    // The shell exits at once; the background sleep keeps the output pipe open.
    let cmd = strs(&["sh", "-c", "sleep 8 & echo child started"]);
    let (rc, output) = entry::run_one(&cmd, td.path(), &[], 1).unwrap();
    assert_eq!(rc, Rc::Timeout);
    assert!(output.contains("child started"));
    assert!(started.elapsed() < Duration::from_secs(6));
}

#[cfg(windows)]
#[test]
fn timeout_stops_the_started_process() {
    let td = TempDir::new("timeout");
    let started = Instant::now();
    let cmd = strs(&["ping", "-n", "9", "127.0.0.1"]);
    let (rc, _output) = entry::run_one(&cmd, td.path(), &[], 1).unwrap();
    assert_eq!(rc, Rc::Timeout);
    assert!(started.elapsed() < Duration::from_secs(6));
}

#[test]
fn run_one_reports_exit_codes_output_and_added_environment() {
    let td = TempDir::new("runone");
    let (rc, output) = entry::run_one(&strs(&["git", "--version"]), td.path(), &[], 60).unwrap();
    assert_eq!(rc, Rc::Code(0));
    assert!(output.starts_with("git version"), "{output}");
    // stderr is merged into the kept output, and a failing command is not a pass
    let (rc, output) = entry::run_one(&strs(&["git", "no-such-subcommand"]), td.path(), &[], 60).unwrap();
    assert!(matches!(rc, Rc::Code(c) if c != 0));
    assert!(output.contains("no-such-subcommand"), "{output}");
    // a missing program is exit code 127, as in the original
    let (rc, _) = entry::run_one(&strs(&["omega-ci-no-such-program"]), td.path(), &[], 60).unwrap();
    assert_eq!(rc, Rc::Code(127));
    // added environment reaches the command
    let env = vec![("GIT_AUTHOR_NAME".to_string(), "Omega Marker".to_string())];
    let (rc, output) = entry::run_one(&strs(&["git", "var", "GIT_AUTHOR_IDENT"]), td.path(), &env, 60).unwrap();
    assert_eq!(rc, Rc::Code(0), "{output}");
    assert!(output.contains("Omega Marker"), "{output}");
    assert!(entry::run_one(&[], td.path(), &[], 60).is_err());
}

#[test]
fn plan_for_another_commit_is_refused() {
    let td = TempDir::new("plan");
    let (a, b) = ("a".repeat(40), "b".repeat(40));
    std::fs::write(td.path().join("plan.json"), format!("{{\"sha\": \"{a}\", \"plan\": []}}")).unwrap();
    match entry::load_plan(td.path(), &b) {
        Err(CiError::Refused(message)) => {
            assert_eq!(message, format!("plan.json is for {a}, not {b}; refusing to run it"))
        }
        other => panic!("expected a refusal, got {other:?}"),
    }
    assert_eq!(entry::load_plan(td.path(), &a).unwrap()["sha"], J::Str(a.clone()));
    // a plan without a commit is refused too; a missing plan is an error, not a refusal
    std::fs::write(td.path().join("plan.json"), "{\"plan\": []}").unwrap();
    assert!(matches!(entry::load_plan(td.path(), &a), Err(CiError::Refused(_))));
    std::fs::remove_file(td.path().join("plan.json")).unwrap();
    assert!(matches!(entry::load_plan(td.path(), &a), Err(CiError::Failed(_))));
}

const HOLD_ENV: &str = "OMEGA_CI_TEST_HOLD_LOCK";
const HELD_MARK: &str = "LOCK-IS-TAKEN";

/// Not a check by itself: when started by `second_concurrent_holder_is_refused`
/// with `OMEGA_CI_TEST_HOLD_LOCK` set, this process takes the lock and keeps it
/// until it is killed. Without the variable it does nothing.
#[test]
fn helper_process_that_holds_the_lock() {
    let Ok(path) = std::env::var(HOLD_ENV) else { return };
    let _held = entry::acquire_lock(Path::new(&path)).unwrap();
    println!("{HELD_MARK}");
    std::thread::sleep(Duration::from_secs(30));
}

#[test]
fn second_concurrent_holder_is_refused() {
    let td = TempDir::new("lock");
    let lock = td.path().join("sub").join("ci.lock");
    let mut holder = Command::new(std::env::current_exe().unwrap())
        .args(["helper_process_that_holds_the_lock", "--exact", "--nocapture"])
        .env(HOLD_ENV, &lock)
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    let mut lines = BufReader::new(holder.stdout.take().unwrap()).lines();
    let held = lines.by_ref().map_while(Result::ok).any(|line| line.contains(HELD_MARK));
    let refused = entry::acquire_lock(&lock);
    holder.kill().unwrap();
    holder.wait().unwrap();
    drop(lines);
    assert!(held, "the helper process never took the lock");
    match refused {
        Err(CiError::Refused(message)) => assert!(message.starts_with("another local CI run holds "), "{message}"),
        other => panic!("expected a refusal, got {other:?}"),
    }
    // released once the holder is gone
    let again = entry::acquire_lock(&lock).unwrap();
    // and a second handle in this process is refused while the first is open
    assert!(matches!(entry::acquire_lock(&lock), Err(CiError::Refused(_))));
    drop(again);
    entry::acquire_lock(&lock).unwrap();
}

#[test]
fn run_ps1_isolates_runs_and_mounts_common_git_dir() {
    let text = neighbour("anomalon/omega_engine/operations/operations/cicd/local_ci/run.ps1");
    assert!(text.contains("--git-common-dir"));
    assert!(text.contains("'None'")); // exclusive host lock
    assert!(text.contains("omega-ci-out/$runId"));
}

#[test]
fn container_layout_matches_run_ps1_and_dockerfile() {
    let ps1 = neighbour("anomalon/omega_engine/operations/operations/cicd/local_ci/run.ps1");
    let p = Paths::default();
    assert_eq!(p.src, Path::new("/src"));
    assert_eq!(p.work, Path::new("/work/repo"));
    assert_eq!(p.out, Path::new("/out"));
    assert_eq!(p.lock, Path::new("/work/.omega-ci.lock"));
    for mount in ["dst=/src,readonly", "dst=/opt/omega-ci,readonly", "dst=/work\"", "dst=/out\""] {
        assert!(ps1.contains(mount), "{mount}");
    }
    assert!(neighbour("anomalon/omega_engine/operations/operations/cicd/local_ci/Dockerfile").contains("safe.directory /work/repo"));
    assert_eq!(entry::DEFAULT_CARGO_TARGET_DIR, "/work/cargo-target");
    // the arguments run.ps1 passes are the ones the entry point reads
    for flag in ["\"plan\", \"--sha\"", "\"--base\"", "\"--all\"", "\"--waive\"", "\"run\", \"--toolchains\"", "\"--timeout\"", "\"--allow-skip\""] {
        assert!(ps1.contains(flag), "{flag}");
    }
}

#[test]
fn the_program_table_is_the_rust_selector_beside_the_entry_point() {
    assert_eq!(entry::PROGRAM_INVOCATIONS.len(), 1);
    let selector = &entry::PROGRAM_INVOCATIONS[0];
    assert_eq!(selector.role, "selector");
    assert_eq!(selector.argv, ["/opt/omega-ci/bin/select_checks"]);
    assert!(neighbour("anomalon/omega_engine/operations/operations/cicd/local_ci/Dockerfile").contains("ENTRYPOINT [\"/opt/omega-ci/bin/ci_entry\"]"));
    let req = entry::SelectorRequest {
        files: strs(&["a.py", ODD_NAME]),
        run_all: false,
        waive: strs(&["research/*"]),
        root: PathBuf::from("/work/repo"),
    };
    assert_eq!(entry::selector_arguments(&req), strs(&["--json", "--waive", "research/*", "--files", "a.py", ODD_NAME]));
    let all = entry::SelectorRequest { files: vec![], run_all: true, waive: vec![], root: PathBuf::from("/work/repo") };
    assert_eq!(entry::selector_arguments(&all), strs(&["--json", "--all", "--files"]));
}

// ---------------------------------------------------------------- checkout, plan, run

#[test]
fn sync_gives_the_exact_tree_and_keeps_only_the_lake_cache() {
    let fx = fixture("sync");
    entry::sync(&fx.paths, &fx.first).unwrap();
    assert_eq!(std::fs::read(fx.paths.work.join("scripts/tool.py")).unwrap(), b"x = 1\n");
    assert!(!fx.paths.work.join(ODD_NAME).exists());
    write(&fx.paths.work, "junk/left.txt", "stale\n");
    write(&fx.paths.work, ".lake/build/kept.olean", "cache\n");
    entry::sync(&fx.paths, &fx.second).unwrap();
    assert_eq!(std::fs::read(fx.paths.work.join("scripts/tool.py")).unwrap(), b"x = 3\n");
    assert_eq!(std::fs::read(fx.paths.work.join(ODD_NAME)).unwrap(), b"y = 2\n");
    assert!(!fx.paths.work.join("junk").exists());
    assert!(fx.paths.work.join(".lake/build/kept.olean").exists());
    assert_eq!(git(&fx.paths.work, &["rev-parse", "HEAD"]), fx.second);
    // the source repository is only read
    assert_eq!(git(&fx.source, &["rev-parse", "HEAD"]), fx.second);
    assert_eq!(git(&fx.source, &["status", "--porcelain"]), "");
    // a name that is not the full commit id is refused even when it resolves
    match entry::sync(&fx.paths, "HEAD") {
        Err(CiError::Refused(message)) => assert!(message.ends_with("expected HEAD"), "{message}"),
        other => panic!("expected a refusal, got {other:?}"),
    }
    // an unknown commit is an error
    assert!(matches!(entry::sync(&fx.paths, &"0".repeat(40)), Err(CiError::Failed(_))));
}

#[test]
fn plan_passes_changed_files_with_spaces_and_unicode_and_records_the_commits() {
    let fx = fixture("plan");
    let mut asked: Vec<entry::SelectorRequest> = Vec::new();
    let reply = "{\"changed\": [\"z\"], \"plan\": [{\"check\": \"c\", \"cmd\": [\"x\"]}], \"complete\": true, \"a\": 1.5}";
    let args = entry::PlanArgs { sha: fx.second.clone(), base: fx.first.clone(), all: false, waive: strs(&["research/*"]) };
    let rc = entry::plan_with(&args, &fx.paths, &mut entry::sync, &mut |req| {
        asked.push(req.clone());
        Ok(reply.to_string())
    })
    .unwrap();
    assert_eq!(rc, 0);
    assert_eq!(
        asked,
        vec![entry::SelectorRequest {
            files: strs(&["scripts/tool.py", ODD_NAME]),
            run_all: false,
            waive: strs(&["research/*"]),
            root: fx.paths.work.clone(),
        }]
    );
    // key order of the selector is kept; sha and base are appended; indent 1, no final newline
    let expected = format!(
        "{{\n \"changed\": [\n  \"z\"\n ],\n \"plan\": [\n  {{\n   \"check\": \"c\",\n   \"cmd\": [\n    \"x\"\n   ]\n  }}\n ],\n \"complete\": true,\n \"a\": 1.5,\n \"sha\": \"{}\",\n \"base\": \"{}\"\n}}",
        fx.second, fx.first
    );
    assert_eq!(std::fs::read_to_string(fx.paths.out.join("plan.json")).unwrap(), expected);
    assert_eq!(entry::load_plan(&fx.paths.out, &fx.second).unwrap()["base"], J::Str(fx.first.clone()));

    // --all asks for no diff
    asked.clear();
    let args = entry::PlanArgs { sha: fx.second.clone(), base: fx.second.clone(), all: true, waive: vec![] };
    entry::plan_with(&args, &fx.paths, &mut entry::sync, &mut |req| {
        asked.push(req.clone());
        Ok("{}".to_string())
    })
    .unwrap();
    assert_eq!((asked[0].files.len(), asked[0].run_all), (0, true));

    // a selector that fails, or prints something that is not an object, writes no new plan
    std::fs::remove_file(fx.paths.out.join("plan.json")).unwrap();
    let failing = entry::plan_with(&args, &fx.paths, &mut entry::sync, &mut |_| Err(CiError::Failed("boom".into())));
    assert_eq!(failing, Err(CiError::Failed("boom".into())));
    assert!(entry::plan_with(&args, &fx.paths, &mut entry::sync, &mut |_| Ok("[1]".into())).is_err());
    assert!(!fx.paths.out.join("plan.json").exists());
}

fn plan_text(sha: &str) -> String {
    let item = |check: &str, kind: &str, toolchain: &str, env: &str| {
        format!(
            "{{\"check\": \"{check}\", \"kind\": \"{kind}\", \"cmd\": [\"run\", \"{check}\"], \"env\": {env}, \"toolchain\": \"{toolchain}\", \"why\": [\"w1\", \"w2\", \"w3\"]}}"
        )
    };
    format!(
        "{{\"plan\": [{}, {}, {}, {}, {}, {}], \"sha\": \"{sha}\"}}",
        item("lake:build", "lake", "lean", "{}"),
        item("tests/lean_a", "unittest", "lean", "{\"OMEGA_TEST_LEAN_MUTATIONS\": \"1\"}"),
        item("tests/py_skip", "unittest", "python", "{}"),
        item("tests/py_allowed", "unittest", "python", "{}"),
        item("tests/py_slow", "pytest", "python", "{}"),
        item("cargo:x", "cargo", "rust", "{}"),
    )
}

type Call = (Vec<String>, Vec<(String, String)>, i64);

fn scripted_run(lake_rc: i32, toolchains: &str) -> (i32, Vec<Call>, serde_json::Value, PathBuf, TempDir) {
    let td = TempDir::new("run");
    let sha = "c".repeat(40);
    std::fs::write(td.path().join("plan.json"), plan_text(&sha)).unwrap();
    let paths = Paths { src: td.path().join("."), work: td.path().join("work"), out: td.path().to_path_buf(), lock: td.path().join("lock") };
    let args = entry::RunArgs { sha: sha.clone(), toolchains: toolchains.to_string(), timeout: 77, allow_skip: strs(&["tests/py_allowed"]) };
    let mut calls: Vec<Call> = Vec::new();
    let mut synced: Vec<String> = Vec::new();
    let rc = entry::run_with(
        &args,
        &paths,
        &mut |_, sha| {
            synced.push(sha.to_string());
            Ok(())
        },
        &mut |cmd, env, timeout| {
            calls.push((cmd.to_vec(), env.to_vec(), timeout));
            Ok(match cmd[1].as_str() {
                "lake:build" => (Rc::Code(lake_rc), String::new()),
                "tests/py_skip" | "tests/py_allowed" => (Rc::Code(0), "OK (skipped=1)\n".to_string()),
                "tests/py_slow" => (Rc::Timeout, String::new()),
                _ => (Rc::Code(0), "OK\n".to_string()),
            })
        },
    )
    .unwrap();
    assert_eq!(synced, vec![sha.clone()]);
    let mut names: Vec<&str> = toolchains.split(',').collect();
    names.sort();
    let file = td.path().join(format!("results-{}.json", names.join("-")));
    let text = std::fs::read_to_string(&file).unwrap();
    assert!(text.starts_with("{\n \"sha\": \"") && !text.ends_with('\n'), "{text}");
    let data: serde_json::Value = serde_json::from_str(&text).unwrap();
    assert_eq!(data["sha"], sha.as_str());
    (rc, calls, data, file, td)
}

fn statuses(data: &serde_json::Value) -> Vec<(String, String, serde_json::Value)> {
    data["results"]
        .as_array()
        .unwrap()
        .iter()
        .map(|r| {
            assert!(r["seconds"].is_number());
            assert_eq!(r.as_object().unwrap().len(), 4);
            (r["check"].as_str().unwrap().to_string(), r["status"].as_str().unwrap().to_string(), r["rc"].clone())
        })
        .collect()
}

#[test]
fn run_filters_by_toolchain_and_reports_skips_and_timeouts() {
    use serde_json::json;
    let (rc, calls, data, file, _td) = scripted_run(0, "python,lean");
    assert_eq!(file.file_name().unwrap(), "results-lean-python.json");
    assert_eq!(rc, 1);
    assert_eq!(
        statuses(&data),
        vec![
            ("lake:build".to_string(), "PASS".to_string(), json!(0)),
            ("tests/lean_a".to_string(), "PASS".to_string(), json!(0)),
            ("tests/py_skip".to_string(), "SKIPPED".to_string(), json!(0)),
            ("tests/py_allowed".to_string(), "PASS".to_string(), json!(0)),
            ("tests/py_slow".to_string(), "TIMEOUT".to_string(), json!("TIMEOUT")),
        ]
    );
    // the rust item was not asked for, so it was not run
    assert_eq!(calls.len(), 5);
    assert!(calls.iter().all(|(cmd, _, timeout)| cmd[0] == "run" && *timeout == 77));
    // Lean items get the item's own environment and the strict artifact setting; others do not
    let has = |call: &Call, key: &str| call.1.iter().any(|(k, v)| k == key && v == "1");
    assert!(has(&calls[0], "OMEGA_REQUIRE_LEAN_ARTIFACTS"));
    assert!(has(&calls[1], "OMEGA_REQUIRE_LEAN_ARTIFACTS") && has(&calls[1], "OMEGA_TEST_LEAN_MUTATIONS"));
    assert!(!has(&calls[2], "OMEGA_REQUIRE_LEAN_ARTIFACTS"));
}

#[test]
fn a_failed_lake_build_marks_later_lean_items_not_run() {
    use serde_json::json;
    let (rc, calls, data, _file, _td) = scripted_run(1, "lean");
    assert_eq!(rc, 1);
    assert_eq!(
        statuses(&data),
        vec![
            ("lake:build".to_string(), "FAIL".to_string(), json!(1)),
            ("tests/lean_a".to_string(), "NOT_RUN".to_string(), json!(null)),
        ]
    );
    assert_eq!(calls.len(), 1);
}

#[test]
fn run_exit_code_is_zero_only_when_every_result_passes() {
    let (rc, calls, data, file, _td) = scripted_run(0, "rust");
    assert_eq!((rc, calls.len()), (0, 1));
    assert_eq!(file.file_name().unwrap(), "results-rust.json");
    assert_eq!(statuses(&data).len(), 1);
    let (rc, _, _, _, _td) = scripted_run(0, "lean");
    assert_eq!(rc, 0);
}

#[test]
fn run_refuses_a_plan_for_another_commit_before_touching_the_checkout() {
    let td = TempDir::new("refuse");
    std::fs::write(td.path().join("plan.json"), plan_text(&"c".repeat(40))).unwrap();
    let paths = Paths { src: td.path().join("."), work: td.path().join("work"), out: td.path().to_path_buf(), lock: td.path().join("lock") };
    let args = entry::RunArgs { sha: "d".repeat(40), toolchains: "python".into(), timeout: 5, allow_skip: vec![] };
    let mut touched = false;
    let got = entry::run_with(
        &args,
        &paths,
        &mut |_, _| {
            touched = true;
            Ok(())
        },
        &mut |_, _, _| panic!("nothing may run"),
    );
    assert!(matches!(got, Err(CiError::Refused(_))));
    assert!(!touched);
    assert!(std::fs::read_dir(td.path()).unwrap().all(|e| !e.unwrap().file_name().to_string_lossy().starts_with("results-")));
}

// ---------------------------------------------------------------- command line

#[test]
fn command_line_matches_the_original_flags() {
    use entry::Mode;
    let parse = |items: &[&str]| entry::parse_args(&strs(items));
    assert_eq!(
        parse(&["plan", "--sha", "S", "--base", "B", "--all", "--waive", "a/*", "b"]),
        Ok(Mode::Plan(entry::PlanArgs { sha: "S".into(), base: "B".into(), all: true, waive: strs(&["a/*", "b"]) }))
    );
    assert_eq!(
        parse(&["plan", "--waive", "--sha=S", "--base", "B"]),
        Ok(Mode::Plan(entry::PlanArgs { sha: "S".into(), base: "B".into(), all: false, waive: vec![] }))
    );
    assert_eq!(
        parse(&["run", "--toolchains", "lean,python", "--sha", "S", "--timeout", "5", "--allow-skip", "c1", "c2"]),
        Ok(Mode::Run(entry::RunArgs { sha: "S".into(), toolchains: "lean,python".into(), timeout: 5, allow_skip: strs(&["c1", "c2"]) }))
    );
    assert_eq!(
        parse(&["run", "--sha", "S", "--toolchains", "rust"]),
        Ok(Mode::Run(entry::RunArgs { sha: "S".into(), toolchains: "rust".into(), timeout: 3600, allow_skip: vec![] }))
    );
    for bad in [
        &[][..],
        &["plan", "--sha", "S"],
        &["run", "--sha", "S"],
        &["run", "--sha", "S", "--toolchains", "rust", "--timeout", "soon"],
        &["plan", "--sha", "S", "--base", "B", "--toolchains", "rust"],
        &["sweep", "--sha", "S"],
        &["plan", "--sha"],
    ] {
        assert!(parse(bad).is_err(), "{bad:?}");
    }
}

#[test]
fn binary_refuses_bad_usage_with_exit_code_2() {
    let out = Command::new(env!("CARGO_BIN_EXE_ci_entry")).arg("plan").output().unwrap();
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&out.stderr).contains("--sha"));
}

#[test]
fn a_held_lock_is_exit_code_3_and_nothing_is_planned() {
    let fx = fixture("held");
    let _held = entry::acquire_lock(&fx.paths.lock).unwrap();
    let args = strs(&["plan", "--sha", &fx.second, "--base", &fx.first]);
    assert_eq!(entry::main_with(&args, &fx.paths), 3);
    assert!(!fx.paths.work.exists());
    assert!(!fx.paths.out.join("plan.json").exists());
}

// ---------------------------------------------------------------- pins (Dockerfile)

#[test]
fn lean_tarball_digest_is_pinned() {
    let text = neighbour("anomalon/omega_engine/operations/operations/cicd/local_ci/Dockerfile");
    let rest = text.split_once("ARG LEAN_SHA256=\"").expect("ARG LEAN_SHA256 present").1;
    let digest = rest.split_once('"').expect("closing quote").0;
    assert_eq!(digest.len(), 64);
    assert!(digest.chars().all(|c| c.is_ascii_digit() || ('a'..='f').contains(&c)), "{digest}");
}

#[test]
fn the_images_install_no_python() {
    let text = neighbour("anomalon/omega_engine/operations/operations/cicd/local_ci/Dockerfile");
    for word in ["pip install", "python3", ".py"] {
        assert!(!text.contains(word), "{word}");
    }
}

#[test]
fn run_ps1_pins_container_to_a_cpu_set() {
    assert!(neighbour("anomalon/omega_engine/operations/operations/cicd/local_ci/run.ps1").contains("--cpuset-cpus"));
}

// ---------------------------------------------------------------- gate catalog (anomalon/omega_engine/operations/operations/cicd/gates.toml)

#[derive(Clone, Debug, PartialEq)]
enum Toml {
    Str(String),
    Int(i64),
    List(Vec<String>),
}

fn toml_string(text: &str) -> String {
    let inner = text.strip_prefix('"').and_then(|t| t.strip_suffix('"')).unwrap_or_else(|| panic!("not a basic string: {text}"));
    assert!(!inner.contains('"') && !inner.contains('\\'), "escapes are not read by this test: {text}");
    inner.to_string()
}

/// Reads the subset of TOML that anomalon/omega_engine/operations/operations/cicd/gates.toml uses: comments, blank lines,
/// `[[gate]]` headers and one-line `key = "string" | integer | ["a", "b"]`.
/// Anything else is a panic, so an unread construct cannot pass silently.
fn load_gates() -> Vec<Vec<(String, Toml)>> {
    let mut gates: Vec<Vec<(String, Toml)>> = Vec::new();
    for raw in neighbour("anomalon/omega_engine/operations/operations/cicd/gates.toml").lines() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if line == "[[gate]]" {
            gates.push(Vec::new());
            continue;
        }
        let (key, value) = line.split_once(" = ").unwrap_or_else(|| panic!("unread line: {line}"));
        assert!(key.chars().all(|c| c.is_ascii_alphanumeric() || c == '_'), "unread key: {line}");
        let value = if let Some(body) = value.strip_prefix('[') {
            let body = body.strip_suffix(']').unwrap_or_else(|| panic!("unread list: {line}"));
            Toml::List(body.split(", ").map(toml_string).collect())
        } else if value.starts_with('"') {
            Toml::Str(toml_string(value))
        } else {
            Toml::Int(value.parse().unwrap_or_else(|_| panic!("unread value: {line}")))
        };
        let gate = gates.last_mut().unwrap_or_else(|| panic!("key before the first [[gate]]: {line}"));
        assert!(gate.iter().all(|(k, _)| k != key), "repeated key: {line}");
        gate.push((key.to_string(), value));
    }
    gates
}

fn get<'a>(gate: &'a [(String, Toml)], key: &str) -> Option<&'a Toml> {
    gate.iter().find(|(k, _)| k == key).map(|(_, v)| v)
}

fn text_of(gate: &[(String, Toml)], key: &str) -> String {
    match get(gate, key) {
        Some(Toml::Str(s)) => s.clone(),
        other => panic!("{key}: expected a string, got {other:?}"),
    }
}

fn list_of(gate: &[(String, Toml)], key: &str) -> Vec<String> {
    match get(gate, key) {
        Some(Toml::List(items)) => items.clone(),
        other => panic!("{key}: expected a list, got {other:?}"),
    }
}

/// Required gates cover workspace builds, Fisher compilation, and S1/S2/S3 execution.
#[test]
fn required_gates_cover_workspace_builds_and_fisher_tests() {
    let gates = load_gates();
    let required: Vec<&Vec<(String, Toml)>> = gates.iter().filter(|g| text_of(g, "disposition") == "REQUIRED").collect();
    let mut ids: Vec<String> = required.iter().map(|g| text_of(g, "id")).collect();
    ids.sort();
    assert_eq!(ids, [
        "atpu_s4", "atpu_s4_firmware", "autop_s1", "autop_s2", "autop_s3",
        "cosmos_lean_build", "cosmos_source_audit", "cw_identity_across_presentations",
        "cw_migration_sources", "cw_witness_independence", "derivation_layout", "lean_build", "lean_licenses",
        "lggr_lean", "lggr_rust", "math_placements", "partner_walk_observation", "rust_build", "rust_fisher_check_tests_build",
        "tfqm_ravera_dfm", "u0_lean_build", "zed_adapter_tests", "zed_witnessed_pairs_replay",
    ]);
    let by_id = |id: &str| *required.iter().find(|g| text_of(g, "id") == id).unwrap();
    assert_eq!(
        list_of(by_id("rust_build"), "run").join(" "),
        "cargo build --offline --manifest-path code/rust/Cargo.toml --workspace"
    );
    let partner_walk = by_id("partner_walk_observation");
    assert_eq!(list_of(partner_walk, "run").join(" "),
        "lake -d fm/lean lean fm/lean/U1/PartnerWalkObservation.lean");
    assert_eq!(list_of(partner_walk, "paths"), ["fm/lean/**"]);
    let layout = by_id("derivation_layout");
    assert_eq!(list_of(layout, "run").join(" "), "python -B -m anomalon.omega_engine.operations.operations.dag.derivation_layout check");
    for path in ["dag/derivations/**", "dag/derivations_layout.json", "anomalon/omega_engine/operations/operations/dag/derivation_layout.py"] {
        assert!(list_of(layout, "paths").contains(&path.to_string()), "unwatched derivation layout input: {path}");
    }
    let adapter = by_id("zed_adapter_tests");
    let replay = by_id("zed_witnessed_pairs_replay");
    assert_eq!(list_of(adapter, "run").join(" "),
        "cargo test --offline --locked --manifest-path code/rust/solvers/zed/Cargo.toml -p omega_zed_solver");
    assert_eq!(list_of(replay, "run").join(" "),
        "cargo run --offline --locked --manifest-path atlas/papers/007_computation_and_information/000_from_u0_to_computation/sat_solver/zed_witnessed_pairs/Cargo.toml");
    for gate in [adapter, replay] {
        let paths = list_of(gate, "paths");
        for input in ["code/rust/solvers/zed/**", "code/rust/solvers/solver_sat_dpll.rs",
                      "code/rust/solvers/lib.rs", "code/rust/solvers/Cargo.toml"] {
            assert!(paths.iter().any(|path| path == input), "unwatched Zed input: {input}");
        }
    }
    assert!(list_of(adapter, "paths").contains(&"atlas/papers/007_computation_and_information/000_from_u0_to_computation/sat_solver/zed_witnessed_pairs/Cargo.toml".to_string()));
    assert!(list_of(replay, "paths").contains(&"atlas/papers/007_computation_and_information/000_from_u0_to_computation/sat_solver/zed_witnessed_pairs/**".to_string()));
    let fisher = by_id("rust_fisher_check_tests_build");
    assert_eq!(
        list_of(fisher, "run").join(" "),
        concat!("cargo test --offline --manifest-path code/rust/Cargo.toml ",
            "-p checks_g07 -p checks_g09 --test test_check_discrete_fisher ",
            "--test test_discrete_fisher_mutations --no-run")
    );
    let fisher_paths = list_of(fisher, "paths");
    for path in [
        "code/rust/checks/checks_g07/**", "code/rust/checks/checks_g09/**", "code/rust/checks/common/**",
        "code/rust/Cargo.toml", "code/rust/Cargo.lock", "anomalon/omega_engine/operations/operations/cicd/gates.toml",
        "fm/lean/Math/WitnessedDifference/DiscreteFisher.lean",
    ] {
        assert!(fisher_paths.iter().any(|watched| watched == path), "unwatched Fisher input: {path}");
    }
    assert_eq!(list_of(by_id("lean_build"), "run").join(" "), "lake build");
    let u0 = by_id("u0_lean_build");
    assert_eq!(list_of(u0, "run").join(" "), "lake build U0Studies");
    let u0_paths = list_of(u0, "paths");
    for path in [
        "fm/lean/U0/**",
        "fm/lean/LGGR/LggrVIII.lean",
        "atlas/papers/004_cognitive_warfare_and_limits_of_knowing/010_relational_reasoning_and_rsi_impossibility/lean4/EmbeddedLimits.lean",
        "atlas/papers/000_anomalon_cosmos/ANA-006-COGOPS/010_relational_reasoning_and_rsi_impossibility/lean4/EmbeddedLimits.lean",
    ] {
        assert!(u0_paths.iter().any(|watched| watched == path), "unwatched U0 dependency: {path}");
    }
    let lean_paths = list_of(by_id("lean_build"), "paths");
    for path in [
        "lean-toolchain", "lean4/**", "fm/lean/Math/DitaTorus.lean",
        "fm/lean/Math/BornObserver/**", "fm/lean/Math/CompositionalAssurance/**",
        "fm/lean/Math/Computation/**",
        "fm/lean/Math/DitaTorus/**", "fm/lean/Math/FiniteToContinuum/**",
        "fm/lean/Math/NumberTheory/**", "fm/lean/Math/PhaseKernels/**",
        "fm/lean/Math/ProjectionObstruction/**", "fm/lean/Math/ProjectionObstruction.lean",
        "fm/lean/Handoffs/**", "fm/lean/LGGR/**", "fm/lean/Compatibility/**",
        "fm/lean/Archive/Reasoning/**", "fm/lean/U1/Archive/N19L57G1/**",
        "fm/lean/Math/MUB/SzollosiLaurentPairing.lean",
    ] {
        assert!(lean_paths.iter().any(|watched| watched == path), "unwatched root Lean input: {path}");
    }
    assert!(list_of(by_id("math_placements"), "paths").iter().any(|path| path == "fm/lean/Math/**"));
    let autop = by_id("autop_s1");
    assert_eq!(
        list_of(autop, "run").join(" "),
        "cargo test --offline --manifest-path code/rust/Cargo.toml -p omega_autop_s1 -- --include-ignored"
    );
    for path in ["code/rust/autop/autop_s1/**", "fm/lean/ProofChecks/AutoP/AutoPHiddenChordCensus.lean", "fm/lean/Math/InformationTheory/PricedObservation.lean", "lean-toolchain", "lakefile.toml", "dag/derivations/integration/omega_products_2026-11-13/atpu_c5_netlist.tsv"] {
        assert!(list_of(autop, "paths").contains(&path.to_string()), "unwatched S1 dependency: {path}");
    }
    let s2 = by_id("autop_s2");
    assert_eq!(list_of(s2, "run").join(" "),
        "cargo test --offline --manifest-path code/rust/Cargo.toml -p omega_autop_s2");
    for path in ["code/rust/autop/autop_s2/**", "code/rust/autop/autop_s1/**", "code/rust/Cargo.toml", "code/rust/Cargo.lock", "anomalon/omega_engine/operations/operations/cicd/gates.toml"] {
        assert!(list_of(s2, "paths").contains(&path.to_string()), "unwatched S2 dependency: {path}");
    }
    let s3 = by_id("autop_s3");
    assert_eq!(list_of(s3, "run").join(" "),
        "cargo test --offline --manifest-path code/rust/Cargo.toml -p omega_autop_s2 --test s3_conformance -- --include-ignored --test-threads=1");
    for path in ["code/rust/autop/autop_s2/**", "code/rust/autop/autop_s1/**", "anomalon/omega_engine/operations/operations/cicd/gates.toml", "lakefile.toml", "lean-toolchain", "lean4/WitnessedDifference/**", "dag/derivations/integration/omega_products_2026-11-13/s3/**", "anomalon/omega_engine/operations/operations/cicd/receipts/u0_decision_memory/s3_lean_receipt.json"] {
        assert!(list_of(s3, "paths").contains(&path.to_string()), "unwatched S3 dependency: {path}");
    }
    let s4 = by_id("atpu_s4");
    let firmware = by_id("atpu_s4_firmware");
    assert_eq!(list_of(s4, "run").join(" "), "cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_atpu_c5 -- --include-ignored --test-threads=1");
    assert_eq!(list_of(firmware, "run").join(" "), "cargo build --offline --locked --manifest-path code/rust/Cargo.toml -p omega_atpu_c5_firmware --features device --target thumbv8m.main-none-eabihf --release");
    for gate in [s4, firmware] {
        let paths = list_of(gate, "paths");
        for path in ["code/rust/atpu/atpu_c5_protocol/**", "code/rust/atpu/atpu_c5_firmware/**",
                     "code/rust/Cargo.toml", "code/rust/Cargo.lock", "anomalon/omega_engine/operations/operations/cicd/gates.toml"] {
            assert!(paths.iter().any(|watched| watched == path), "unwatched S4 build input: {path}");
        }
    }
    let s4_paths = list_of(s4, "paths");
    for path in ["code/rust/atpu/atpu_c5/**", "code/rust/autop/autop_s1/**", "code/rust/autop/autop_s2/**",
                 "anomalon/omega_engine/operations/operations/cicd/receipts/u0_decision_memory/s4_circuit_lean_receipt.json",
                 "anomalon/omega_engine/operations/operations/cicd/receipts/u0_decision_memory/firmware/**"] {
        assert!(s4_paths.iter().any(|watched| watched == path), "unwatched S4 input: {path}");
    }
}

#[test]
fn every_gate_is_well_formed() {
    let allowed = ["id", "disposition", "run", "paths", "timeout", "cwd", "why"];
    let gates = load_gates();
    assert!(!gates.is_empty());
    let mut ids: Vec<String> = gates.iter().map(|g| text_of(g, "id")).collect();
    let count = ids.len();
    ids.sort();
    ids.dedup();
    assert_eq!(ids.len(), count);
    for g in &gates {
        let id = text_of(g, "id");
        assert!(g.iter().all(|(k, _)| allowed.contains(&k.as_str())), "{id}");
        assert!(["REQUIRED", "ADVISORY", "QUARANTINED"].contains(&text_of(g, "disposition").as_str()), "{id}");
        let run = list_of(g, "run");
        assert!(!run.is_empty() && run.iter().all(|a| !a.is_empty()), "{id}");
        match get(g, "timeout") {
            None => {}
            Some(Toml::Int(t)) => assert!(*t > 0, "{id}"),
            other => panic!("{id}: timeout {other:?}"),
        }
    }
}
