//! Phase 05 (TARGET 005): `aleph-ir export-pool`, parallel native-exporter
//! workers with per-module SQLite job state. Hermetic: a stand-in exporter
//! script speaks the `aleph-export-ir --pairs` transport (records on
//! stdout, one receipt line on stderr). A live run with the real exporter
//! is recorded in ALEPHIR_REFACTOR_005_RECEIPT.md. Before Phase 05 every
//! test fails: `export-pool` was an unknown subcommand.
//!
//! AuthorityEffect: None.
#![cfg(unix)]

use serde_json::Value;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, SystemTime};

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "aleph_r10_{}_{}_{name}",
        std::process::id(),
        SystemTime::now()
            .duration_since(SystemTime::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn write_old(path: &Path, text: &str) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
    fs::OpenOptions::new()
        .write(true)
        .open(path)
        .unwrap()
        .set_modified(SystemTime::now() - Duration::from_secs(3600))
        .unwrap();
}

const FAKE: &str = r#"#!/bin/sh
# Stand-in for aleph-export-ir --pairs [--include-proofs] [--max N] MODULE FILE
[ "$1" = "--pairs" ] || { echo "expected --pairs" >&2; exit 2; }
shift
while [ $# -gt 2 ]; do shift; done
MOD="$1"; FILE="$2"
[ -n "$FAKE_LOG" ] && echo "$MOD" >> "$FAKE_LOG"
[ -n "$FAKE_SLEEP" ] && sleep "$FAKE_SLEEP"
case "$MOD" in
  *Bad*) echo "boom" >&2; exit 1 ;;
  *Junk*) echo "not json"; echo '{"schema":"aleph_ir.export_receipt/v2"}' >&2; exit 0 ;;
esac
echo "{\"module\":\"$MOD\",\"name\":\"$MOD.a\",\"source_file\":\"$FILE\"}"
echo "{\"module\":\"$MOD\",\"name\":\"$MOD.b\",\"source_file\":\"$FILE\"}"
echo "{\"schema\":\"aleph_ir.export_receipt/v2\",\"module\":\"$MOD\"}" >&2
exit 0
"#;

struct Fixture {
    root: PathBuf,
    src: PathBuf,
    oleans: PathBuf,
    out: PathBuf,
    db: PathBuf,
    exe: PathBuf,
    log: PathBuf,
}

fn module_text(i: usize, salt: &str) -> String {
    let mut s = String::new();
    if i > 0 {
        s.push_str(&format!("import Forest.M{}\n", (i - 1) / 2));
    }
    s.push_str(&format!("theorem t{i} : True := trivial -- {salt}\n"));
    s
}

fn fixture(names: &[&str]) -> Fixture {
    let root = scratch("pool");
    let src = root.join("src");
    let oleans = root.join("lib");
    for (i, name) in names.iter().enumerate() {
        let text = if name.starts_with('M') {
            module_text(i, "v0")
        } else {
            "theorem z : True := trivial\n".into()
        };
        write_old(&src.join(format!("Forest/{name}.lean")), &text);
        if !name.contains("NoOlean") {
            write_old(
                &oleans.join(format!("Forest/{name}.olean")),
                &format!("olean {name}"),
            );
        }
    }
    let exe = root.join("fake-export-ir");
    fs::write(&exe, FAKE).unwrap();
    fs::set_permissions(&exe, fs::Permissions::from_mode(0o755)).unwrap();
    Fixture {
        out: root.join("out"),
        db: root.join("sync.db"),
        log: root.join("calls.log"),
        root,
        src,
        oleans,
        exe,
    }
}

fn run(args: &[&str], fx: &Fixture, sleep: &str) -> (i32, Value) {
    let out = Command::new(env!("CARGO_BIN_EXE_aleph-ir"))
        .args(args)
        .env("FAKE_LOG", &fx.log)
        .env("FAKE_SLEEP", sleep)
        .output()
        .unwrap();
    let v: Value = serde_json::from_slice(&out.stdout)
        .unwrap_or_else(|e| panic!("{e}: {}", String::from_utf8_lossy(&out.stdout)));
    (out.status.code().unwrap_or(-1), v)
}

fn sync(fx: &Fixture) -> Value {
    let (code, v) = run(
        &[
            "sync",
            "--root",
            fx.src.to_str().unwrap(),
            "--db",
            fx.db.to_str().unwrap(),
        ],
        fx,
        "",
    );
    assert_eq!(code, 0, "{v}");
    v
}

fn pool(fx: &Fixture, extra: &[&str], sleep: &str) -> (i32, Value) {
    let mut args = vec![
        "export-pool",
        "--sync-db",
        fx.db.to_str().unwrap(),
        "--olean-root",
        fx.oleans.to_str().unwrap(),
        "--out",
        fx.out.to_str().unwrap(),
        "--exporter",
        fx.exe.to_str().unwrap(),
    ];
    args.extend_from_slice(extra);
    run(&args, fx, sleep)
}

fn calls(fx: &Fixture) -> usize {
    fs::read_to_string(&fx.log)
        .map(|s| s.lines().count())
        .unwrap_or(0)
}

fn p(v: &Value) -> &Value {
    &v["payload"]
}

fn tmp_files(dir: &Path) -> usize {
    let Ok(rd) = fs::read_dir(dir) else { return 0 };
    rd.flatten()
        .map(|e| {
            let path = e.path();
            if path.is_dir() {
                tmp_files(&path)
            } else {
                usize::from(path.extension().is_some_and(|x| x == "tmp"))
            }
        })
        .sum()
}

const EIGHT: [&str; 8] = ["M0", "M1", "M2", "M3", "M4", "M5", "M6", "M7"];

#[test]
fn pool_refuses_without_a_complete_sync() {
    let fx = fixture(&["M0"]);
    let (code, v) = pool(&fx, &[], "");
    assert_eq!(code, 11, "{v}");
    assert_eq!(p(&v)["code"], "sync-required");
}

#[test]
fn parallel_export_records_one_row_per_module_and_reruns_nothing() {
    let fx = fixture(&EIGHT);
    sync(&fx);
    let (code, v) = pool(&fx, &["--jobs", "4"], "0.4");
    assert_eq!(code, 0, "{v}");
    assert_eq!(v["schema"], "aleph_ir.engine_result/v1");
    assert_eq!(p(&v)["exported"], 8);
    assert_eq!(p(&v)["records_total"], 16);
    assert_eq!(p(&v)["job_rows_written"], 8);
    // Parallel: wall time well under the summed job time.
    let elapsed = p(&v)["elapsed_ms"].as_u64().unwrap();
    let sum = p(&v)["sum_job_ms"].as_u64().unwrap();
    assert!(sum >= 8 * 400, "{v}");
    assert!(elapsed * 2 < sum, "elapsed {elapsed} vs sum {sum}");
    assert_eq!(calls(&fx), 8);
    assert_eq!(tmp_files(&fx.out), 0);

    // (Recorded shard digests are recomputed independently in
    // omega_engine/alephir/tests/test_phase05_rust_corpus.py.)
    let shards: usize = fs::read_dir(fx.out.join("shards"))
        .unwrap()
        .flatten()
        .map(|d| fs::read_dir(d.path()).unwrap().count())
        .sum();
    assert_eq!(shards, 8);

    let (code, again) = pool(&fx, &["--jobs", "4"], "0.4");
    assert_eq!(code, 0);
    assert_eq!(p(&again)["current_skipped"], 8);
    assert_eq!(p(&again)["exported"], 0);
    assert_eq!(p(&again)["job_rows_written"], 0);
    assert_eq!(calls(&fx), 8, "no exporter run for current jobs");
}

#[test]
fn failures_are_recorded_by_reason_and_leave_no_temp_files() {
    let fx = fixture(&["M0", "Bad", "Junk", "NoOlean"]);
    sync(&fx);
    let (code, v) = pool(&fx, &["--jobs", "2"], "");
    assert_eq!(code, 0, "{v}");
    assert_eq!(p(&v)["exported"], 1);
    assert_eq!(p(&v)["failed"]["exporter-nonzero-exit"], 1);
    assert_eq!(p(&v)["failed"]["exporter-malformed-output"], 1);
    assert_eq!(p(&v)["artifact_missing"], 1);
    assert_eq!(tmp_files(&fx.out), 0);
    let before = calls(&fx);
    let (_, again) = pool(&fx, &[], "");
    assert_eq!(p(&again)["failed_current_skipped"], 2);
    assert_eq!(calls(&fx), before, "failed jobs are not retried by default");
    let (_, retried) = pool(&fx, &["--retry-failed"], "");
    assert_eq!(calls(&fx), before + 2);
    assert_eq!(p(&retried)["failed"]["exporter-nonzero-exit"], 1);
}

#[test]
fn source_change_reexports_only_the_changed_closure() {
    let fx = fixture(&EIGHT);
    sync(&fx);
    assert_eq!(pool(&fx, &[], "").0, 0);
    let base = calls(&fx);
    // M1's importers: M3, M4 (and M7 via M3).
    write_old(&fx.src.join("Forest/M1.lean"), &module_text(1, "edited"));
    let s = sync(&fx);
    assert_eq!(p(&s)["closure_rows_written"], 4);
    let (_, v) = pool(&fx, &[], "");
    assert_eq!(p(&v)["exported"], 4);
    assert_eq!(p(&v)["current_skipped"], 4);
    assert_eq!(calls(&fx), base + 4);
}

#[test]
fn rebuilt_olean_with_same_bytes_is_rehashed_not_reexported() {
    let fx = fixture(&["M0", "M1"]);
    sync(&fx);
    assert_eq!(pool(&fx, &[], "").0, 0);
    let base = calls(&fx);
    // Same bytes, new mtime.
    let olean = fx.oleans.join("Forest/M0.olean");
    let bytes = fs::read(&olean).unwrap();
    fs::write(&olean, &bytes).unwrap();
    let (_, v) = pool(&fx, &[], "");
    assert_eq!(p(&v)["rehashed_current"], 1);
    assert_eq!(calls(&fx), base);
    // Different bytes: re-exported.
    fs::write(&olean, b"olean M0 rebuilt").unwrap();
    let (_, v) = pool(&fx, &[], "");
    assert_eq!(p(&v)["exported"], 1);
    assert_eq!(calls(&fx), base + 1);
}

#[test]
fn killed_pool_resumes_and_cleans_stale_temp_files() {
    let fx = fixture(&EIGHT);
    sync(&fx);
    let mut child = Command::new(env!("CARGO_BIN_EXE_aleph-ir"))
        .args([
            "export-pool",
            "--sync-db",
            fx.db.to_str().unwrap(),
            "--olean-root",
            fx.oleans.to_str().unwrap(),
            "--out",
            fx.out.to_str().unwrap(),
            "--exporter",
            fx.exe.to_str().unwrap(),
            "--jobs",
            "2",
        ])
        .env("FAKE_SLEEP", "0.5")
        .stdout(Stdio::null())
        .spawn()
        .unwrap();
    std::thread::sleep(Duration::from_millis(800));
    let _ = child.kill();
    let _ = child.wait();
    // Plant a stale temp file as a killed worker would leave it.
    let stale = fx.out.join("shards/zz/stale.jsonl.tmp");
    fs::create_dir_all(stale.parent().unwrap()).unwrap();
    fs::write(&stale, b"partial").unwrap();
    let (code, v) = pool(&fx, &["--jobs", "4"], "");
    assert_eq!(code, 0, "{v}");
    assert!(p(&v)["stale_tmp_removed"].as_u64().unwrap() >= 1);
    let done = p(&v)["exported"].as_u64().unwrap() + p(&v)["current_skipped"].as_u64().unwrap();
    assert_eq!(done, 8, "{v}");
    assert_eq!(tmp_files(&fx.out), 0);
    let (_, again) = pool(&fx, &[], "");
    assert_eq!(p(&again)["current_skipped"], 8);
    let _ = &fx.root;
}

#[test]
fn limit_is_a_budget_stop_with_pending_work_reported() {
    let fx = fixture(&EIGHT);
    sync(&fx);
    let (code, v) = pool(&fx, &["--limit", "3"], "");
    assert_eq!(code, 13, "{v}");
    assert_eq!(v["outcome"], "budget_exhausted");
    let (_, rest) = pool(&fx, &[], "");
    assert_eq!(p(&rest)["exported"], 5);
    assert_eq!(p(&rest)["current_skipped"], 3);
}
