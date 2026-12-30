//! Phase 05 (TARGET 005): `aleph-ir export-pool`, parallel native-exporter
//! workers with per-module SQLite job state. Hermetic: a stand-in exporter
//! script speaks the `aleph-export-ir --pairs` transport (records on
//! stdout, one receipt line on stderr, receipt fields as in
//! docs/EXPORT_IR_V2.md that the pool reads), and a stand-in `lean` on
//! PATH answers `--print-libdir` with a fixture toolchain directory. A
//! live run with the real exporter is recorded in
//! ALEPHIR_REFACTOR_005_RECEIPT.md.
//!
//! The `f0N_*` tests are the negative controls of the Phase 05 corrective
//! pass (review of ecba7fe0, F01-F08). They use only the CLI, so the same
//! file runs against the reviewed binary, where each control fails.
//!
//! AuthorityEffect: None.
#![cfg(unix)]

use serde_json::Value;
use sha2::{Digest, Sha256};
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant, SystemTime};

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

fn set_old(path: &Path) {
    fs::OpenOptions::new()
        .write(true)
        .open(path)
        .unwrap()
        .set_modified(SystemTime::now() - Duration::from_secs(3600))
        .unwrap();
}

fn write_old(path: &Path, text: &str) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
    set_old(path);
}

/// Overwrite with `bytes` and give the file back its old mtime: a change
/// the size+mtime fast path cannot see when the length is unchanged.
fn replace_keep_stat(path: &Path, bytes: &[u8]) {
    let mtime = fs::metadata(path).unwrap().modified().unwrap();
    fs::write(path, bytes).unwrap();
    fs::OpenOptions::new()
        .write(true)
        .open(path)
        .unwrap()
        .set_modified(mtime)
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
# Review P1: rebuild a dependency after the exporter has read it.
[ -n "$FAKE_MUTATE" ] && [ "$MOD" = "$FAKE_MUTATE_MOD" ] && echo "rebuilt during export" > "$FAKE_MUTATE"
[ -n "$FAKE_FAIL_ALL" ] && { echo "forced failure" >&2; exit 1; }
case "$MOD" in
  *Bad*) echo "boom" >&2; exit 1 ;;
  *Hang*) sleep 30 & sleep 30; exit 0 ;;
  *Junk*) echo "not json"; echo '{"schema":"aleph_ir.export_receipt/v2"}' >&2; exit 0 ;;
esac
SHA=$(sha256sum "$FILE" | cut -d' ' -f1)
[ -n "$FAKE_ARTIFACT_DIGEST" ] && SHA="$FAKE_ARTIFACT_DIGEST"
RMOD="$MOD"
[ -n "$FAKE_RECEIPT_MODULE" ] && RMOD="$FAKE_RECEIPT_MODULE"
LOADED="\"Init\""
if [ -f "$FILE.deps" ]; then
  while read -r d; do LOADED="$LOADED,\"$d\""; done < "$FILE.deps"
fi
LOADED="$LOADED,\"$MOD\""
echo "{\"module\":\"$MOD\",\"name\":\"$MOD.a\",\"source_file\":\"$FILE\"}"
echo "{\"module\":\"$MOD\",\"name\":\"$MOD.b\",\"source_file\":\"$FILE\"}"
echo "{\"schema\":\"aleph_ir.export_receipt/v2\",\"kind\":\"export_receipt\",\"record_schema\":\"export-ir-v2\",\"module_identity\":\"$RMOD\",\"module_identity_complete\":true,\"requested_artifact\":\"$FILE\",\"artifact_digest\":\"$SHA\",\"artifact_digest_alg\":\"sha256\",\"process_outcome\":\"emitted\",\"provenance\":{\"hash_alg\":\"sha256\",\"loaded_modules\":[$LOADED]}}" >&2
exit 0
"#;

struct Fixture {
    root: PathBuf,
    src: PathBuf,
    oleans: PathBuf,
    toolchain: PathBuf,
    out: PathBuf,
    db: PathBuf,
    exe: PathBuf,
    bin: PathBuf,
    log: PathBuf,
}

fn parent_of(i: usize) -> Option<usize> {
    (i > 0).then(|| (i - 1) / 2)
}

fn module_text(i: usize, salt: &str) -> String {
    let mut s = String::new();
    if let Some(p) = parent_of(i) {
        s.push_str(&format!("import Forest.M{p}\n"));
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
            let olean = oleans.join(format!("Forest/{name}.olean"));
            write_old(&olean, &format!("olean {name}"));
            if let (true, Some(p)) = (name.starts_with('M'), parent_of(i)) {
                fs::write(olean.with_extension("olean.deps"), format!("Forest.M{p}\n")).unwrap();
            }
        }
    }
    let toolchain = root.join("toolchain");
    write_old(&toolchain.join("Init.olean"), "core Init");
    let bin = root.join("bin");
    fs::create_dir_all(&bin).unwrap();
    let lean = bin.join("lean");
    fs::write(
        &lean,
        format!("#!/bin/sh\necho \"{}\"\n", toolchain.display()),
    )
    .unwrap();
    fs::set_permissions(&lean, fs::Permissions::from_mode(0o755)).unwrap();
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
        toolchain,
        exe,
        bin,
    }
}

fn command(fx: &Fixture, args: &[&str], envs: &[(&str, &str)]) -> Command {
    let mut c = Command::new(env!("CARGO_BIN_EXE_aleph-ir"));
    c.args(args).env("FAKE_LOG", &fx.log).env(
        "PATH",
        format!(
            "{}:{}",
            fx.bin.display(),
            std::env::var("PATH").unwrap_or_default()
        ),
    );
    for (k, v) in envs {
        c.env(k, v);
    }
    c
}

fn run_env(args: &[&str], fx: &Fixture, envs: &[(&str, &str)]) -> (i32, Value) {
    let out = command(fx, args, envs).output().unwrap();
    let v: Value = serde_json::from_slice(&out.stdout)
        .unwrap_or_else(|e| panic!("{e}: {}", String::from_utf8_lossy(&out.stdout)));
    (out.status.code().unwrap_or(-1), v)
}

fn sync_args(fx: &Fixture) -> Vec<String> {
    vec![
        "sync".into(),
        "--root".into(),
        fx.src.to_str().unwrap().into(),
        "--db".into(),
        fx.db.to_str().unwrap().into(),
    ]
}

fn sync_with(fx: &Fixture, extra: &[&str]) -> (i32, Value) {
    let mut args = sync_args(fx);
    args.extend(extra.iter().map(|s| s.to_string()));
    let refs: Vec<&str> = args.iter().map(String::as_str).collect();
    run_env(&refs, fx, &[])
}

fn sync(fx: &Fixture) -> Value {
    let (code, v) = sync_with(fx, &[]);
    assert_eq!(code, 0, "{v}");
    v
}

fn pool_args(fx: &Fixture, out: &Path, extra: &[&str]) -> Vec<String> {
    let mut args: Vec<String> = [
        "export-pool",
        "--sync-db",
        fx.db.to_str().unwrap(),
        "--olean-root",
        fx.oleans.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
        "--exporter",
        fx.exe.to_str().unwrap(),
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    args.extend(extra.iter().map(|s| s.to_string()));
    args
}

fn pool_env(fx: &Fixture, extra: &[&str], envs: &[(&str, &str)]) -> (i32, Value) {
    let args = pool_args(fx, &fx.out, extra);
    let refs: Vec<&str> = args.iter().map(String::as_str).collect();
    run_env(&refs, fx, envs)
}

fn pool(fx: &Fixture, extra: &[&str], sleep: &str) -> (i32, Value) {
    pool_env(fx, extra, &[("FAKE_SLEEP", sleep)])
}

fn calls(fx: &Fixture) -> usize {
    fs::read_to_string(&fx.log)
        .map(|s| s.lines().count())
        .unwrap_or(0)
}

fn p(v: &Value) -> &Value {
    &v["payload"]
}

fn num(v: &Value, key: &str) -> u64 {
    p(v)[key].as_u64().unwrap_or(0)
}

fn files_with(dir: &Path, pred: &dyn Fn(&Path) -> bool) -> usize {
    let Ok(rd) = fs::read_dir(dir) else { return 0 };
    rd.flatten()
        .map(|e| {
            let path = e.path();
            if path.is_dir() {
                files_with(&path, pred)
            } else {
                usize::from(pred(&path))
            }
        })
        .sum()
}

fn tmp_files(dir: &Path) -> usize {
    files_with(dir, &|p| p.extension().is_some_and(|x| x == "tmp"))
}

fn shard_files(dir: &Path) -> usize {
    files_with(dir, &|p| p.extension().is_some_and(|x| x == "jsonl"))
}

/// Same naming as `export_pool_op::shard_rel`.
fn shard_of(fx: &Fixture, rel: &str) -> PathBuf {
    let h = format!("{:x}", Sha256::digest(rel.as_bytes()));
    fx.out.join(format!("shards/{}/{h}.jsonl", &h[..2]))
}

fn receipt_of(fx: &Fixture, rel: &str) -> PathBuf {
    shard_of(fx, rel).with_extension("receipt.json")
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
    assert_eq!(num(&v, "exported"), 8);
    assert_eq!(num(&v, "records_total"), 16);
    assert_eq!(num(&v, "job_rows_written"), 8);
    // Parallel: wall time well under the summed job time.
    let elapsed = num(&v, "elapsed_ms");
    let sum = num(&v, "sum_job_ms");
    assert!(sum >= 8 * 400, "{v}");
    assert!(elapsed * 2 < sum, "elapsed {elapsed} vs sum {sum}");
    assert_eq!(calls(&fx), 8);
    assert_eq!(tmp_files(&fx.out), 0);
    assert_eq!(shard_files(&fx.out), 8);

    let (code, again) = pool(&fx, &["--jobs", "4"], "0.4");
    assert_eq!(code, 0);
    assert_eq!(num(&again, "current_skipped"), 8);
    assert_eq!(num(&again, "exported"), 0);
    assert_eq!(num(&again, "job_rows_written"), 0);
    assert_eq!(calls(&fx), 8, "no exporter run for current jobs");
}

#[test]
fn failures_are_recorded_by_reason_and_leave_no_temp_files() {
    let fx = fixture(&["M0", "Bad", "Junk", "NoOlean"]);
    sync(&fx);
    let (code, v) = pool(&fx, &["--jobs", "2"], "");
    assert_eq!(code, 0, "{v}");
    assert_eq!(num(&v, "exported"), 1);
    assert_eq!(p(&v)["failed"]["exporter-nonzero-exit"], 1);
    assert_eq!(p(&v)["failed"]["exporter-malformed-output"], 1);
    assert_eq!(num(&v, "artifact_missing"), 1);
    assert_eq!(tmp_files(&fx.out), 0);
    let before = calls(&fx);
    let (_, again) = pool(&fx, &[], "");
    assert_eq!(num(&again, "failed_current_skipped"), 2);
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
    assert_eq!(num(&s, "closure_rows_written"), 4);
    let (_, v) = pool(&fx, &[], "");
    assert_eq!(num(&v, "exported"), 4);
    assert_eq!(num(&v, "current_skipped"), 4);
    assert_eq!(calls(&fx), base + 4);
}

#[test]
fn rebuilt_olean_with_same_bytes_is_rehashed_not_reexported() {
    let fx = fixture(&["M0", "M1"]);
    sync(&fx);
    assert_eq!(pool(&fx, &[], "").0, 0);
    let base = calls(&fx);
    // Same bytes, new mtime: rehashed, still current.
    let olean = fx.oleans.join("Forest/M0.olean");
    let bytes = fs::read(&olean).unwrap();
    fs::write(&olean, &bytes).unwrap();
    let (_, v) = pool(&fx, &[], "");
    assert!(num(&v, "artifacts_hashed") >= 1, "{v}");
    assert_eq!(num(&v, "current_skipped"), 2, "{v}");
    assert_eq!(calls(&fx), base);
    // Different bytes: M0 and its loader M1 re-exported.
    write_old(&olean, "olean M0 rebuilt");
    let (_, v) = pool(&fx, &[], "");
    assert_eq!(num(&v, "exported"), 2, "{v}");
    assert_eq!(calls(&fx), base + 2);
}

#[test]
fn killed_pool_resumes_and_cleans_stale_temp_files() {
    let fx = fixture(&EIGHT);
    sync(&fx);
    let args = pool_args(&fx, &fx.out, &["--jobs", "2"]);
    let refs: Vec<&str> = args.iter().map(String::as_str).collect();
    let mut child = command(&fx, &refs, &[("FAKE_SLEEP", "0.5")])
        .stdout(Stdio::null())
        .spawn()
        .unwrap();
    std::thread::sleep(Duration::from_millis(800));
    let _ = child.kill();
    let _ = child.wait();
    // Plant a stale temp file as a killed worker would leave it.
    let stale = fx.out.join("shards/zz/stale.jsonl.99999.tmp");
    fs::create_dir_all(stale.parent().unwrap()).unwrap();
    fs::write(&stale, b"partial").unwrap();
    // F05 recovery: the killed owner's lock is gone with its process.
    let (code, v) = pool(&fx, &["--jobs", "4"], "");
    assert_eq!(code, 0, "{v}");
    assert!(num(&v, "stale_tmp_removed") >= 1);
    let done = num(&v, "exported") + num(&v, "current_skipped");
    assert_eq!(done, 8, "{v}");
    assert_eq!(tmp_files(&fx.out), 0);
    let (_, again) = pool(&fx, &[], "");
    assert_eq!(num(&again, "current_skipped"), 8);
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
    assert_eq!(num(&rest, "exported"), 5);
    assert_eq!(num(&rest, "current_skipped"), 3);
}

// ---- negative controls of the corrective pass ------------------------

/// F01: facts committed by a newer, unfinished sync must not be consumed
/// with older closures. Budget stop.
#[test]
fn f01_budget_stopped_sync_is_unpublished_until_resumed() {
    let fx = fixture(&EIGHT);
    sync(&fx);
    assert_eq!(pool(&fx, &[], "").0, 0);
    // Modify an existing source and add another.
    write_old(&fx.src.join("Forest/M1.lean"), &module_text(1, "edited"));
    write_old(&fx.src.join("Forest/M8.lean"), &module_text(8, "new"));
    let (code, v) = sync_with(&fx, &["--max-reads", "1", "--batch", "1"]);
    assert_eq!(code, 13, "{v}");
    let before = calls(&fx);
    let (code, v) = pool(&fx, &[], "");
    assert_eq!(code, 11, "{v}");
    assert_eq!(p(&v)["code"], "sync-unpublished", "{v}");
    assert_eq!(
        calls(&fx),
        before,
        "nothing exported from unpublished state"
    );
    // Resume, then compare with a clean uninterrupted run.
    let resumed = sync(&fx);
    let clean_db = fx.root.join("clean.db");
    let (code, clean) = run_env(
        &[
            "sync",
            "--root",
            fx.src.to_str().unwrap(),
            "--db",
            clean_db.to_str().unwrap(),
        ],
        &fx,
        &[],
    );
    assert_eq!(code, 0, "{clean}");
    assert_eq!(p(&resumed)["state_digest"], p(&clean)["state_digest"]);
    let (code, v) = pool(&fx, &[], "");
    assert_eq!(code, 0, "{v}");
    assert_eq!(num(&v, "exported"), 4, "M1, its importers M3 M4 M7: {v}");
}

/// F01: the same under SIGKILL at several points. Wherever the kill
/// lands, the pool either refuses `sync-unpublished` or the killed run
/// had already published (the next sync then reads nothing).
#[test]
fn f01_killed_sync_is_unpublished_until_resumed() {
    let names: Vec<String> = (0..1500).map(|i| format!("M{i}")).collect();
    let refs: Vec<&str> = names.iter().map(String::as_str).collect();
    let fx = fixture(&refs);
    sync(&fx);
    assert_eq!(pool(&fx, &["--jobs", "8"], "").0, 0);
    let mut refused = 0;
    for (k, delay_ms) in [2u64, 10, 30, 80, 200].into_iter().enumerate() {
        for i in 0..1500 {
            write_old(
                &fx.src.join(format!("Forest/M{i}.lean")),
                &module_text(i, &format!("kill{k}")),
            );
        }
        let args = sync_args(&fx);
        let a: Vec<&str> = args.iter().map(String::as_str).collect();
        let mut child = command(&fx, &a, &[])
            .args(["--batch", "64", "--jobs", "1"])
            .stdout(Stdio::null())
            .spawn()
            .unwrap();
        std::thread::sleep(Duration::from_millis(delay_ms));
        let _ = child.kill();
        let _ = child.wait();
        let before = calls(&fx);
        let (code, v) = pool(&fx, &["--jobs", "8"], "");
        let next = sync(&fx);
        if code == 11 {
            assert_eq!(p(&v)["code"], "sync-unpublished", "{v}");
            assert_eq!(calls(&fx), before);
            refused += 1;
        } else {
            // Accepted only if the killed run published (nothing left to
            // read) or committed nothing (killed before its first batch).
            assert_eq!(code, 0, "{v}");
            let read = num(&next, "files_read");
            assert!(
                read == 0 || read == 1500,
                "pool accepted a partly committed run ({read} reads left)"
            );
        }
        assert_eq!(pool(&fx, &["--jobs", "8"], "").0, 0);
    }
    assert!(refused >= 1, "no kill landed inside a run");
}

/// F02: the cache must identify the complete compiled artifact.
#[test]
fn f02_private_shard_change_invalidates_module_and_loaders() {
    let fx = fixture(&EIGHT);
    sync(&fx);
    assert_eq!(pool(&fx, &[], "").0, 0);
    let base = calls(&fx);
    // Only M0.olean.private changes (M0.olean untouched).
    write_old(&fx.oleans.join("Forest/M0.olean.private"), "private M0");
    let (_, v) = pool(&fx, &[], "");
    // M0 and the modules that load it (M1, M2).
    assert_eq!(num(&v, "exported"), 3, "{v}");
    assert_eq!(p(&v)["reexport_reasons"]["artifact-environment-changed"], 3);
    assert_eq!(calls(&fx), base + 3);
}

#[test]
fn f02_loaded_dependency_change_invalidates_unchanged_source() {
    let fx = fixture(&EIGHT);
    sync(&fx);
    assert_eq!(pool(&fx, &[], "").0, 0);
    // M3's compiled dependency M1 changes; no source changes.
    write_old(&fx.oleans.join("Forest/M1.olean"), "olean M1 rebuilt");
    let (_, v) = pool(&fx, &[], "");
    // M1 itself and its loaders M3, M4.
    assert_eq!(num(&v, "exported"), 3, "{v}");
    assert_eq!(num(&v, "current_skipped"), 5, "{v}");
    // Toolchain change: everything loads Init.
    write_old(&fx.toolchain.join("Init.olean"), "core Init 2");
    let (_, v) = pool(&fx, &[], "");
    assert_eq!(num(&v, "exported"), 8, "{v}");
}

#[test]
fn f02_switching_artifact_roots_reexports() {
    let fx = fixture(&EIGHT);
    sync(&fx);
    assert_eq!(pool(&fx, &[], "").0, 0);
    let other = fx.root.join("lib2");
    copy_tree(&fx.oleans, &other);
    let args = {
        let mut a = pool_args(&fx, &fx.out, &[]);
        let i = a.iter().position(|x| x == "--olean-root").unwrap();
        a[i + 1] = other.to_str().unwrap().into();
        a
    };
    let refs: Vec<&str> = args.iter().map(String::as_str).collect();
    let (code, v) = run_env(&refs, &fx, &[]);
    assert_eq!(code, 0, "{v}");
    assert_eq!(num(&v, "exported"), 8, "{v}");
    assert_eq!(p(&v)["reexport_reasons"]["artifact-root-changed"], 8);
}

#[test]
fn f02_same_size_same_mtime_replacement_needs_strict_mode() {
    let fx = fixture(&EIGHT);
    sync(&fx);
    assert_eq!(pool(&fx, &[], "").0, 0);
    let olean = fx.oleans.join("Forest/M5.olean");
    replace_keep_stat(&olean, b"olean X5");
    // Fast path: invisible by its stated assumption.
    let (_, fast) = pool(&fx, &[], "");
    assert_eq!(num(&fast, "exported"), 0, "{fast}");
    // Strict path: rehashes everything and re-exports M5.
    let (_, strict) = pool(&fx, &["--verify-artifacts"], "");
    assert_eq!(num(&strict, "exported"), 1, "{strict}");
    assert_eq!(
        p(&strict)["reexport_reasons"]["artifact-environment-changed"],
        1
    );
    assert!(
        num(&strict, "artifacts_hashed") >= 8 + 8 + 8 + 1,
        "{strict}"
    );
}

fn copy_tree(from: &Path, to: &Path) {
    fs::create_dir_all(to).unwrap();
    for e in fs::read_dir(from).unwrap().flatten() {
        let dst = to.join(e.file_name());
        if e.path().is_dir() {
            copy_tree(&e.path(), &dst);
        } else {
            fs::copy(e.path(), &dst).unwrap();
            set_old(&dst);
        }
    }
}

/// F03: a cached shard counts only if its bytes match the job row.
#[test]
fn f03_damaged_or_missing_shards_and_receipts_are_reexported() {
    let fx = fixture(&EIGHT);
    sync(&fx);
    assert_eq!(pool(&fx, &[], "").0, 0);
    let cases: [(&str, &dyn Fn(&Path, &Path), &str); 5] = [
        (
            "Forest/M0.lean",
            &|s, _| fs::write(s, b"{\"module\":\"Forest.M0\"").unwrap(),
            "shard-mismatch",
        ),
        (
            "Forest/M1.lean",
            &|s, _| fs::remove_file(s).unwrap(),
            "shard-missing",
        ),
        (
            "Forest/M2.lean",
            // Interruption between shard publication and job publication:
            // a different shard in place, the row still names the old one.
            &|s, _| {
                let mut b = fs::read(s).unwrap();
                b.extend_from_slice(b"{\"module\":\"Forest.M2\",\"name\":\"Forest.M2.c\"}\n");
                fs::write(s, b).unwrap()
            },
            "shard-mismatch",
        ),
        (
            "Forest/M3.lean",
            &|_, r| fs::write(r, b"{}\n").unwrap(),
            "receipt-mismatch",
        ),
        (
            "Forest/M4.lean",
            &|_, r| fs::remove_file(r).unwrap(),
            "receipt-missing",
        ),
    ];
    for (rel, damage, _) in &cases {
        damage(&shard_of(&fx, rel), &receipt_of(&fx, rel));
    }
    let (_, v) = pool(&fx, &[], "");
    assert_eq!(num(&v, "exported"), 5, "{v}");
    assert_eq!(p(&v)["reexport_reasons"]["shard-mismatch"], 2, "{v}");
    assert_eq!(p(&v)["reexport_reasons"]["shard-missing"], 1, "{v}");
    assert_eq!(p(&v)["reexport_reasons"]["receipt-mismatch"], 1, "{v}");
    assert_eq!(p(&v)["reexport_reasons"]["receipt-missing"], 1, "{v}");
    // Corruption the fast path cannot see (same size, same mtime) is
    // caught by strict mode.
    let s5 = shard_of(&fx, "Forest/M5.lean");
    set_old(&s5); // age it past the racy window and let a run re-cache it
    assert_eq!(num(&pool(&fx, &[], "").1, "exported"), 0);
    let mut b = fs::read(&s5).unwrap();
    b[2] = b'X';
    replace_keep_stat(&s5, &b);
    let (_, fast) = pool(&fx, &[], "");
    assert_eq!(num(&fast, "exported"), 0, "{fast}");
    let (_, strict) = pool(&fx, &["--verify-artifacts"], "");
    assert_eq!(num(&strict, "exported"), 1, "{strict}");
    assert_eq!(p(&strict)["reexport_reasons"]["shard-mismatch"], 1);
}

/// F04: the complete receipt is kept next to its shard; a receipt for
/// another module or another artifact is refused at the transport.
#[test]
fn f04_receipt_is_preserved_and_bound_to_module_and_artifact() {
    let fx = fixture(&["M0", "M1"]);
    sync(&fx);
    assert_eq!(pool(&fx, &[], "").0, 0);
    let r = fs::read_to_string(receipt_of(&fx, "Forest/M1.lean")).unwrap();
    let v: Value = serde_json::from_str(&r).unwrap();
    assert_eq!(v["module_identity"], "Forest.M1");
    assert_eq!(v["schema"], "aleph_ir.export_receipt/v2");
    assert_eq!(
        v["provenance"]["loaded_modules"],
        serde_json::json!(["Init", "Forest.M0", "Forest.M1"])
    );

    let fx = fixture(&["M0"]);
    sync(&fx);
    let (_, v) = pool_env(&fx, &[], &[("FAKE_RECEIPT_MODULE", "Forest.Other")]);
    assert_eq!(p(&v)["failed"]["exporter-receipt-mismatch"], 1, "{v}");
    assert_eq!(shard_files(&fx.out), 0);
    let (_, v) = pool_env(&fx, &["--retry-failed"], &[("FAKE_ARTIFACT_DIGEST", "00")]);
    assert_eq!(p(&v)["failed"]["artifact-changed-during-export"], 1, "{v}");
    assert_eq!(shard_files(&fx.out), 0);
}

/// F05: one owner per database and per output directory.
#[test]
fn f05_a_live_owner_makes_competitors_refuse_busy() {
    let fx = fixture(&EIGHT);
    sync(&fx);
    // Another live process owns the database.
    let mut lock = fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .open(fx.root.join("sync.db.owner.lock"))
        .unwrap();
    lock.try_lock().unwrap();
    let (code, v) = sync_with(&fx, &[]);
    assert_eq!(
        (code, p(&v)["code"].clone()),
        (11, "store-busy".into()),
        "{v}"
    );
    let stale = fx.out.join("shards/zz/live.jsonl.4242.tmp");
    fs::create_dir_all(stale.parent().unwrap()).unwrap();
    fs::write(&stale, b"another process is writing this").unwrap();
    let (code, v) = pool(&fx, &[], "");
    assert_eq!(
        (code, p(&v)["code"].clone()),
        (11, "store-busy".into()),
        "{v}"
    );
    assert!(
        stale.exists(),
        "a refused pool must not clean another owner's temp files"
    );
    use std::io::Write;
    let _ = lock.flush();
    drop(lock);
    // Owner gone: both run.
    assert_eq!(sync_with(&fx, &[]).0, 0);

    // Two pools on one output directory from different databases.
    let fx2db = fx.root.join("second.db");
    let (code, _) = run_env(
        &[
            "sync",
            "--root",
            fx.src.to_str().unwrap(),
            "--db",
            fx2db.to_str().unwrap(),
        ],
        &fx,
        &[],
    );
    assert_eq!(code, 0);
    let a = pool_args(&fx, &fx.out, &["--jobs", "1"]);
    let a_refs: Vec<&str> = a.iter().map(String::as_str).collect();
    let first = command(&fx, &a_refs, &[("FAKE_SLEEP", "0.3")])
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    std::thread::sleep(Duration::from_millis(300));
    let mut b = a.clone();
    let i = b.iter().position(|x| x == "--sync-db").unwrap();
    b[i + 1] = fx2db.to_str().unwrap().into();
    let b_refs: Vec<&str> = b.iter().map(String::as_str).collect();
    let (code, v) = run_env(&b_refs, &fx, &[]);
    assert_eq!(
        (code, p(&v)["code"].clone()),
        (11, "export-out-busy".into()),
        "{v}"
    );
    let out = first.wait_with_output().unwrap();
    assert_eq!(out.status.code(), Some(0));
    // The planted file's owner is gone now; the accepted pool removed it.
    assert_eq!(tmp_files(&fx.out), 0);
}

#[test]
fn f05_simultaneous_pools_never_interleave_and_killed_owner_recovers() {
    let fx = fixture(&EIGHT);
    sync(&fx);
    let args = pool_args(&fx, &fx.out, &["--jobs", "2"]);
    let refs: Vec<&str> = args.iter().map(String::as_str).collect();
    let spawn = || {
        command(&fx, &refs, &[("FAKE_SLEEP", "0.2")])
            .output()
            .unwrap()
    };
    let outs: Vec<_> = std::thread::scope(|s| {
        let hs: Vec<_> = (0..3).map(|_| s.spawn(spawn)).collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let mut accepted = 0;
    for o in &outs {
        let v: Value = serde_json::from_slice(&o.stdout).unwrap();
        match o.status.code() {
            Some(0) => accepted += 1,
            Some(11) => assert_eq!(p(&v)["code"], "store-busy", "{v}"),
            other => panic!("{other:?} {v}"),
        }
    }
    assert!(accepted >= 1);
    assert_eq!(calls(&fx), 8, "each module exported exactly once");

    // Kill the owner mid-run; the next invocation takes over.
    write_old(&fx.oleans.join("Forest/M0.olean"), "olean M0 v2");
    let mut child = command(&fx, &refs, &[("FAKE_SLEEP", "2")])
        .stdout(Stdio::null())
        .spawn()
        .unwrap();
    std::thread::sleep(Duration::from_millis(300));
    let _ = child.kill();
    let _ = child.wait();
    let (code, v) = pool(&fx, &[], "");
    assert_eq!(code, 0, "{v}");
    assert_eq!(num(&v, "exported"), 3, "{v}");
    assert_eq!(tmp_files(&fx.out), 0);
}

/// F06: deleted sources lose their job rows and shards; a job that turns
/// failed loses its old shard.
#[test]
fn f06_deleted_sources_and_failed_jobs_leave_no_stale_shards() {
    let fx = fixture(&EIGHT);
    sync(&fx);
    assert_eq!(pool(&fx, &[], "").0, 0);
    assert_eq!(shard_files(&fx.out), 8);
    fs::remove_file(fx.src.join("Forest/M7.lean")).unwrap();
    sync(&fx);
    let (_, v) = pool(&fx, &[], "");
    assert_eq!(num(&v, "stale_jobs_removed"), 1, "{v}");
    assert_eq!(num(&v, "stale_files_removed"), 2, "{v}");
    assert_eq!(shard_files(&fx.out), 7);
    fs::write(fx.oleans.join("Forest/M6.olean"), "olean M6 v2").unwrap();
    let (_, v) = pool_env(&fx, &[], &[("FAKE_FAIL_ALL", "1")]);
    assert_eq!(p(&v)["failed"]["exporter-nonzero-exit"], 1, "{v}");
    assert_eq!(shard_files(&fx.out), 6);
}

/// F07: a descendant that keeps stderr open cannot hold a job past its
/// deadline.
#[test]
fn f07_timeout_is_bounded_when_descendants_hold_stderr() {
    let fx = fixture(&["Hang"]);
    sync(&fx);
    let t = Instant::now();
    let (code, v) = pool(&fx, &["--timeout-s", "1"], "");
    let took = t.elapsed();
    assert_eq!(code, 0, "{v}");
    assert_eq!(p(&v)["failed"]["exporter-timeout"], 1, "{v}");
    assert!(took < Duration::from_secs(10), "took {took:?}");
}

/// F08: a changed timeout makes a failed job eligible again.
#[test]
fn f08_changed_timeout_retries_failed_jobs() {
    let fx = fixture(&["Bad"]);
    sync(&fx);
    pool(&fx, &[], "");
    let base = calls(&fx);
    let (_, same) = pool(&fx, &[], "");
    assert_eq!(num(&same, "failed_current_skipped"), 1);
    let (_, v) = pool(&fx, &["--timeout-s", "900"], "");
    assert_eq!(p(&v)["reexport_reasons"]["timeout-changed"], 1, "{v}");
    assert_eq!(calls(&fx), base + 1);
}

// Second review of 2abc14bf (four findings). Each control fails on
// 2abc14bf and passes after the repair.

/// P1: a dependency rebuilt while the exporter runs leaves no `done` row:
/// the job fails `artifact-changed-during-export` and the next run
/// re-exports it, also in strict mode.
#[test]
fn r2_p1_dependency_rebuilt_during_export_is_not_marked_current() {
    let fx = fixture(&["M0", "M1"]);
    sync(&fx);
    let dep = fx.oleans.join("Forest/M0.olean");
    let (code, v) = pool_env(
        &fx,
        &["--prefix", "Forest/M1"],
        &[
            ("FAKE_MUTATE", dep.to_str().unwrap()),
            ("FAKE_MUTATE_MOD", "Forest.M1"),
        ],
    );
    assert_eq!(code, 0, "{v}");
    assert_eq!(p(&v)["failed"]["artifact-changed-during-export"], 1, "{v}");
    assert_eq!(shard_files(&fx.out), 0, "no shard from the old bytes");
    // Time passes: the rebuilt dependency is now older than any new export.
    set_old(&dep);
    let base = calls(&fx);
    let (code, v) = pool(&fx, &["--prefix", "Forest/M1", "--verify-artifacts"], "");
    assert_eq!(code, 0, "{v}");
    assert_eq!(num(&v, "exported"), 1, "{v}");
    assert_eq!(
        p(&v)["reexport_reasons"]["previous-artifact-changed-during-export"],
        1,
        "{v}"
    );
    assert_eq!(calls(&fx), base + 1);
    let (_, v) = pool(&fx, &["--prefix", "Forest/M1", "--verify-artifacts"], "");
    assert_eq!(num(&v, "current_skipped"), 1, "{v}");
}

/// P2: a symlink to the database derives the same owner lock.
#[test]
fn r2_p2_symlinked_database_shares_the_owner_lock() {
    let fx = fixture(&EIGHT);
    sync(&fx);
    let link = fx.root.join("alias.db");
    std::os::unix::fs::symlink(&fx.db, &link).unwrap();
    let args = pool_args(&fx, &fx.out, &[]);
    let refs: Vec<&str> = args.iter().map(String::as_str).collect();
    let mut owner = command(&fx, &refs, &[("FAKE_SLEEP", "1")])
        .stdout(Stdio::null())
        .spawn()
        .unwrap();
    std::thread::sleep(Duration::from_millis(400));
    let via_link = [
        "sync",
        "--root",
        fx.src.to_str().unwrap(),
        "--db",
        link.to_str().unwrap(),
    ];
    let (code, v) = run_env(&via_link, &fx, &[]);
    let _ = owner.wait();
    assert_eq!(code, 11, "sync through the symlink must refuse: {v}");
    assert_eq!(p(&v)["code"], "store-busy", "{v}");
    // Once free, the alias works and is the same database.
    let (code, v) = run_env(&via_link, &fx, &[]);
    assert_eq!(code, 0, "{v}");
    assert_eq!(num(&v, "files_read"), 0, "{v}");
}

/// P2: job rows are bound to the output directory that owns their files,
/// so switching `--out` and back leaves no shard of a deleted module.
#[test]
fn r2_p2_switching_output_directories_leaves_no_stale_shards() {
    let fx = fixture(&["M0", "M1"]);
    sync(&fx);
    let a = fx.out.clone();
    let b = fx.root.join("out_b");
    assert_eq!(pool(&fx, &[], "").0, 0);
    assert_eq!(shard_files(&a), 2);
    fs::remove_file(fx.src.join("Forest/M1.lean")).unwrap();
    sync(&fx);
    let args = pool_args(&fx, &b, &[]);
    let refs: Vec<&str> = args.iter().map(String::as_str).collect();
    let (code, v) = run_env(&refs, &fx, &[]);
    assert_eq!(code, 0, "{v}");
    assert_eq!(num(&v, "stale_jobs_removed"), 1, "{v}");
    assert_eq!(p(&v)["reexport_reasons"]["out-dir-changed"], 1, "{v}");
    assert_eq!(shard_files(&b), 1);
    let (code, v) = pool(&fx, &[], "");
    assert_eq!(code, 0, "{v}");
    assert_eq!(shard_files(&a), 1, "only M0 in A: {v}");
    assert_eq!(shard_files(&b), 0, "M0 moved back to A: {v}");
    assert_eq!(
        files_with(&a, &|p| p.to_string_lossy().ends_with(".receipt.json")),
        1
    );
}

/// P2: a shard and receipt published by a run that died before its job
/// row was written are removed on recovery once nothing names them. The
/// crash state is planted: final files under `shards/` with no row.
#[test]
fn r2_p2_files_orphaned_by_a_crash_are_reconciled() {
    let fx = fixture(&["M0", "M1"]);
    sync(&fx);
    assert_eq!(pool(&fx, &["--prefix", "Forest/M0"], "").0, 0);
    let shard = shard_of(&fx, "Forest/M1.lean");
    fs::create_dir_all(shard.parent().unwrap()).unwrap();
    fs::write(&shard, "{\"module\":\"Forest.M1\"}\n").unwrap();
    fs::write(receipt_of(&fx, "Forest/M1.lean"), "{}\n").unwrap();
    fs::remove_file(fx.src.join("Forest/M1.lean")).unwrap();
    sync(&fx);
    let (code, v) = pool(&fx, &[], "");
    assert_eq!(code, 0, "{v}");
    assert_eq!(num(&v, "orphan_files_removed"), 2, "{v}");
    assert!(!shard.exists() && !receipt_of(&fx, "Forest/M1.lean").exists());
    assert_eq!(shard_files(&fx.out), 1);
}

/// The orphan sweep is safe only if one database owns an output
/// directory: a second database refuses it.
#[test]
fn r2_output_directory_belongs_to_one_database() {
    let fx = fixture(&["M0"]);
    sync(&fx);
    assert_eq!(pool(&fx, &[], "").0, 0);
    let other = fx.root.join("other.db");
    let s = [
        "sync",
        "--root",
        fx.src.to_str().unwrap(),
        "--db",
        other.to_str().unwrap(),
    ];
    assert_eq!(run_env(&s, &fx, &[]).0, 0);
    let mut args = pool_args(&fx, &fx.out, &[]);
    args[2] = other.to_str().unwrap().into();
    let refs: Vec<&str> = args.iter().map(String::as_str).collect();
    let (code, v) = run_env(&refs, &fx, &[]);
    assert_eq!(code, 11, "{v}");
    assert_eq!(p(&v)["code"], "export-out-foreign", "{v}");
    assert_eq!(shard_files(&fx.out), 1, "nothing removed");
}
