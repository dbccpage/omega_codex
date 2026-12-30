//! Phase 05 (TARGET 005): `aleph-ir sync`, the Rust incremental,
//! parallel, crash-safe source inventory. Drives the binary as a caller
//! would. On the tree before Phase 05 every test here fails: `sync` was
//! an unknown subcommand (usage error, exit 2).
//!
//! AuthorityEffect: None.

use serde_json::Value;
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant, SystemTime};

const N: usize = 10_000;

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "aleph_r9_{}_{}_{name}",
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

fn old_time() -> SystemTime {
    SystemTime::now() - Duration::from_secs(3600)
}

fn write_old(path: &Path, text: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, text).unwrap();
    let f = fs::OpenOptions::new().write(true).open(path).unwrap();
    f.set_modified(old_time()).unwrap();
}

fn module_rel(i: usize) -> String {
    format!("Forest/D{:03}/M{i}.lean", i / 100)
}

fn module_name(i: usize) -> String {
    format!("Forest.D{:03}.M{i}", i / 100)
}

fn module_text(i: usize, salt: &str) -> String {
    let mut s = String::from("import Mathlib.Logic.Basic\n");
    if i > 0 {
        s.push_str(&format!("import {}\n", module_name((i - 1) / 2)));
    }
    s.push_str(&format!("\ntheorem t{i} : True := trivial -- {salt}\n"));
    s
}

/// Binary-tree forest of `n` Lean modules: module i imports its parent
/// (i-1)/2 and one external module.
fn forest(n: usize) -> PathBuf {
    let root = scratch("forest");
    for i in 0..n {
        write_old(&root.join(module_rel(i)), &module_text(i, "v0"));
    }
    root
}

/// Transitive importers of module j (its subtree), j included.
fn closure_of(j: usize, n: usize) -> BTreeSet<usize> {
    let mut out = BTreeSet::new();
    let mut stack = vec![j];
    while let Some(k) = stack.pop() {
        if k >= n || !out.insert(k) {
            continue;
        }
        stack.push(2 * k + 1);
        stack.push(2 * k + 2);
    }
    out
}

fn sync(root: &Path, db: &Path, extra: &[&str]) -> (i32, Value) {
    let out = Command::new(env!("CARGO_BIN_EXE_aleph-ir"))
        .arg("sync")
        .arg("--root")
        .arg(root)
        .arg("--db")
        .arg(db)
        .args(extra)
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&out.stdout);
    let value: Value = serde_json::from_str(text.trim()).unwrap_or_else(|e| {
        panic!(
            "bad json {e}: {text} {}",
            String::from_utf8_lossy(&out.stderr)
        )
    });
    (out.status.code().unwrap_or(-1), value)
}

fn payload(v: &Value) -> &Value {
    &v["payload"]
}

fn n(v: &Value, key: &str) -> u64 {
    payload(v)[key]
        .as_u64()
        .unwrap_or_else(|| panic!("{key} missing in {v}"))
}

#[test]
fn sync_uses_engine_envelope_and_full_first_run() {
    let root = forest(200);
    let db = root.with_extension("db");
    let (code, v) = sync(&root, &db, &[]);
    assert_eq!(code, 0, "{v}");
    assert_eq!(v["schema"], "aleph_ir.engine_result/v1");
    assert_eq!(v["authority_effect"], "None");
    assert_eq!(v["outcome"], "accepted");
    assert_eq!(payload(&v)["schema"], "aleph_ir.sync-report/v1");
    assert_eq!(n(&v, "files_seen"), 200);
    assert_eq!(n(&v, "files_read"), 200);
    assert_eq!(n(&v, "closure_rows_written"), 200);
    assert_eq!(payload(&v)["import_edges"]["resolved"], 199);
    assert_eq!(payload(&v)["import_edges"]["external"], 200);
    // The database inside the root is never inventoried (Python parity).
    let inside = root.join("state.db");
    let (code, v) = sync(&root, &inside, &[]);
    assert_eq!(code, 0, "{v}");
    assert_eq!(n(&v, "files_seen"), 200);
}

#[test]
fn incremental_one_file_change_touches_one_plus_reverse_deps() {
    let root = forest(N);
    let db = root.with_extension("db");
    let (code, first) = sync(&root, &db, &[]);
    assert_eq!(code, 0, "{first}");
    assert_eq!(n(&first, "files_read"), N as u64);

    // No change: zero reads, zero fact writes, zero closure writes.
    let (code, idle) = sync(&root, &db, &[]);
    assert_eq!(code, 0);
    assert_eq!(n(&idle, "files_read"), 0);
    assert_eq!(n(&idle, "fact_rows_written"), 0);
    assert_eq!(n(&idle, "closure_rows_written"), 0);
    assert_eq!(
        payload(&idle)["state_digest"],
        payload(&first)["state_digest"]
    );

    // One edit with a known reverse-dependency set.
    let j = 1250;
    let expected = closure_of(j, N);
    assert!(
        expected.len() > 1 && expected.len() < 50,
        "{}",
        expected.len()
    );
    write_old(&root.join(module_rel(j)), &module_text(j, "v1-edited"));
    let (code, after) = sync(&root, &db, &[]);
    assert_eq!(code, 0, "{after}");
    assert_eq!(n(&after, "files_read"), 1, "{after}");
    assert_eq!(n(&after, "fact_rows_written"), 1);
    assert_eq!(
        n(&after, "closure_rows_written"),
        expected.len() as u64,
        "closures written must be exactly the file plus its reverse dependencies"
    );
    assert_eq!(
        n(&after, "closure_rows_unchanged"),
        (N - expected.len()) as u64
    );
    assert_ne!(
        payload(&after)["state_digest"],
        payload(&first)["state_digest"]
    );
}

#[test]
fn deletion_is_reconciled_and_importers_lose_the_edge() {
    let root = forest(100);
    let db = root.with_extension("db");
    assert_eq!(sync(&root, &db, &[]).0, 0);
    fs::remove_file(root.join(module_rel(99))).unwrap(); // a leaf
    fs::remove_file(root.join(module_rel(3))).unwrap(); // has importers 7, 8, ...
    let (code, v) = sync(&root, &db, &[]);
    assert_eq!(code, 0, "{v}");
    assert_eq!(n(&v, "deleted"), 2);
    assert_eq!(n(&v, "files_read"), 0);
    // Module 3's direct importers now see a missing import in an owned
    // directory.
    assert!(payload(&v)["import_edges"]["missing"].as_u64().unwrap() >= 2);
}

#[test]
fn budget_interruption_resumes_to_the_same_state() {
    let root = forest(3000);
    let clean_db = root.with_extension("clean.db");
    let (code, clean) = sync(&root, &clean_db, &["--jobs", "1"]);
    assert_eq!(code, 0);

    let db = root.with_extension("cut.db");
    let (code, cut) = sync(&root, &db, &["--max-reads", "1100", "--batch", "500"]);
    assert_eq!(code, 13, "{cut}");
    assert_eq!(cut["outcome"], "budget_exhausted");
    assert_eq!(payload(&cut)["declarations_processed"], 1100);
    let (code, resumed) = sync(&root, &db, &["--jobs", "4"]);
    assert_eq!(code, 0, "{resumed}");
    // The 1,100 committed facts are reused, not re-read.
    assert_eq!(n(&resumed, "files_read"), 1900);
    assert_eq!(
        payload(&resumed)["state_digest"],
        payload(&clean)["state_digest"]
    );
}

#[test]
fn killed_process_resumes_to_the_same_state() {
    let root = forest(N);
    let clean_db = root.with_extension("clean.db");
    let (code, clean) = sync(&root, &clean_db, &[]);
    assert_eq!(code, 0);
    let want = payload(&clean)["state_digest"].clone();

    // Kill at several points; wherever the kill lands, the rerun reaches
    // the uninterrupted state.
    for (k, delay_ms) in [15u64, 60, 150, 400].into_iter().enumerate() {
        let db = root.with_extension(format!("kill{k}.db"));
        let mut child = Command::new(env!("CARGO_BIN_EXE_aleph-ir"))
            .arg("sync")
            .arg("--root")
            .arg(&root)
            .arg("--db")
            .arg(&db)
            .args(["--batch", "256", "--jobs", "2"])
            .stdout(Stdio::null())
            .spawn()
            .unwrap();
        std::thread::sleep(Duration::from_millis(delay_ms));
        let _ = child.kill(); // SIGKILL on Unix
        let _ = child.wait();
        let (code, v) = sync(&root, &db, &[]);
        assert_eq!(code, 0, "delay {delay_ms}: {v}");
        assert_eq!(payload(&v)["state_digest"], want, "delay {delay_ms}");
        let (_, again) = sync(&root, &db, &[]);
        assert_eq!(n(&again, "files_read"), 0);
    }
}

#[test]
fn racy_timestamp_rule_and_its_documented_limit() {
    let root = scratch("racy");
    let f = root.join("A.lean");
    fs::write(&f, "import B\n").unwrap(); // mtime = now: inside the racy window
    let db = root.with_extension("db");
    let (_, first) = sync(&root, &db, &[]);
    assert_eq!(n(&first, "files_read"), 1);
    // Same-size, same-mtime edit right after hashing: detected, because a
    // row hashed within 2 s of its mtime is never trusted.
    let meta = fs::metadata(&f).unwrap();
    fs::write(&f, "import C\n").unwrap();
    fs::OpenOptions::new()
        .write(true)
        .open(&f)
        .unwrap()
        .set_modified(meta.modified().unwrap())
        .unwrap();
    let (_, second) = sync(&root, &db, &[]);
    assert_eq!(n(&second, "files_read"), 1);
    assert_eq!(n(&second, "racy_rereads"), 1);
    assert_ne!(
        payload(&second)["state_digest"],
        payload(&first)["state_digest"]
    );

    // Outside the window the (size, mtime) trust is an assumption: an
    // edit that restores both is NOT seen without --verify-all. This is
    // the stated limit, not a hidden one.
    write_old(&f, "import D\n");
    let (_, third) = sync(&root, &db, &[]);
    assert_eq!(n(&third, "files_read"), 1);
    let old = fs::metadata(&f).unwrap().modified().unwrap();
    fs::write(&f, "import E\n").unwrap();
    fs::OpenOptions::new()
        .write(true)
        .open(&f)
        .unwrap()
        .set_modified(old)
        .unwrap();
    let (_, blind) = sync(&root, &db, &[]);
    assert_eq!(n(&blind, "files_read"), 0);
    assert_eq!(
        payload(&blind)["state_digest"],
        payload(&third)["state_digest"]
    );
    let (_, verified) = sync(&root, &db, &["--verify-all"]);
    assert_eq!(n(&verified, "files_read"), 1);
    assert_ne!(
        payload(&verified)["state_digest"],
        payload(&third)["state_digest"]
    );
}

#[test]
fn jobs_do_not_change_the_result_and_concurrent_syncs_never_interleave() {
    let root = forest(2000);
    let a = sync(&root, &root.with_extension("j1.db"), &["--jobs", "1"]).1;
    let b = sync(&root, &root.with_extension("j4.db"), &["--jobs", "4"]).1;
    assert_eq!(payload(&a)["state_digest"], payload(&b)["state_digest"]);

    // Two syncs on one database (F05): the database has one owner per
    // operation. Each run either completes with the reference state or
    // refuses `store-busy`; none fails, and none interleaves another's
    // fact batches or publication.
    let db = root.with_extension("shared.db");
    let spawn = || {
        Command::new(env!("CARGO_BIN_EXE_aleph-ir"))
            .arg("sync")
            .arg("--root")
            .arg(&root)
            .arg("--db")
            .arg(&db)
            .output()
            .unwrap()
    };
    let outs: Vec<_> = std::thread::scope(|s| {
        let hs: Vec<_> = (0..4).map(|_| s.spawn(spawn)).collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let mut accepted = 0;
    for o in &outs {
        let v: Value = serde_json::from_slice(&o.stdout).unwrap();
        match o.status.code() {
            Some(0) => {
                accepted += 1;
                assert_eq!(payload(&v)["state_digest"], payload(&a)["state_digest"]);
            }
            Some(11) => assert_eq!(payload(&v)["code"], "store-busy", "{v}"),
            other => panic!("{other:?}: {v}"),
        }
    }
    assert!(accepted >= 1);
    let (code, v) = sync(&root, &db, &[]);
    assert_eq!(code, 0, "{v}");
    assert_eq!(payload(&v)["state_digest"], payload(&a)["state_digest"]);
}

#[test]
fn one_database_per_root() {
    let a = forest(10);
    let b = forest(10);
    let db = a.with_extension("db");
    assert_eq!(sync(&a, &db, &[]).0, 0);
    let (code, v) = sync(&b, &db, &[]);
    assert_eq!(code, 11, "{v}");
    assert_eq!(payload(&v)["code"], "sync-root-mismatch");
}

#[test]
fn unreadable_tree_fails_closed_without_reconciling() {
    let root = forest(20);
    let db = root.with_extension("db");
    let (_, first) = sync(&root, &db, &[]);
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(root.join("nowhere.lean"), root.join("broken.lean")).unwrap();
        let (code, v) = sync(&root, &db, &[]);
        assert_eq!(code, 2, "{v}");
        assert_eq!(v["error"]["code"], "io-error");
        fs::remove_file(root.join("broken.lean")).unwrap();
        let (_, again) = sync(&root, &db, &[]);
        assert_eq!(
            payload(&again)["state_digest"],
            payload(&first)["state_digest"]
        );
        assert_eq!(n(&again, "deleted"), 0);
    }
    let _ = first;
}

#[test]
fn timing_is_reported_not_asserted() {
    // Elapsed time depends on the machine; the report carries it per
    // phase so a receipt can quote it.
    let root = forest(50);
    let t = Instant::now();
    let (_, v) = sync(&root, &root.with_extension("db"), &[]);
    assert!(payload(&v)["phase_ms"]["walk"].is_u64());
    assert!(t.elapsed() < Duration::from_secs(60));
}
