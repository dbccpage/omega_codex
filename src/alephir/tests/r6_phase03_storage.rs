//! ALEPHIR_REFACTOR_003 regressions for the Rust store, ingest and loaders.
//!
//! Each test names the TARGET 003 defect it reproduces. They use only the
//! public API so the same file compiles against the pre-repair crate, which
//! is how the "before" evidence in the receipt was taken.
//!
//! AuthorityEffect: None.

use aleph_ir::application::corpus_ops::IngestConfig;
use aleph_ir::application::corpus_ops::{
    ingest_jsonl, inspect_declaration, query_declarations, query_deps,
};
use aleph_ir::application::dag_ops::{analyze_jsonl, verify_witness};
use aleph_ir::application::generalize_op::run_query_conditions;
use aleph_ir::domain::expr::Budget;
use aleph_ir::domain::ir_keys::QueryFilter;
use aleph_ir::outcome::MathematicalOutcome;
use serde_json::{json, Value};
use std::io::{BufRead, Cursor, Read};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

/// 1 MiB (the Windows main-thread default) for the release build this
/// claim is about. Debug builds keep serde_json's recursive parser and the
/// recursive key/serialization helpers with unoptimized frames, which do not
/// fit in 1 MiB at depth 2000; they get 64 MiB (recorded as OPEN in the
/// ALEPHIR_REFACTOR_003 receipt).
fn deep_stack() -> usize {
    if cfg!(debug_assertions) {
        64 << 20
    } else {
        1 << 20
    }
}

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("aleph_ir_r6_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn cfg(db: &Path, batch_size: usize, resume: bool, budget: Budget) -> IngestConfig {
    IngestConfig {
        db_path: db.to_path_buf(),
        compiler_identity: "4.35.0".to_owned(),
        exporter_identity: "ExportIR".to_owned(),
        proof_body_policy: "omitted".to_owned(),
        package: "pkg".to_owned(),
        source_sha256: "s1".to_owned(),
        owner: String::new(),
        batch_size,
        resume,
        budget,
    }
}

fn decl_line(name: &str, type_tree: &Value) -> String {
    json!({
        "module": "M", "name": name, "kind": "theorem", "level_params": [],
        "type_tree": type_tree, "body_tree": null, "deps_type": [], "deps_body": []
    })
    .to_string()
}

fn nest_pi(depth: usize, leaf: Value) -> Value {
    let mut t = leaf;
    for _ in 0..depth {
        t = json!(["pi", 0, ["sort", ["0"]], t]);
    }
    t
}

/// Declaration rows durably written but held in an open (unpublished)
/// ingest generation (review 1872 F3).
fn pending_count(db: &Path) -> usize {
    use libsqlite3_sys as ffi;
    let path = std::ffi::CString::new(db.to_str().unwrap()).unwrap();
    let sql = std::ffi::CString::new("SELECT COUNT(*) FROM declaration WHERE pending_generation IS NOT NULL").unwrap();
    // SAFETY: a read-only connection and one prepared statement, both
    // finalized/closed before return; pointers come from SQLite itself.
    unsafe {
        let mut h: *mut ffi::sqlite3 = std::ptr::null_mut();
        assert_eq!(ffi::sqlite3_open_v2(path.as_ptr(), &mut h, ffi::SQLITE_OPEN_READONLY, std::ptr::null()), ffi::SQLITE_OK);
        let mut st: *mut ffi::sqlite3_stmt = std::ptr::null_mut();
        assert_eq!(ffi::sqlite3_prepare_v2(h, sql.as_ptr(), -1, &mut st, std::ptr::null_mut()), ffi::SQLITE_OK);
        assert_eq!(ffi::sqlite3_step(st), ffi::SQLITE_ROW);
        let n = ffi::sqlite3_column_int64(st, 0);
        ffi::sqlite3_finalize(st);
        ffi::sqlite3_close(h);
        n as usize
    }
}

fn row_count(db: &Path) -> usize {
    match query_declarations(
        db,
        &QueryFilter {
            name: None,
            module: None,
            contains: None,
            exact_key: None,
            type_key: None,
            kind: None,
            limit: 1_000_000,
        },
    )
    .expect("query ok")
    {
        MathematicalOutcome::Accepted(rows) => rows.len(),
        other => panic!("query refused: {other:?}"),
    }
}

/// (b) `verify-witness` parsed records with serde's default 128-level
/// recursion limit while `dag-stats` accepted 2048, so a witness emitted by
/// `dag-stats` on a depth-200 corpus could not be verified.
#[test]
fn b_verify_witness_accepts_depth_200_witness_emitted_by_dag_stats() {
    let left = nest_pi(200, json!(["c", [null, "Eq"], [["u", 0]]]));
    let right = nest_pi(200, json!(["c", [null, "Eq"], [["s", ["u", 0]]]]));
    let corpus = format!(
        "{}\n{}\n",
        json!({"module":"M","name":"a","kind":"def","level_params":["u"],"type_tree":left,"body_tree":null}),
        json!({"module":"M","name":"b","kind":"def","level_params":["u"],"type_tree":right,"body_tree":null})
    );
    let witness = match analyze_jsonl(Cursor::new(&corpus), Budget::unbounded(), true, false)
        .expect("dag-stats ok")
    {
        MathematicalOutcome::Obstructed(w) => w,
        other => panic!("expected obstruction, got {other:?}"),
    };
    match verify_witness(Cursor::new(&corpus), &witness, Budget::unbounded()) {
        Ok(MathematicalOutcome::Accepted(r)) => assert_eq!(r.status, "verified"),
        other => panic!("depth-200 witness must verify, got {other:?}"),
    }
}

/// (b, d) Exact witness round trip up to the shared JSON depth bound, on a
/// 1 MiB stack (the Windows main-thread default): interning and
/// reconstruction must not recurse once per expression level.
#[test]
fn b_d_depth_2000_round_trip_on_one_mib_stack() {
    let handle = std::thread::Builder::new()
        .stack_size(deep_stack())
        .spawn(|| {
            let left = nest_pi(2000, json!(["c", [null, "Eq"], [["u", 0]]]));
            let right = nest_pi(2000, json!(["c", [null, "Eq"], [["s", ["u", 0]]]]));
            let corpus = format!(
                "{}\n{}\n",
                json!({"module":"M","name":"a","kind":"def","level_params":["u"],"type_tree":left,"body_tree":null}),
                json!({"module":"M","name":"b","kind":"def","level_params":["u"],"type_tree":right,"body_tree":null})
            );
            let witness =
                match analyze_jsonl(Cursor::new(&corpus), Budget::unbounded(), true, false) {
                    Ok(MathematicalOutcome::Obstructed(w)) => w,
                    other => return Err(format!("dag-stats: {other:?}")),
                };
            match verify_witness(Cursor::new(&corpus), &witness, Budget::unbounded()) {
                Ok(MathematicalOutcome::Accepted(_)) => Ok(()),
                other => Err(format!("verify: {other:?}")),
            }
        })
        .unwrap();
    handle
        .join()
        .expect("no stack overflow")
        .expect("round trip");
}

/// (b) Past the bound every loader refuses with `malformed-json`; it never
/// crashes or silently truncates.
#[test]
fn b_depth_beyond_bound_is_refused_not_crashed() {
    let handle = std::thread::Builder::new()
        .stack_size(deep_stack())
        .spawn(|| {
            let deep = nest_pi(2100, json!(["sort", ["0"]]));
            let corpus = format!("{}\n", decl_line("deep", &deep));
            match analyze_jsonl(Cursor::new(&corpus), Budget::unbounded(), false, false) {
                Err(e) => e.code,
                other => format!("{other:?}"),
            }
        })
        .unwrap();
    assert_eq!(handle.join().expect("no stack overflow"), "malformed-json");
}

/// Reader that yields `fast` lines immediately, then stalls before each
/// further line, so a time budget expires mid-batch.
struct StallingReader {
    inner: Cursor<Vec<u8>>,
    lines_served: usize,
    fast: usize,
    stall: Duration,
}

impl Read for StallingReader {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        self.inner.read(buf)
    }
}

impl BufRead for StallingReader {
    fn fill_buf(&mut self) -> std::io::Result<&[u8]> {
        self.inner.fill_buf()
    }
    fn consume(&mut self, amt: usize) {
        let before = self.inner.position() as usize;
        self.inner.consume(amt);
        let data = self.inner.get_ref();
        let after = self.inner.position() as usize;
        let newlines = data[before..after].iter().filter(|&&b| b == b'\n').count();
        self.lines_served += newlines;
        if newlines > 0 && self.lines_served >= self.fast {
            std::thread::sleep(self.stall);
        }
    }
}

/// (c) A time budget hit mid-batch dropped the open transaction (rollback)
/// while the receipt said `counted_as: completed` for every row seen.
/// Since review 1872 F3 the committed rows stay unpublished until a run
/// completes.
/// Obligation: zero rolled-back rows counted as completed.
#[test]
fn c_ingest_time_budget_mid_batch_counts_only_durable_rows() {
    let dir = temp_dir("timeout");
    let db = dir.join("t.sqlite");
    let mut text = String::new();
    for i in 0..10 {
        text.push_str(&decl_line(
            &format!("M.t{i}"),
            &json!(["c", [null, format!("C{i}")], []]),
        ));
        text.push('\n');
    }
    let reader = StallingReader {
        inner: Cursor::new(text.into_bytes()),
        lines_served: 0,
        fast: 3,
        stall: Duration::from_millis(60),
    };
    let out = ingest_jsonl(
        reader,
        &cfg(
            &db,
            1000,
            true,
            Budget {
                max_time_ms: Some(40),
                ..Budget::unbounded()
            },
        ),
    )
    .expect("no engine error");
    let receipt = match out {
        MathematicalOutcome::BudgetExhausted(r) => r,
        other => panic!("expected budget exhaustion, got {other:?}"),
    };
    assert_eq!(receipt.budget_kind, "max_time_ms");
    assert_eq!(receipt.counted_as, "committed-unpublished");
    assert!(receipt.declarations_processed > 0, "{receipt:?}");
    assert_eq!(
        pending_count(&db),
        receipt.declarations_processed,
        "rows durably committed must equal declarations_processed ({receipt:?})"
    );
    // review 1872 F3: an interrupted ingest is not published to readers
    assert_eq!(row_count(&db), 0);
    let _ = std::fs::remove_dir_all(&dir);
}

/// (c) `--no-resume` was parsed and then ignored (`let _ = cfg.resume`).
/// It now refuses to add to a database that already holds declarations.
#[test]
fn c_no_resume_refuses_existing_corpus() {
    let dir = temp_dir("noresume");
    let db = dir.join("n.sqlite");
    let line = format!("{}\n", decl_line("M.a", &json!(["c", [null, "A"], []])));
    assert!(matches!(
        ingest_jsonl(
            Cursor::new(line.clone()),
            &cfg(&db, 10, true, Budget::unbounded())
        ),
        Ok(MathematicalOutcome::Accepted(_))
    ));
    match ingest_jsonl(Cursor::new(line), &cfg(&db, 10, false, Budget::unbounded())) {
        Ok(MathematicalOutcome::Refused(r)) => {
            assert_eq!(r.code, "resume-disabled-existing-corpus")
        }
        other => panic!("--no-resume must refuse a non-empty corpus, got {other:?}"),
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// (c) `--max-nodes` was applied to a fresh per-declaration interner, so it
/// bounded each declaration, not the run: two declarations of 3 new nodes
/// each passed a limit of 4.
#[test]
fn c_max_nodes_is_run_wide() {
    let dir = temp_dir("maxnodes");
    let db = dir.join("m.sqlite");
    let t1 = json!(["@", ["c", [null, "F1"], []], ["c", [null, "A1"], []]]);
    let t2 = json!(["@", ["c", [null, "F2"], []], ["c", [null, "A2"], []]]);
    let text = format!("{}\n{}\n", decl_line("M.a", &t1), decl_line("M.b", &t2));
    let out = ingest_jsonl(
        Cursor::new(text),
        &cfg(
            &db,
            10,
            true,
            Budget {
                max_nodes: Some(4),
                ..Budget::unbounded()
            },
        ),
    )
    .expect("no engine error");
    match out {
        MathematicalOutcome::BudgetExhausted(r) => {
            assert_eq!(r.budget_kind, "max_nodes");
            assert!(r.unique_dag_nodes <= 4, "{r:?}");
            assert_eq!(pending_count(&db), r.declarations_processed);
            assert_eq!(row_count(&db), 0);
        }
        other => panic!("6 new nodes must exhaust a run-wide limit of 4, got {other:?}"),
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// (d) `inspect` resolved the stored DAG recursively with two fresh
/// `sqlite3_prepare_v2` calls per node; on a 1 MiB stack a depth-2000
/// declaration overflowed.
#[test]
fn d_inspect_depth_2000_on_one_mib_stack() {
    let handle = std::thread::Builder::new()
        .stack_size(deep_stack())
        .spawn(|| {
            let dir = temp_dir("inspect");
            let db = dir.join("i.sqlite");
            let tree = nest_pi(2000, json!(["c", [null, "Nat"], []]));
            let text = format!("{}\n", decl_line("M.deep", &tree));
            match ingest_jsonl(Cursor::new(text), &cfg(&db, 10, true, Budget::unbounded())) {
                Ok(MathematicalOutcome::Accepted(_)) => {}
                other => return Err(format!("ingest: {other:?}")),
            }
            let out = match inspect_declaration(&db, None, Some("M.deep"), None) {
                Ok(MathematicalOutcome::Accepted(d)) => {
                    Ok((d.verified_round_trip, d.type_tree == tree))
                }
                other => Err(format!("{other:?}")),
            };
            let _ = std::fs::remove_dir_all(&dir);
            out
        })
        .unwrap();
    let (ok, same) = handle.join().expect("no stack overflow").expect("inspect");
    assert!(ok);
    assert!(same, "rebuilt tree differs from the ingested tree");
}

/// (h) Read-only commands opened `READWRITE|CREATE`, so a mistyped path
/// silently created an empty database file.
#[test]
fn h_query_commands_do_not_create_databases() {
    let dir = temp_dir("readonly");
    let missing = dir.join("does_not_exist.sqlite");
    let _ = query_deps(&missing, "x", "forward", 1, 10);
    let _ = run_query_conditions(&missing, "affected", "x");
    let _ = inspect_declaration(&missing, Some(1), None, None);
    assert!(!missing.exists(), "a read-only command created {missing:?}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// (i) `query_conditions("affected")` ran an unbounded recursive CTE.
/// It is now a bounded breadth-first walk that refuses rather than return a
/// silently partial closure, and is exact below the bound.
#[test]
fn i_affected_query_is_bounded_and_exact() {
    let dir = temp_dir("affected");
    let db = dir.join("a.sqlite");
    let n = 300;
    let mut text = String::new();
    for i in 0..n {
        let deps: Vec<String> = if i == 0 {
            vec![]
        } else {
            vec![format!("M.c{}", i - 1)]
        };
        text.push_str(
            &json!({"module":"M","name":format!("M.c{i}"),"kind":"theorem","level_params":[],
                    "type_tree":["c",[null,format!("T{i}")],[]],"body_tree":null,
                    "deps_type":deps,"deps_body":[]})
            .to_string(),
        );
        text.push('\n');
    }
    assert!(matches!(
        ingest_jsonl(Cursor::new(text), &cfg(&db, 100, true, Budget::unbounded())),
        Ok(MathematicalOutcome::Accepted(_))
    ));
    match run_query_conditions(&db, "affected", &format!("M.c{}", n - 3)) {
        Ok(MathematicalOutcome::Accepted(hits)) => {
            let names: Vec<String> = hits.into_iter().map(|h| h.name).collect();
            assert_eq!(
                names,
                vec![
                    format!("M.c{}", n - 3),
                    format!("M.c{}", n - 2),
                    format!("M.c{}", n - 1)
                ]
            );
        }
        other => panic!("short affected chain must answer exactly, got {other:?}"),
    }
    match run_query_conditions(&db, "affected", "M.c0") {
        Ok(MathematicalOutcome::Refused(r)) => assert_eq!(r.code, "affected-query-budget"),
        other => panic!("a 300-deep chain must exceed the depth bound, got {other:?}"),
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// (a) Dependency queries on a 50k-declaration corpus. The coverage check
/// re-parsed every `record_json` and ran one dependency query per row on
/// every `deps` call.
#[test]
fn a_deps_query_on_50k_declarations() {
    let dir = temp_dir("deps50k");
    let db = dir.join("d.sqlite");
    let n = 50_000;
    let mut text = String::with_capacity(n * 200);
    for i in 0..n {
        let deps: Vec<String> = if i == 0 {
            vec![]
        } else {
            vec![format!("M.d{}", i - 1)]
        };
        text.push_str(
            &json!({"module":"M","name":format!("M.d{i}"),"kind":"theorem","level_params":[],
                    "type_tree":["c",[null,format!("T{i}")],[]],"body_tree":null,
                    "deps_type":deps,"deps_body":[]})
            .to_string(),
        );
        text.push('\n');
    }
    let t0 = Instant::now();
    assert!(matches!(
        ingest_jsonl(
            Cursor::new(text),
            &cfg(&db, 2000, true, Budget::unbounded())
        ),
        Ok(MathematicalOutcome::Accepted(_))
    ));
    let ingest_ms = t0.elapsed().as_millis();
    let _ = query_deps(&db, "M.d10", "forward", 2, 10); // warm the page cache
    let t1 = Instant::now();
    let out = query_deps(&db, "M.d49999", "forward", 3, 50).expect("no engine error");
    let query_ms = t1.elapsed().as_millis();
    match out {
        MathematicalOutcome::Accepted(r) => {
            assert!(r.index_coverage_complete);
            assert_eq!(r.total_active_decls, n);
            assert_eq!(r.nodes.len(), 4);
        }
        other => panic!("deps refused: {other:?}"),
    }
    eprintln!("r6 a_deps_query_on_50k: ingest_ms={ingest_ms} query_ms={query_ms}");
    if !cfg!(debug_assertions) {
        assert!(
            query_ms < 50,
            "deps query took {query_ms} ms on 50k declarations"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// (g) `canonical_condition` keyed malformed trees: it skipped the AST
/// validation that `anti_unify` performs.
#[test]
fn g_canonical_condition_refuses_malformed_trees() {
    use aleph_ir::domain::generalize::canonical_condition;
    let bad_name = json!(["pi", 0, ["c", 42, []], ["c", [null, "True"], []]]);
    let bad_level = json!(["pi", 0, ["sort", "not-a-level"], ["c", [null, "True"], []]]);
    for tree in [bad_name, bad_level] {
        match canonical_condition(&tree, 0) {
            Err(r) => assert_eq!(r.code, "malformed-tree", "{tree}"),
            Ok(c) => panic!("malformed tree {tree} was keyed as {}", c.key),
        }
    }
}
