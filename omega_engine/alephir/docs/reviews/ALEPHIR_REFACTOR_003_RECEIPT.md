# ALEPHIR_REFACTOR_003 receipt: Rust correctness, storage and query scaling

AuthorityEffect: None.

Scope: TARGET 003 of `ALEPHIR_ADVERSARIAL_REVIEW_001.md` (defects a–i). Phase 01 and Phase 02 authority boundaries are kept: no verifier, replay census, export receipt or schema contract was weakened. TARGET 004 was not started.

Labels: PROVED (formal proof), CHECKED (command run here, result shown), REPORTED (from the review, not re-run), ASSUMED (trusted, not checked), REFUTED (checked false), OPEN (not done).

## Identity

| Item | Value |
|---|---|
| Starting commit | `e820409472a89fd796b28c827baff3e1cd862e8b` (main after Phase 02 merge #1833) |
| Implementation commit | the head of this PR (`claude/alephir-refactor-03-rust-storage`) |
| Rust | rustc 1.100.1, cargo 1.100.1; `CARGO_INCREMENTAL=0` |
| Lean | 4.35.0 (`lake build AlephIR aleph-demand-check aleph-export-ir` in `fm/lean`: success) |
| Python | `python3 -m unittest` in `omega_engine/alephir` |

## Method

Every defect got a regression test first. The storage tests (`src/alephir/tests/r6_phase03_storage.rs`) use only the public API, so the same file was compiled and run against an unmodified checkout of `e8204094` to take the "before" evidence (CHECKED). Domain tests live in `phase03_domain_tests` (detect.rs), `phase03_compress_tests` (compress.rs) and `phase03_tests` (store.rs). Detect and compress changes were mirrored in Python so the Rust/Python parity suite still compares like with like.

## Defects, reproductions, repairs

| Id | Defect (review) | Before, on `e8204094` (CHECKED) | Repair | After (CHECKED) |
|---|---|---|---|---|
| a | `check_index_coverage` parsed every `record_json` and ran one dep query per row on each `deps` / `analyze-families` | 50k-declaration `deps` query: 122 ms | New table `decl_index_coverage`; the flag is set in the same transaction as sig + dep reconciliation (ingest, backfill) and cleared by 7 triggers on any later change to `decl_dep`, `decl_structural_sig` or the record. The check is two indexed counts and one anti-join. `backfill` now visits only unflagged rows. Old full scan kept as `audit_index_coverage_full` | 16 ms (3 runs; release). 50k rows with `record_json = 'not json'` pass the flag check in 12 ms while the full audit refuses them: no record is parsed. Flag check and full audit agree after ingest, after 5 kinds of tampering, and after backfill |
| b | `verify-witness` parsed with serde's 128-level limit; `dag-stats` allowed 2048 | depth-200 witness: `malformed-json: recursion limit exceeded` | One constant `MAX_JSON_DEPTH = 2048` used by `dag-stats`, `verify-witness`, `ingest`, `detect`, `generalize`, every CLI file/inline loader and `aleph-ir-subst-verify` | depth-200 and depth-2000 witnesses round-trip; depth 2100 refused `malformed-json` |
| c1 | timeout mid-batch: open transaction rolled back, receipt counted the rows | `declarations_processed: 2`, rows in DB: 0 | Every budget stop commits the open batch first (it holds only fully written declarations); `counted_as: "committed"` | rows == `declarations_processed` |
| c2 | `--no-resume` ignored (`let _ = cfg.resume`) | second ingest accepted (1 duplicate) | Refuses `resume-disabled-existing-corpus` when the DB already holds declarations | refused |
| c3 | `--max-nodes` reset per declaration | limit 4 passed with 6 new nodes | Per-declaration interner gets the remaining run allowance (conservative: counts nodes already stored) | `max_nodes` hit, `unique_dag_nodes <= 4`, rows == processed |
| c4 | key cache cleared wholesale at 32,768 | (code) | `BoundedLru` (exact LRU eviction, 131,072 keys); module cache also LRU | unit test: only the least recent key evicted |
| c5 | commit every 25 rows under `synchronous=FULL` | (code) | CLI default `--batch-size 2000` (Python `engine_client.ingest` default too); writer opens with `PRAGMA synchronous=NORMAL` (WAL) | `PRAGMA synchronous` = 1 on writer |
| d | `resolve_expr_inner` recursive, 2 `sqlite3_prepare_v2` per node; `intern_with_budget` recursive | `inspect` and `dag-stats` at depth 2000 on a 1 MiB thread: stack overflow (both) | `resolve_expr_iterative`: post-order stack, one prepared statement, rows memoized by id, every node key recomputed and every parent→child key checked, cycles refused. `intern_with_budget` and `reconstruct` iterative with the same check order | depth 2000 on 1 MiB stack (release): pass; rebuilt tree equals input |
| e1 | `ExactRational::cmp` fell back to f64 | `2^70/(2^70+1)` vs `(2^70+1)/(2^70+2)`: `Equal` | sign test then exact 256-bit cross product | correct order; ==, antisymmetry, transitivity on 10 values |
| e2 | `normalized_subterms_fast` used whole-declaration depth (`v_free` dead) | `["@",F,["v",0]]` emitted under a `lam` | each subterm normalized at its own root; children under a binder rebound (`v_free 0` → `v l`) | inner app emits `["@",F,["v_free",0]]` |
| e3 | `--aliases` ignored in `bucket_pairs` | wrong pair `(Aleph.f, Math.a)` | rare-subterm and same-body postings use the expanded trees (Python had the same defect; fixed in both) | alias-equal pairs ranked first |
| e4 | `expand_aliases` walked metadata arrays and dropped levels | levels lost | walks only expression child positions; alias levels put on the target's head `c`; conflicting levels refused `alias-level-conflict`, levels with no head `alias-level-loss` | pass |
| e5 | `contains_var` saw binder-local variables as dependence | `∀ x : Nat, x = x` classed `restriction` | `contains_loose_var(tree, depth)` | not a restriction |
| f1 | carrier `[0,"0"]` collided in `elem_str_key` | ACCEPTED (corrupt table) | refused `carrier-key-collision` | refused |
| f2 | `cost_budget = NaN` bypassed the budget | REPAIRED | NaN / ±inf refused `invalid-cost-budget`; comparison `cost_exceeds_budget(u64, f64)` is exact | refused (also via CLI) |
| f3 | `repair_cost` was f64 | `1.0` | `Option<u64>`; a negative class delta raises `repair-cost-invariant` | integer |
| g1 | `canonical_condition` skipped AST `validate` | `["c",42,[]]` keyed as `["pi-unit/v1",0,[[0,["c",42,[]]]],…]` | validates first, as `anti_unify` does | refused `malformed-tree` |
| g2 | `transport_certificate` used `universes = 0` while the index used the real count | (code, `store.rs` index_conditions) | `transport_certificate_with_universes`; `index-conditions` passes the declarations' count and refuses differing counts; CLI `transport-cert --universes N` | certificate `canonical_key` equals the indexed `worker_normal.normal` (`"pi-unit/v1",1,…`) |
| h | read-only commands opened `READWRITE\|CREATE` | `deps`, `inspect`, condition query on a missing path created the file | `SqliteDb::open_readonly` (`SQLITE_OPEN_READONLY`) for `query`, `inspect`, `analyze-families`, `deps`, condition queries | no file created; writes on the read-only handle fail `readonly` |
| i | `query_conditions("affected")` unbounded recursive CTE | 300-deep chain: whole closure returned, no bound | bounded BFS (depth 256, 100,000 names) over `decl_dep_target`; exceeding a bound refuses `affected-query-budget`, never returns a partial closure | exact below the bound; refused above |

## Schema changes

- SQLite `user_version` stays 4 (shared with Python `index.py`). Added `decl_index_coverage` and triggers `decl_cov_*`, all `IF NOT EXISTS`, created by `init_schema` (ingest, backfill). A database written before this phase has no flags: `deps` and `analyze-families` refuse `incomplete-index-coverage` until `aleph-ir backfill`, which sets them without rescanning rows that already match (fail closed, CHECKED).
- Ingest budget receipts: `counted_as` is now `"committed"` (no consumer reads it; grep CHECKED).
- New refusal codes: `resume-disabled-existing-corpus`, `affected-query-budget`, `carrier-key-collision`, `invalid-cost-budget`, `alias-level-conflict`, `alias-level-loss`, `malformed-tree` from `canonical_condition`.
- No export-ir-v2 record, receipt or Phase 02 schema contract changed.

## Exact results (CHECKED)

| Command | Result |
|---|---|
| `cargo test --release --no-fail-fast` (src/alephir) | 90 passed, 0 failed (65 lib + 2 + 3 + 5 + 4 + 11) |
| `cargo test --no-fail-fast` (debug) | 90 passed, 0 failed (r6 re-run after the debug stack fix) |
| r6 storage tests on unmodified `e8204094` | 10 of 11 fail or abort (2 stack overflows); `b_depth_beyond_bound` passed there too (old pre-scan already refused) |
| `python3 -m unittest discover -s tests -t .` (omega_engine/alephir, Lean 4.35 on PATH) | 750 run; failures 3, errors 5, skipped 7: the same 8 Phase 01/02 baseline tests, no new failure |
| Python parity `tests.test_r2_rust_parity tests.test_detect tests.test_detect_phase03_scoping tests.test_compress_phase03` | 50 run OK, 2 skipped (pilot TSVs absent) |
| 50k-decl `deps` query (release) | 16 ms (before 122 ms); coverage check 12 ms |

## Remaining trust assumptions

- ASSUMED: every writer of the corpus database is this engine or leaves the `decl_cov_*` triggers in place. Someone who drops the triggers or inserts coverage rows by hand can make the flag check accept stale indexes; `audit_index_coverage_full` still detects it and is the corroborating check.
- ASSUMED: SQLite `synchronous=NORMAL` in WAL mode may lose the last committed transactions on power loss but not corrupt the file (SQLite documentation, not tested here).
- The 1 MiB-stack claim is for release builds. Debug builds still overflow 1 MiB at depth 2000 inside serde_json's recursive parser and the recursive key/serialization helpers; the tests give debug builds 64 MiB (OPEN below).
- `cost_budget` stays a JSON float at the input (Python parity); only the comparison is exact.

## Unsupported or deferred (OPEN)

- `--no-raw-json` mode: not built. `record_json` is the only place the Phase 02 v2 fields (census, attributes, `kind_status`) live (Phase 02 handoff); dropping it would destroy information. Needs SQL columns for those fields first.
- Cross-declaration `ExprInterner`: not adopted (memory grows with the corpus). Cross-declaration reuse comes from the LRU key cache instead.
- Ingest throughput at 4M declarations: not measured; only the 50k fixture. The batch/synchronous change is not benchmarked against the old defaults.
- Iterative JSON parser / DAG wire form so depth can exceed 2048 and debug builds fit 1 MiB.
- Other recursive tree helpers (`exact_key`, `skeleton_key`, `compute_structural_sig`, `canonical_json`, `anti_unify`, detect walkers) are bounded only by the 2048 parse limit.
- `detect` still loads the corpus in RAM with uncapped buckets; `index_conditions` still loads all records in one transaction (cap now a named constant, `TRANSPORT_CERT_CAP = 12`).
- Windows: no live run; read-only open and iterative paths are platform-independent code.

## Baseline failures (unchanged, CHECKED)

`test_digests_match_raw_files`, `test_astra_documents_and_baseline`, `test_second_wave_is_bounded_and_targeted`, `test_six_assignments_three_families` (aleph_ir_006 custody), `test_dv_r08_coda_consolidation_lean_targets_verified`, `test_toolchain_mismatch_flagged_not_promoted` (fixture never committed), import errors `test_rust_engine_parity`, `test_store_compat_and_recovery`.

## Phase 04 handoff

- TARGET 004 can rely on: one JSON depth bound, iterative store resolution, flag-based coverage with a full audit available, exact `repair_cost`, and ingest receipts whose counts equal committed rows.
- Accounting must read `decl_index_coverage` semantics (coverage = sig present + deps equal to the recorded set at flag time).
- If TARGET 004 adds SQL columns for v2 census/attributes, `--no-raw-json` becomes possible and should be revisited.
- No claim of Lean reconstruction, mathematical equivalence, or corpus-wide compression is made.
