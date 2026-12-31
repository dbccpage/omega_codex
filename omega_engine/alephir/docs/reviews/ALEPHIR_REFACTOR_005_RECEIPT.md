# ALEPHIR_REFACTOR_005 receipt: Rust-first corpus execution

AuthorityEffect: None.

Scope: TARGET 005 of `ALEPHIR_ADVERSARIAL_REVIEW_001.md` (move heavy corpus orchestration, parallel ingestion and incremental scanning from Python to Rust). Phase 01-04 authority boundaries are kept: no verifier, replay census, export receipt, schema contract, storage check or accounting refusal was weakened. `verified_mathematical_consolidation` stays refused (`archive-verification-unavailable`) until Phase 10; nothing in this phase produces or consumes a verification claim. TARGET 006 was not started.

Labels: PROVED (formal proof), CHECKED (command run here, result shown), REPORTED (from the review, not re-run), ASSUMED (trusted, not checked), REFUTED (checked false), OPEN (not done).

## Identity

| Item | Value |
|---|---|
| Starting commit | `55e2e3165b` (main after Phase 04 merge #1846) |
| Implementation commit | the head of this PR (`claude/alephir-refactor-05-rust-corpus`) |
| Rust | rustc/cargo 1.100.1; `CARGO_INCREMENTAL=0`; new dependency `rayon 1` |
| Lean | 4.35.0 (`lake build AlephIR aleph-demand-check aleph-export-ir` in `fm/lean`: success) |
| Python | 3.13; `python3 -m unittest` in `omega_engine/alephir` |
| Machine | 4 vCPU, 15 GB RAM, Linux (cloud container) |

## Method

Each defect got a failing test or a measurement first, on the unmodified tree. On `55e2e3165b`, `aleph-ir sync` and `aleph-ir export-pool` were unknown subcommands (usage error, exit 2), so every test in `r9_phase05_sync.rs` and `r10_phase05_export_pool.rs` failed; `r8_phase05_import_header.rs` did not compile (no `domain::import_header`); `cli_inventory_uses_engine_envelope` failed at its first assertion (CHECKED). The SQLITE_BUSY defect was found by a new test, not by the review.

## Defects, reproductions, repairs

| Id | Defect | Before (CHECKED unless marked) | Repair | After (CHECKED) |
|---|---|---|---|---|
| a | No Rust Lean import-header parser (`parse_import_facts` only in Python) | `r8` does not compile | `domain/import_header.rs`: port of `_HeaderTokens` + `parse_import_facts` (`import-parser/v3`), byte-offset walk | 52/52 shared cases (`tests/fixtures/import_header_v3/cases.json`, made by the Python oracle) equal in Rust; the Python test re-derives the file from the oracle |
| b | `Inventory.scan` re-walks and re-hashes every file on every call (review: O(N²/B) under batching) | unchanged rescan of an 11-file tree: `processed 0`, yet 11 file reads (`test_python_rescan_rereads_every_file_rust_reads_none`) | `aleph-ir sync --root D --db S`: stat walk, reuse rows whose size + mtime_ns + parser version are unchanged and whose mtime is ≥ 2 s older than the hashing run (racy-timestamp rule), read/SHA-256/parse the rest in parallel (`rayon`), one batched writer | same tree: rerun reads 0, writes 0 fact rows and 0 closure rows |
| c | Python state written as a whole file per module (`run_state.json`, review: O(N²) bytes) | REPORTED (not re-run; the Python path is unchanged) | Rust state is SQLite rows: `sync_file` (facts), `sync_closure` (dep-fp/v1), `sync_run`, `export_job`; a write happens only for a changed row | 10,000-file forest: idle rerun 0 rows; 1 edit = 1 fact row + 7 closure rows (= file + its 6 reverse dependents) |
| d | Rust had no parallelism (`rayon` absent) | REPORTED; confirmed no `rayon` in `Cargo.toml` | `rayon` pool for read/hash/parse in `sync`; thread pool of exporter processes in `export-pool` | `--jobs 1` and `--jobs 4` give the same `state_digest`; real exporter 57.5 s vs 15.2 s |
| e | `worker.py` serial, leaks `.aleph-*` dirs, copies transitive `.olean`s per module | REPORTED (Python path unchanged) | `aleph-ir export-pool`: N workers, each runs `aleph-export-ir --pairs M F` with `LEAN_PATH` (no copies), stdout to `<shard>.tmp`, guard deletes it on every exit path, atomic rename; stale `*.tmp` from a killed run are removed at start; calling thread is the only SQLite writer, one row per finished job | 7 hermetic tests; 0 temp files left after failures and after a SIGKILL |
| f | SQLITE_BUSY: two processes opening a fresh database fail with `database is locked` | new concurrency test failed 4 of 5 runs: `sqlite-exec-error: database is locked (in: PRAGMA journal_mode=WAL;)`. Cause: `busy_timeout` was set after the WAL switch, and the WAL switch can return BUSY without calling the busy handler | `sqlite_ffi::open`: `busy_timeout` first, WAL switch retried for the same 5 s budget; `exec` errors now name the statement | 6/6 runs pass; two concurrent `sync`s both exit 0 with equal `state_digest` (shared by the Phase 03 corpus store, which uses the same `open`) |
| g | `aleph-ir inventory` emitted raw JSON, not the `EngineEnvelope` contract | `cli_inventory_uses_engine_envelope` failed (`schema` missing) | `canon`, `fingerprint`, `reuse`, `tree` wrap results in the envelope; an invalid reuse contract is `refused` (exit 11), infrastructure errors stay exit 2 | m1 3/3; `inventory_parity.py` updated to read the payload: 20/20 |

## Schema changes

- New (second review): store schema `aleph_ir.sync-store/v3` (`export_job.out_dir`; a v2 store is refused `sync-store-schema-mismatch`), report fields `out_dir`, `orphan_files_removed`, `stale_jobs_deferred`, refusal `export-out-foreign`, job reason `artifact-changed-during-export` from the input fence.
- New (corrective pass): store schema `aleph_ir.sync-store/v2` (an older store is refused `sync-store-schema-mismatch`, not migrated), `export_job` binding columns (`timeout_s`, `artifact_root`, `artifact_set_digest`, `env_digest`, `env_modules_json`, `receipt_file`, `receipt_sha256`, `receipt_bytes`, `receipt_json`), table `export_artifact` (identity cache), `aleph_ir.export-pool-report/v2`, `state_digest_encoding = sha256/len64be-fields/v2`, environment digest `aleph_ir.export-env/v1`.
- New (first pass): `aleph_ir.sync-store/v1` (SQLite tables `sync_meta`, `sync_file`, `sync_closure`, `sync_run`, `export_job`), `aleph_ir.sync-report/v1`, `aleph_ir.export-pool-report/v1`, `aleph_ir.import-header-cases/v1` (shared cases file).
- Changed: `aleph-ir inventory *` output is now `aleph_ir.engine_result/v1` with the old object as `payload`. Only consumer found: `src/alephir/tests/inventory_parity.py` (updated). `converge.py inventory` is a separate Python command and is unchanged.
- Unchanged: export-ir-v2 records and receipts, the corpus store schema and its coverage semantics, replay receipts, account ledgers.

`sync` semantics (all CHECKED by tests):

- One database per root: another root is refused `sync-root-mismatch` (exit 11); a different module root `sync-module-root-mismatch`.
- `module` = `module_of(relpath(root, module_root)/rel)`; walk follows Python `os.walk(followlinks=False)`; the database and its `-wal`/`-shm`/`-journal` files are never inventoried; any walk or read error aborts with exit 2 before deletion reconciliation.
- `dep-fp/v1` closure per file via the existing Rust `fingerprint_dependencies`; import status (`resolved`, `ambiguous`, `unsupported`, `external`, `missing`) ported from `Inventory._import_status`, including its file-system probes for unresolved names.
- Crash safety: fact rows commit in batches (each row records the bytes it hashed); deletions, changed closures and the run's `complete` mark commit in one transaction. `state_digest` = SHA-256 over the joined fact + closure rows in path order (no stat facts, no timestamps), each field length-prefixed (F09).
- Publication (F01): the database is published only while its newest `sync_run` row is `complete`; a run writes its `running` row before its first fact batch.
- Ownership (F05): a run holds `<db>.owner.lock`, derived from the resolved database path (symlinks and `..` resolved; second review P2) (OS advisory lock, released by the OS when the process dies); a competing `sync` or `export-pool` refuses `store-busy` (exit 11).
- `--max-reads N`: budget stop (exit 13) after N files read and committed. `--verify-all`: re-read everything.

`export-pool` semantics (after the corrective pass): refuses `sync-required` (never synced) or `sync-unpublished` (newest run not complete); owns the database lock and `<out>/.export-pool.lock` (else `store-busy` / `export-out-busy`); per Lean module, olean = `<olean-root>/<components>.olean`. A `done` job is current only when closure fingerprint, exporter SHA-256, settings, canonical artifact root, the environment digest (toolchain library digest over every `.olean*` under `lean --print-libdir` or `--toolchain-libdir`; the module's own `.olean`/`.olean.server`/`.olean.private`; the same three of every project module in the receipt's `loaded_modules`), and the SHA-256 of shard and receipt files all equal the row. File identities: cached SHA-256 reused when size and mtime are unchanged and the mtime is 2 s older than the hash; `--verify-artifacts` rehashes everything. Failed jobs are retried with `--retry-failed` or when the timeout changes. `--limit N` is a budget stop. `done` means exit 0, every stdout line a JSON record of that module, exactly one receipt whose `module_identity` is the module, `requested_artifact` the `.olean` and `artifact_digest` the pre-run SHA-256; the receipt line is kept verbatim as `<shard-stem>.receipt.json` and in `export_job.receipt_json`. It does not validate or authenticate the receipt, or claim completeness (stated in `non_claims`).

After the second review: every own and loaded project artifact role must predate the export start by the 2 s window and keep the identity taken before the job (input fence), else the job fails `artifact-changed-during-export` and the next run retries it without `--retry-failed`. Job rows carry their canonical output directory; a row from another directory re-exports here and its old files are removed there under that directory's lock (busy: left for that directory's sweep). An output directory belongs to one sync database (`<out>/.export-pool.owner`); recovery removes final shard and receipt files under `shards/` that no row of this directory names.

## Corrective pass (review of `ecba7fe0`, F01-F10)

Each control is a test in `tests/r10_phase05_export_pool.rs` (CLI only). The same file was run against the reviewed binary (`git worktree` at `ecba7fe0`, `cargo test --release --test r10_phase05_export_pool`): 13 of 13 controls FAILED there, plus `rebuilt_olean...` whose expectation changed (M1 now re-exports with its dependency M0). After the repair all 20 pass.

| Id | Finding | Control (failure on `ecba7fe0`, CHECKED) | Repair | After (CHECKED) |
|---|---|---|---|---|
| F01 | Export consumed facts of an interrupted newer sync with older closures | `f01_budget_stopped...`: pool exit 0 instead of 11; `f01_killed...`: pool accepted a partly committed run | `SyncStore::publication`: published only while the newest run is `complete`; refusal `sync-unpublished` | budget stop and SIGKILL at 2/10/30/80/200 ms: refused while unpublished; resumed digest = clean run digest |
| F02 | Cache keyed on the base `.olean` stat only | `.olean.private` change: 0 re-exported (want 3); dependency `.olean` change: 1 (want 3); root switch: 0 (want 8); strict flag absent | environment digest (above), Phase 02 `artifact_set_digest` stored per job, `--verify-artifacts` | 3, 3, 8 re-exported; toolchain `Init.olean` change re-exports all 8; same-size same-mtime replacement: invisible to the fast path (stated), re-exported under `--verify-artifacts` |
| F03 | Shard existence counted as current | truncated / replaced / deleted shard, damaged / deleted receipt: skipped as current (test panicked reading the absent receipt) | shard and receipt SHA-256 bound to the row, checked through the identity cache | 5 of 5 re-exported with reasons `shard-mismatch` x2, `shard-missing`, `receipt-mismatch`, `receipt-missing`; same-size same-mtime shard corruption caught by `--verify-artifacts` |
| F04 | Receipt reduced to a count and a 400-byte tail | no receipt file; foreign-module receipt accepted | receipt kept verbatim (file + `receipt_json`); transport checks of module, artifact path, artifact digest, `loaded_modules` | foreign module -> `exporter-receipt-mismatch`, wrong digest -> `artifact-changed-during-export`, no shard published; live: every kept receipt of a real export passes `export_provenance.validate_receipt` (and fails it for another module) |
| F05 | Single writer only within a process; any pool deleted every `.tmp` | lock held by another process: sync and pool ran (exit 0); 3 simultaneous pools: 24 exporter calls for 8 modules | `infrastructure/owner_lock.rs` (`File::try_lock`), `store-busy` / `export-out-busy`, temp names `<final>.<pid>.tmp`, cleanup only by the owner | competitors refuse; a refused pool leaves another owner's temp file; 3 simultaneous pools: 8 calls; owner killed mid-run: next run takes over, no temp left |
| F06 | Deleted sources kept job rows and shards | 0 rows removed | stale rows and their files removed; a job turning failed or artifact-missing loses its old files | 1 row, 2 files removed; failed job's shard removed |
| F07 | Timeout could wait on a descendant holding stderr | `*Hang*` stand-in (background `sleep 30` keeps stderr): test exceeded 10 s | own process group, group kill, bounded reader wait (`STDERR_GRACE` 2 s) | `exporter-timeout` within 10 s at `--timeout-s 1` |
| F08 | Timeout absent from the retry key | changed timeout: not retried | `timeout_s` column; reason `timeout-changed` | retried |
| F09 | Delimiter-joined state digest | (framing ambiguity; no behavioural control) | length-prefixed fields, `state_digest_encoding` in the report | digests stable across resume/kill tests |
| F10 | Closure computation not incremental | (wording) | `incremental_scope` field in every sync report | stated: reads and row writes incremental, closure computation full-graph |

## Second review (of `2abc14bf`, four findings)

Controls are the `r2_*` tests in `tests/r10_phase05_export_pool.rs`. Run against `2abc14bf` (`git worktree`, same test file): 5 of 5 FAILED. After the repair (`75bfa2d2`): 25 of 25 pass.

| Id | Finding | Control on `2abc14bf` (CHECKED) | Repair | After (CHECKED) |
|---|---|---|---|---|
| P1 | Dependency rebuilt during the first export left a stale shard current, also under `--verify-artifacts` | stand-in exporter rewrites `M0.olean` after reading it while exporting M1: job `done`, no failure recorded | input fence over the module's and loaded project modules' `.olean`/`.server`/`.private` after each job | job fails `artifact-changed-during-export`, no shard; next strict run re-exports (`previous-artifact-changed-during-export`), the run after skips it |
| P2 | Symlink to the database bypassed the owner lock | `sync --db alias.db` committed while a pool held the real database's lock (exit 0) | `resolve_db_path` before deriving the lock, same path opened, in `sync` and `export-pool` | refused `store-busy`; after release the alias syncs the same database (0 reads) |
| P2 | Switching `--out` left a deleted module's shard behind | export to A, delete M1, run on B, back to A: 2 shards in A (want 1) | `export_job.out_dir`; foreign files removed under the foreign lock; reason `out-dir-changed` | A holds only M0, B none, one receipt in A |
| P2 | Crash between rename and job row orphaned files | planted crash state (final shard and receipt under `shards/`, no row; source then deleted): both files survive | orphan sweep against this directory's rows; `.export-pool.owner` so a second database refuses (`export-out-foreign`) instead of sweeping another database's files | 2 orphans removed; second database refused, nothing removed |

The crash control plants the post-crash disk state; it does not time a real SIGKILL into the microseconds between rename and row write (REPORTED as a limit of the control). Two existing tests now age rewritten `.olean`s (`write_old`), because a rewrite inside the fence window is, by design, a transient failure.

## Benchmarks (CHECKED, this machine)

Real tree `fm/lean` (`aleph-ir sync --root fm/lean`, release build, 4 jobs; RSS from `getrusage` of the child):

| Run | Files | Read | Bytes read | Fact rows / closure rows written | Wall | Peak RSS |
|---|---|---|---|---|---|---|
| cold cache, first run (before memory repair) | 222,338 (222,101 `.lean`) | 222,338 | 2,633,157,769 | 222,338 / 222,338 | 45.2 s | 972 MB |
| warm cache, first run (after memory repair) | 222,338 | 222,338 | 2,633,157,769 | 222,338 / 222,338 | 13.5 s | 579 MB |
| idle rerun | 222,338 | 0 | 0 | 0 / 0 | 9.4 s | 545 MB |

Phases of the idle rerun: walk 0.57 s, reuse decision 0.28 s, closure 6.2 s (in-memory dep-fp over 222k nodes and 688k edges), commit 1.7 s (point comparison, 0 writes). First-run disk writes: 1,260,408 blocks of 512 B (database 311 MB + WAL); idle rerun: 176 blocks. Closure status 1,178 complete / 221,160 incomplete; edges 2,044 resolved, 686,243 external, 171 missing (fm/lean imports Mathlib/Std, which are outside the tree).

The 972 MB first measurement held all facts, closures and change lists in memory; the repair streams the closure comparison through point lookups and computes the digest in SQLite. Same `state_digest` before and after (`da68d0fa...`).

Synthetic forest (10,000 `.lean`, binary import tree, as in `r9`): cold 0.26 s, 26 MB; idle 0.18 s, 0 rows; edit of `M1250` → 1 read, 1 fact row, 7 closure rows, 0.17 s.

Live export, real `aleph-export-ir` (`--pairs`, environment mode) on `fm/lean/Aleph` after `lake build GenesisCoreFoundations SpineNumberedReplays CosmosCheckpointNumbered` (partial build: 231 oleans; the full build fails on main, as recorded in Phase 02):

| Jobs | Modules considered | Exported | Artifact missing | Records | Shard bytes | Wall | Sum of job times |
|---|---|---|---|---|---|---|---|
| 1 | 3,382 | 114 | 3,268 | 8,557 | 45,601,999 | 57.5 s | 57.1 s |
| 4 | 3,382 | 114 | 3,268 | 8,557 | 45,601,999 | 15.2 s | 58.0 s |
| 4, rerun | 3,382 | 0 (114 current) | 3,268 | | | 0.13 s | |

The 114 shards are byte-identical between 1 and 4 jobs; every recorded `shard_sha256` equals an independent Python `hashlib` recomputation; all 8,557 records load through the existing `aleph-ir ingest` (8,557 rows in `declaration`). Peak RSS 706 MB is the largest exporter child (Lean environment import), not the pool.

After the corrective pass (`666d062d`+, same machine, page cache cold after a container restart; `fm/lean` now also holds 1,094 `.lake/build` files):

| Run | Files | Read | Bytes read | Rows written | Wall | Peak RSS |
|---|---|---|---|---|---|---|
| `fm/lean` first run | 223,432 | 223,432 | 2,951,344,932 | 223,432 / 223,432 | 40.8 s | 587 MB |
| `fm/lean` idle rerun | 223,432 | 0 | 0 | 0 / 0 | 7.8 s | 546 MB |
| 10k forest first / idle / edit of `M1250` | 10,000 | 10,000 / 0 / 1 | | 1 fact row, 7 closure rows on the edit (9,993 unchanged) | 0.62 / 0.16 / 0.20 s | 24 MB |

Live export-pool after the corrective pass (`fm/lean/Aleph`, 4 jobs, real exporter, 7,632 toolchain `.olean*` files):

| Run | Exported | Current | Artifact identities checked / hashed | Bytes hashed | Identity phase | Wall |
|---|---|---|---|---|---|---|
| first | 116 | 0 | 18,952 / 7,757 | 1,803,683,960 | 3.4 s | 21.7 s |
| rerun, fast path | 0 | 116 | 18,037 / 232 (fresh shards and receipts inside the racy window) | 49,611,511 | 0.11 s | 0.27 s |
| rerun, fast path | 0 | 116 | 18,037 / 17 | 2,959,167 | 0.09 s | 0.25 s |
| rerun, `--verify-artifacts` | 0 | 116 | 18,037 / 7,989 | 1,853,295,471 | 0.63 s (warm page cache) | 0.80 s |

After the second review (`75bfa2d2`, same tree, fresh v3 store; `sync` first run 25.4 s):

| Run | Exported | Current | Identities checked / hashed | Bytes hashed | Identity phase | Wall |
|---|---|---|---|---|---|---|
| first | 116 (0 fence failures) | 0 | 18,952 / 7,757 | 1,803,683,960 | 3.8 s | 20.7 s |
| rerun, fast path | 0 | 116 | 18,037 / 232 | 49,611,511 | 0.43 s | 0.60 s |
| rerun, fast path | 0 | 116 | 18,037 / 14 | 2,638,449 | 0.39 s | 0.56 s |
| rerun, `--verify-artifacts` | 0 | 116 | 18,037 / 7,989 | 1,853,295,471 | 0.91 s | 1.08 s |

The fence adds stats, not hashes, on this tree (no artifact moved during the run). Reruns are about 0.3 s slower than the table above; the identity phase dominates and the sweep walks `shards/`; the runs were not interleaved, so page-cache state differs (not isolated further).

Strict-mode cost is reported separately: 1.85 GB hashed per run (toolchain library 1.8 GB plus project artifacts, shards and receipts); with a cold page cache this is bounded by disk read speed. The first run's 3.4 s identity phase is the one-time toolchain hash that the fast path then reuses. 116 modules (not 114 as in the first pass) had `.olean`s: two more were built in the meantime.

## Parity with the Python reference (CHECKED)

| Tree | Paths | Fields compared per path | Mismatches |
|---|---|---|---|
| synthetic (cycle, self-loop, quoted name, `module`/`public meta import all`, missing and external imports, malformed header, BOM, side `.txt`, `.LEAN`) | 11 | sha256, module, imports, side imports, modifiers, anomalies, fingerprint, certificate, closure status, reasons | 0 |
| `fm/lean/Aleph` (module root `fm/lean`) | 3,398 | same | 0 |
| `fm/lean` full | 222,338 in both | same | 0. The Python scan took 2,262 s (37.7 min) and 1,031 MB; it saw 1,090 extra paths, all under `.lake/build/`, written by `lake build` after the Rust snapshot (paths only in Rust: 0) |

dep-fp/v1 and Tarjan parity on the graph cases of `inventory_parity.py`: 20/20.

## Test results (CHECKED)

| Command | Result |
|---|---|
| `cargo test --release --no-fail-fast` (src/alephir), second review | 145 passed, 0 failed (r10: 25) |
| `r2_*` controls against `2abc14bf` | 0 passed, 5 failed; with the new-field assertion removed, the out-dir control fails on its behaviour (2 shards in A) |
| `python3 -m pytest -q tests/test_phase05_rust_corpus.py`, second review | 6 passed |
| `cargo test --release --no-fail-fast` (src/alephir), corrective pass | 140 passed, 0 failed (72 lib + 2 + 3 + 20 + 5 + 4 + 11 + 11 + 2 + 10) |
| same test file `r10` against the reviewed binary `ecba7fe0` | 6 passed, 14 failed (all 13 controls + `rebuilt_olean...`) |
| `cargo test --release --no-fail-fast`, first pass | 127 passed (debug: 127) |
| `python3 src/alephir/tests/inventory_parity.py --bin target/debug/aleph-ir` | 20/20 |
| `python3 -m unittest tests.test_phase05_rust_corpus` | 6/6 (adds the live `validate_receipt` check) |
| `python3 -m unittest discover -s tests -t .` (Lean 4.35 + `aleph-export-ir` + `aleph-demand-check` built) | corrective pass: 767 run (233.7 s); failures 3, errors 5, skipped 7. First pass: 766 run, same counts. Both: the same 8 Phase 01-04 baseline tests, no new failure (761 in Phase 04 + 5 new) |
| `r9` concurrency test, 6 consecutive runs after repair f | 6/6 |

## Remaining trust assumptions

- ASSUMED: outside the 2 s racy window, a content change moves size or mtime. `racy_timestamp_rule_and_its_documented_limit` shows the limit: an edit that restores both size and mtime is not seen until `--verify-all`. Every report states the rule (`reuse_rule`).
- ASSUMED: `char::is_alphanumeric` / `char::is_numeric` stand in for Python `\w` / `\d`; they can differ only on non-ASCII letter-numbers and some combining marks at the start of an identifier. No difference occurred in the shared cases or in the parity runs above.
- The import facts are a syntactic header parse, not elaborator-verified (stated in every report). Fingerprints are invalidation indexes, not certificates.
- A `done` export job is a transport fact; receipts and provenance are validated later by the existing validators, not by the pool.
- Concurrent `sync` runs on one database: one owner per operation (F05); the others refuse `store-busy`. A killed run leaves its `sync_run` row `running` (not relabelled), which keeps the database unpublished until a later run completes.
- ASSUMED (export fast path): as for sources, an artifact, shard or receipt change moves size or mtime outside the 2 s window; `--verify-artifacts` removes the assumption at the cost reported above.
- ASSUMED: toolchain modules are bound collectively through the toolchain library digest; modules the exporter loaded that are under neither the artifact root nor the toolchain library fail the job (`env-module-unresolved`). Imported project modules are bound by digest in the job's environment digest, not authenticated in the receipt (`environment_authenticated` stays the receipt's own claim).
- ASSUMED (input fence): a rebuild of an artifact during an export moves its mtime past the export start minus 2 s. A rewrite that restores an older mtime during the export, or a change to a toolchain file during the run, is not seen by the fence (toolchain files are bound once per run). The exporter reports loaded module names, not their digests, so the fence binds by time plus the pre-job identity, not by what the exporter hashed.
- A rebuild less than 2 s before a job starts fails that job (`artifact-changed-during-export`); the next run retries it automatically.
- The lock is advisory: a tool that ignores `<db>.owner.lock` can still write the database.

## Unsupported or deferred (OPEN)

- Parallel JSONL parsing inside `aleph-ir ingest` feeding the single writer: not built. `ingest` is still one reader and one writer per call; `export-pool` parallelises the export processes and produces one shard per module, which `ingest` reads serially (CHECKED working, not parallel).
- The Python orchestration (`production_run.py`, `production_state.py`, `worker.py`, `inventory_store.py`) is unchanged and not yet a client of `sync` / `export-pool`; retiring the duplicates is coordinated with TARGET 006.
- `sync` reads every `.olean`/binary file under the root the same way Python does (non-Lean files are scanned for side imports). Under `fm/lean` there are no build outputs, so this costs nothing here; a root containing `.lake/` would hash it.
- F10: closure recomputation is in-memory O(N + E) per run (4.9 s at 223k files); only source reads and row writes are incremental (stated in `incremental_scope`).
- `export-pool` does not build `.olean`s (`lake build` stays the caller's step) and does not call `aleph-ir account`; no ledger is produced in this phase.
- Windows: not run live. Paths are joined with `/` and the stand-in exporter tests are POSIX-only (`#![cfg(unix)]`).
- 100k-file timing at cold cache with the repaired memory profile: the cold 45 s run predates the memory repair; the warm 13.5 s run is after it.

## CI on PR #1848 (CHECKED)

`Route (changed files)` fails at its plan step: `python -m anomalon.omega_engine.operations.use_cases.cicd.pr_fast_gate` -> `ModuleNotFoundError: No module named 'anomalon'`. `Development CI` is its rollup. Both are red on the Phase 04 head `51d9cb87` that merged as `55e2e316`; this PR does not touch `.github/` or that module. The Vercel preview fails on main too. No CI failure is introduced by this PR; the CI never reaches the Rust or Python tests, so the local runs above are the evidence.

## Baseline failures (unchanged, CHECKED)

`test_digests_match_raw_files`, `test_astra_documents_and_baseline`, `test_second_wave_is_bounded_and_targeted`, `test_six_assignments_three_families` (aleph_ir_006 custody), `test_dv_r08_coda_consolidation_lean_targets_verified`, `test_toolchain_mismatch_flagged_not_promoted` (fixture never committed), import errors `test_rust_engine_parity`, `test_store_compat_and_recovery`.

## Files

Rust (`src/alephir`): `Cargo.toml`/`Cargo.lock` (`rayon`), `src/domain/import_header.rs` (new), `src/infrastructure/source_scan.rs` (new), `src/infrastructure/sync_store.rs` (new), `src/infrastructure/export_runner.rs` (new), `src/application/sync_op.rs` (new), `src/application/export_pool_op.rs` (new), `src/infrastructure/sqlite_ffi.rs` (repair f), `src/infrastructure/owner_lock.rs` (corrective pass, new; `resolve_db_path` in the second review), `src/bin/aleph_ir.rs` (`sync`, `export-pool`, inventory envelope), module lists, tests `r8_phase05_import_header.rs`, `r9_phase05_sync.rs`, `r10_phase05_export_pool.rs` (new), `m1_cli_contract.rs`, `inventory_parity.py`.

Python (`omega_engine/alephir`): `tests/test_phase05_rust_corpus.py` (new), `tests/fixtures/import_header_v3/cases.json` (new). No production Python changed.

## Phase 06 handoff

- `aleph-ir sync` + `aleph-ir export-pool` are the Rust path for discovery and export. Phase 06 can retire the Python duplicates (`Inventory.scan`, `worker.py`, the `run_state.json` loop) by calling them, keeping `test_phase05_rust_corpus.py` as the parity guard until the Python reference is removed.
- The shared cases file `tests/fixtures/import_header_v3/cases.json` must stay green in both languages; bump `import-parser/v3` in both on any grammar change.
- `inventory` now speaks the envelope; any new consumer must read `payload`.
- Windows live run and the POSIX-only stand-in exporter tests are still owed (TARGET 006). The lock uses `File::try_lock` (portable), process-group kill is Unix-only (`kill_tree` falls back to killing the child).
- Readiness: F01-F09 and the four second-review findings closed with controls; F10 stated. Parallel JSONL ingestion and Windows remain OPEN. Phase 06 can start once this PR merges.
- No claim of Lean reconstruction, mathematical equivalence, verified consolidation or corpus-wide compression is made.
