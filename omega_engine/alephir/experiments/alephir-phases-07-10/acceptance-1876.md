# AlephIR · Final acceptance review of PR 1876 against this audit

AuthorityEffect: None.

| Item | Value |
|---|---|
| Audit (this PR) | #1872, head `05dd54a2f75272b4a3ab0f1741d3577e9a88f516` (unchanged at retrieval) |
| Repair | #1876, head `9229a5eccc34f93a96bc5459604a0c4face7811e` (unchanged at retrieval, 6 commits, 33 files) |
| Repair base | `f95975bb82` (merge-base with main); origin/main was `c4042e57f4` at retrieval |
| Reviewer | Claude, standing in for Codex at Jeremy's request (2026-12-30). Independent of the thread that wrote #1876; separate worktrees, #1876's branch not touched |
| Toolchain | Lean 4.35.0 (`eb6cafb7`), rustc/cargo 1.100.1, Python 3.13.18, Linux x86-64, 4 CPUs. Not the audit's Rust 1.97 / Python 3.13.5 |
| Witnesses | Original `reproduction.zip` (sha256 `d1265c7f…`, `repro/check_release.py` sha256 `0a065d54…`), unmodified. #1876's own controls were not used as witnesses |
| New probes | `acceptance-1876-evidence.zip` (406,144 bytes, sha256 `fa820750053bf3680eaa9feaf4c181a617c2e66acd4a7bfa1b5bbf67c2b10fb1`) → `acceptance.py` (F1 positive path, F10–F17), observations and every command's stdout/stderr |

> **Follow-up, 2026-12-30.** F10 is repaired in #1876 at `924594501e4041d2e44e0cbd5ba4bbc7a0b98280` by the correction named in §6, and the F17 verifier failures are now controls in the repository. On `9229a5ec` the F10 controls failed; on the new head they pass. Three more defects were found and repaired there: rows lost when two ingests overlap and one dies, a trim copy that descended into its own output folder, and a timeout that could kill every process of the user (also on main). Full suites on the new head: Rust all targets pass, Python 824 passed, 6 skipped, 1 xfailed. Details: `ALEPHIR_REVIEW_1872_RECEIPT.md`. This follow-up was written by the author of the F10 repair, so it is not an independent review of it. F11b and F15 stay open. The text below is the review of `9229a5ec` as written.

## Decision

**PR 1876: MERGE after one small correction (F10).** All nine findings close on the original witnesses, the suites are green, and no capability is weaker than on main. One P0 obligation fails: a genuine successful verifier response captured for one build is accepted for a different build whose pair is not equal (independent `rfl` exits 1). The fix is small and named below. If Jeremy prefers to merge first, merging as-is is safe provided **Verified deduplication stays HOLD** until the F10 correction lands; main is strictly worse on the same path.

Close audit findings F1–F9 when #1876 merges. Keep this PR open as the record until then.

## 1 · F1–F9 closure ledger (original witnesses)

Command for both columns: `python bundle/repro/check_release.py --tree <tree> --lean-bin /opt/lean-4.35.0-linux/bin --engine <aleph-ir release> --work <dir>`.
Base: tree `f95975bb`, engine sha256 `612296d9…`, exporter `0c04aed9…`, exit 0, 13/13 cases completed.
Repair: tree `9229a5ec`, engine `7b2e6915…`, exporter `0916d7cd…`, blind replay `ef883ee2…`, exit 1: 11/13 cases completed; `stale_build` and `archive_boundary` raised `FileNotFoundError` because the witness script reads an `audit.json` / output file that the repair now refuses to produce. Both are the repaired behaviour, read from the command logs.

| F | Original witness | Failure, reproduced on base | Repaired behaviour (9229a5ec) | General or fixture | Disposition |
|---|---|---|---|---|---|
| F1 | `dedup_drift` | wrong build → `replay-verified` | no `--exporter`: `refused:replay-binding-unavailable` for both. With `--exporter` (probe `f1_with_exporter`): B records + A build → `mismatch`, 0 promoted; A records + B build → `mismatch`; B on B → bound, verifier ran, not promoted (unequal); A on A → bound, `replay-verified`, 1 promoted | General: closure bound declaration by declaration, shards pinned and re-hashed | **CLOSED** (request/result binding is F10, below) |
| F2 | `replay_drift` | revised upstream exit 0 `blind-replay-verified` | exit 2 `refused`, `upstream-artifact-mismatch` (Upstream olean `33e03b48…` vs oracle `d7f203a5…`); original still verified; no-oracle exit 3 | General for non-toolchain shards; toolchain bound by githash only (declared open) | **CLOSED** |
| F3 | `interrupted_ingest` | restart audit 2 vs clean 1 | restart 1, clean 1. The killed row stays in the table with `pending_generation` set and is invisible to every reader | General for interruption; see F11 for updates | **CLOSED** |
| F4 | `db_wal_receipt` | counts [2,1] under one digest `1e4b22a8…` | counts [2,1] under `sqlite-snapshot` digests `6496f35a…` / `9088114d…` (main file digest unchanged) | General (VACUUM INTO in one read) | **CLOSED** |
| F5 | `trim_rebuild` | `certified [trimY,trimZ]`; clean build 1, client 1 | `refused:rebuild-failed`, nothing offered (rebuild exit 1 in a fresh copy) | Internal elaboration general; downstream clients see F14 | **CLOSED** |
| F6 | `stale_build` | every stale run accepted, exported 0 | `refused build-not-current` (Lake: `DayTop.Core` out of date) | Fixture plus F13 probes | **CLOSED** |
| F7a | `census_partial` | `auditUses` missing from flags | `auditUses` flagged with `auditP, auditWitness`, reported incomplete | General (known edges followed as lower bound) | **CLOSED** |
| F7b | `normalization` | asym pair split | asym pair merged; JSONL/SQLite parity true; 57-statement level family 8 groups, 45 pairs, Lean oracle exit 0 | Bounded: canonical up to 6 parameters (F16 shows the 7-parameter miss) | **CLOSED** (bounded claim) |
| F8 | `archive_boundary` | `reconstructed_exactly` 2; damaged rc 11, old output left | twin counted `cross_split_twins: 1`, loose literal `invalid_statements: 1`, archive 0 entries; damaged rc 11 and the output removed | Exact-statement twins only; see F15 | **CLOSED** for the witness; split independence **PARTIALLY CLOSED** (F15) |
| F9 | source | text claimed kernel-checked rules | module doc and `non_claims` say rule-candidates, search authority only; no promotion path from unions found | Source review | **CLOSED** |

Unchanged cases on both trees: `graph_reference` equal, 10 witness paths; `daily_continuity` repaired shard/receipt, concurrent instance refused `store-busy`, final roster equals clean rebuild; `local_lake_package` refused `artifact-changed-during-export` on base and repair alike (external Lake dependency, see F13).

## 2 · F10–F17 acceptance ledger

All with `python acceptance.py --tree <repair> --lean-bin … --engine <repair aleph-ir> [--base-engine <base aleph-ir>] --work … <case>`; observations in the evidence zip.

| F | Test | Result | Disposition |
|---|---|---|---|
| F10 request identity | Genuine audit of build A (pair equal) promotes. Its untouched `rows.json` is then returned by a stand-in verifier to an audit of build B (pair unequal; `lean … example : pairLeft = pairRight := rfl` exits 1). The request bytes for A and B are identical (`[{left, right, 0, 0}]`) | B: binding `bound`, replay `ran`, **cluster `replay-verified`, promoted 1**. `judge_rows` matches rows by `(left, right)` only; the row's `env_digest`/`toolchain` are not compared with the binding manifest; the request carries no generation, manifest, policy or nonce | **OPEN · P0 blocker for verified deduplication** |
| F11 generations | (a) v1 published, v2 interrupted after the changed `genVal` row commits; (b) restart with full v2; (c) identical-input restart; (d) two publishers at once; readers during the open generation | (a) visible = clean v1; Rust audit/normal-forms/axiom-census/query and Python `query_declarations` all saw 3 published rows, not the pending one. (b) restart accepted but visible has **both** `genVal` (value 0 and 1); clean v2 has one. Same on base `f95975bb` with no interruption: JSONL re-ingest never supersedes a changed declaration. (c) equals clean. (d) both accepted, serialized (generations 1, 2 published) | Generation isolation **CLOSED**; update/supersession **OPEN, pre-existing**, not caused by #1876 |
| F11 readers | Every Rust and Python `declaration` reader inspected | Rust: all active-row queries carry `pending_generation IS NULL`. Python without the filter: `worker.current_declaration` view, `pg_dag_bridge` checked-edge join, `reconstruction` known-construction query. Not reachable today (a published row never returns to pending: `adopt_pending` only touches rows already pending) | Defence-in-depth debt |
| F12 v4 compatibility | Base engine writes a v4 DB; repair runs ingest/audit/normal-forms on it | All refuse `incompatible-schema-version`, file sha256 unchanged. Rebuild procedure below: roster equal to the v4 roster and to a clean v5 ingest, integrity ok, no FK errors, v4 file unchanged | **CLOSED** with the documented procedure |
| F13 freshness | Same-length edit with preserved mtime; changed `leanOptions`; deleted `.trace`; swapped `Core.olean` with trace kept; `lean-toolchain` text changed; two-hop change (witness F6); external Lake package | Refused `build-not-current` for the first three and the two-hop case. Swapped olean: `lake build --no-build` **exits 0**; the audit still refuses, through the exporter's `artifact-changed-during-export`, not through Lake. `lean-toolchain` text change: Lake 0, audit accepted (the compiler actually used is unchanged). External package: refused (pre-existing) | **PARTIALLY CLOSED**: Lake's check alone does not give the freshness claim; the combination fails closed on every probe. External packages unsupported |
| F14 trim | Original internal-elaboration witness; new fixture whose internal rebuild passes but a client uses the removed names | Witness: `refused:rebuild-failed`. New: `rebuild-verified-scoped`, `public_interface.status = breaking`, `external_clients_checked: false`; independent pruned build 0, client before 0, **client after 1**. The only interface statuses in source are `breaking` and `unchanged`; no path writes a safe-deletion status | **CLOSED** (restricted, explicitly breaking operation) |
| F15 split | Twins across splits: exact, universe-renamed, universe-permuted (`max a b` vs `max b a`), binder-renamed, alpha-family; generated structure family | Excluded: exact, universe-renamed, binder-renamed, alpha (5 twins). **Not excluded:** universe-permuted twin (key is the raw tree, not L2a) and all 13 `HeldPt.*` generated declarations against `TrainPt.*`. Compression reported separately: held-out 15 statements, schema archive 1,000 vs DAG 988 zstd-19 bytes | **PARTIALLY CLOSED** (leakage) |
| F16 cost | `normal-forms --jsonl` on 26,929 real Init records (Lean 4.35 toolchain) | Level params: 0:13,576, 1:7,962, 2:3,767, 3:1,280, 4:301, 5:40, 6:3, >6:0. Time base 20.6/20.4 s, repair 46.3/41.6 s (≈2.1×). L2a clusters 1,289 both, none gained or lost; L2b 248 both. No cache (each permutation renormalized). Discontinuity: asym pair merged at 6 parameters, missed at 7 | **MEASURED**. No optimization justified now |
| F17 verifier failures | Real exporter binding, then a stand-in verifier that crashes, writes malformed JSON, a non-list, an empty list, duplicate rows, swapped left/right, no file, wrong universe counts, or hangs (`--verify-timeout-s 8`) | Binding `bound` in every case; promoted 0 in every case; statuses `unavailable: …` or `ran` with no promotion | **CLOSED as probes**; not yet in the repository's controls |

### F12 · verified rebuild from a v4 corpus (tested)

1. Leave the v4 file in place; open it read-only: `sqlite3 "file:old.sqlite?mode=ro"`.
2. Dump `SELECT record_json FROM declaration WHERE stale=0 AND superseded_by IS NULL ORDER BY id` to JSONL.
3. `aleph-ir ingest --db new.sqlite --input dump.jsonl`.
4. Compare the rosters `(module, name, kind, exact_key, type_key)` of both files (published rows only in v5), then `PRAGMA integrity_check` and `PRAGMA foreign_key_check` on the new file.
5. Only after the comparison passes, switch readers to the new file; keep the v4 file and its shards until then.

Scope: declarations and their records. v4 evidence tables (checked edges, law candidates, reconstruction attempts) are not carried over and must be re-derived.

## 3 · Source review coverage (33 files)

| Area | Files | Finding |
|---|---|---|
| Audit authority | `audit_op.rs`, `domain/audit.rs`, `bin/aleph_ir.rs`, `export_runner.rs` | Binding path read end to end: only bound pairs reach the verifier, unbound verdicts are forced to `not-replayed`, shards re-hashed after replay, F4 snapshot read path, F5 rebuild in a fresh copy, F6 olean digest plus Lake check. Gap: rows bound by name only (F10). `extra_imports` modules are sent to the verifier but not re-exported or pinned by the binding (they cannot change the bound declarations, but they are outside the manifest) |
| Storage | `store.rs`, `corpus_ops.rs`, `index_schema.py`, and the readers in `corpus.py`, `corpus_shards.py`, `index_builds.py`, `pg_dag_bridge.py`, `reconstruction.py`, `retrieval_eval.py`, `worker.py` | Generation open/publish in single transactions; publish checks the generation is still open. Orphan pending rows and `open` generations are never reclaimed (growth, not leakage). Python `ingest_records` writes rows already published inside one transaction, outside the generation protocol |
| Normalization, census, schemas | `normalize.rs`, `axiom_census.rs`, `schema_mine_op.rs`, `egraph.rs` | As in the ledger. `axiom_status` now reports `incomplete` ahead of `nonstandard` while still listing the axioms |
| Lean | `BlindReplay.lean`, `ExportIR.lean`, `Sha256.lean`, `lakefile.toml` | Oracle v2 manifest checked before any kernel work; replay ⊆ oracle closure; SHA-256 duplicated byte-for-byte and guarded by a test |
| Tests | 7 Rust/Python test files changed, 1 control file added | Changes match the receipt; the F1 change removed the Rust path to failing verifiers (F17) |
| Authority promotion | all of the above | No subprocess exit, matching hash, valid JSON or committed transaction promotes on its own, **except** a verifier row whose names match (F10) |

## 4 · Regression and release evidence

| Command | Exit | Result |
|---|---|---|
| `lake -Kjobs=2 build aleph-export-ir aleph-blind-replay AlephIR aleph-demand-check` (repair) | 0 | 30 jobs |
| `lake build 'Aleph.«0.0.0.0.1.Mark»'` (repair) | 0 | built |
| `cargo build --release --bin aleph-ir` (repair, base) | 0, 0 | |
| `cargo test -j 2 --no-fail-fast` (src/alephir, repair) | 0 | lib 123 passed; 14 integration targets, 95 passed; 0 failed |
| `pytest -q -ra tests` (omega_engine/alephir, `ALEPH_IR_BIN` = repair release) | 0 | 818 passed, 7 skipped, 1 xfailed, 363 subtests (333 s) |
| `pytest tests/test_review_1872_controls.py tests/test_phase10_blind_replay.py tests/test_phase08_audit_live.py` | 0 | 49 passed |
| CI on `9229a5ec` | — | `Route (changed files)` and `Development CI` fail on the tree-wide Aleph `#print axioms` / `autoImplicit` boundary check over files #1876 does not touch; `release-verification.yml` fails on main as well; Vercel fails on main. Every AlephIR test lane was skipped. CI gives no evidence for or against #1876 |
| External Lake project | — | Audit of an app with a path `require` refused (pre-existing) |
| Mathlib, Windows, HADR, restore of SQLite with shards and receipts | — | **OPEN, not executed** |

Passing unit and integration tests do not establish 99.99% reliability.

## 5 · Database and architecture (separate from F1–F9)

| Check | Result on a v5 database | Class |
|---|---|---|
| `module_build_id → module` | `declaration.module='Other'` with a build for `Model` accepted | Deferred debt; required before authoritative release |
| Expression children | `expr_node.child_ids_json='[999999]'` accepted, FK check clean | Deferred debt; required before authoritative release |
| `pending_generation` FK | dangling generation refused | Holds |
| Published-generation consistency | holds for interruption; fails for changed-declaration re-ingest (F11b, pre-existing) | Blocker for verified training data and for T11 |
| Snapshot identity | `sqlite-snapshot` digest per audit | Holds |
| Restore of SQLite + shards + receipts | not executed | OPEN |
| Python DDD / Clean Architecture / typed Result boundaries | source-only: readers are raw SQL in infrastructure; refusals are typed in Rust; the Python readers return rows, not typed refusals | Deferred debt |

No storage rewrite is requested.

## 6 · Remaining release blockers

1. **F10 (P0, blocks Verified deduplication).** Smallest correction, inside #1876:
   - `audit_op.rs`: for each candidate sent, compute `request_id = sha256(canonical JSON {run nonce (128-bit random), binding.manifest_sha256, input digests, left, right, left/right universe counts, axiom policy, sha256 of verify_replay.py})` and write it into `candidates.json`; list the ids in `audit.json` (already covered by the receipt).
   - `verify_replay.py`: copy `request_id` from each candidate into its row unchanged.
   - `domain/audit.rs::judge_rows`: promote only when `row.request_id == candidate.request_id`; otherwise `reason = "row not bound to this request"`.
   - Controls in `test_review_1872_controls.py`: port this review's F10 probe (genuine row from another build, and a genuine row from an earlier run of the same build) and the F17 stand-in verifiers (crash, malformed, timeout, wrong request). All must promote 0.
2. **F11b (pre-existing, blocks Verified training data and T11).** JSONL re-ingest of a changed declaration leaves both versions active. Not required for merging #1876.
3. **F15 (blocks Verified training data).** Use the L2a key for the twin test and group generated declarations by family. Not required for merging #1876.

Not blocking (Jeremy's §3): canonical labeling above 6 parameters; external clients for trim; Windows; Mathlib scale; HADR and shard restore; 99.99%; full toolchain hashing; JSONL export-time manifests (unbound JSONL already promotes nothing).

## 7 · Release decisions per capability

| Capability | Decision |
|---|---|
| Lean declaration inventory | LIMITED GO |
| Mathematical search | LIMITED GO |
| Duplicate candidate discovery | LIMITED GO |
| Axiom contamination triage | LIMITED GO (positive evidence; `incomplete` stays open) |
| Experimental statement compression | LIMITED GO (no storage advantage shown) |
| Verified mathematical deduplication | **HOLD until F10**; GO for controlled trial after it |
| Blind statement reconstruction | GO for controlled trial (F2 closed; toolchain by githash) |
| Source trim | Restricted, explicitly breaking candidates only; automatic deletion HOLD |
| Independent proof recovery from the archive | NOT ESTABLISHED |
| Verified training-data production | HOLD (F11b, F15) |
| Automatic rule acquisition | HOLD (search authority only) |
| Production disaster recovery | OPEN |
| 99.99% reliability | UNESTABLISHED |

## 8 · Recommended next step after merge: controlled trial T01–T12

Freeze Phases 01–10 and run one trial on the existing corpus, each step leaving a reusable artifact:

| Trial | Capability | Depends on |
|---|---|---|
| T01 | Clean database creation, schema v5 | — |
| T02 | Real Lean corpus ingestion | — |
| T03 | Interrupted ingestion and restart | — |
| T04 | Exact duplicate discovery | — |
| T05 | Normalized equivalence candidates | — |
| T06 | Kernel-backed equivalence verification | F10 correction |
| T07 | Transitive axiom contamination census | — |
| T08 | Schema discovery and compression | — |
| T09 | Blind statement reconstruction | — |
| T10 | Independent proof replay | — |
| T11 | Incremental ingestion after source modification | F11b |
| T12 | End-to-end resource and compression accounting | — |
