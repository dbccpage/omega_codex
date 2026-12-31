# AlephIR review 1872: repair receipt

AuthorityEffect: None.

Review: PR 1872 (`reviews/alephir-phases-07-10/audit.md`, `reproduction.zip`
on branch `codex/alephir-phase-07-10-review`), covering the ten merged
phases (PRs 1827, 1833, 1843, 1846, 1848, 1863, 1865, 1866, 1867, 1868).
Branch: `claude/project-thread-w31xfz`, from `main` at `f95975bb82`.

Method, for each finding: reproduce it with the reviewer's witness, write a
control test from that witness that fails on `f95975bb82`, then repair until
the control passes. The controls are
`omega_engine/alephir/tests/test_review_1872_controls.py` (17 controls
from the witnesses, plus one guard added during the repair, below).

Toolchain: Lean 4.35.0 (`eb6cafb7`), rustc 1.100.1, Python 3.13.18, Linux
x86_64 (cloud container). Mathlib and Windows were not used.

## Reproduction on main

`python3 check_release.py` from the reviewer's archive, against the
`f95975bb82` release binary and Lean tools, reproduced all nine findings
(F2 revised replay still verified; F1 wrong build replay-verified; F5 trim
certified `[trimY, trimZ]` while the clean build and the client broke; F7a
`auditUses` missing from the flags; F4 counts `[2,1]` under one SHA; F3
restart 2 vs clean 1; F6 every stale run accepted; F8 `reconstructed_exactly`
2, trailing-byte rc 11 with the old output left; F7b asym pair not merged).

Controls on main: `pytest tests/test_review_1872_controls.py`, exit 1,
**16 failed, 1 passed** (the passing one is F1 "no exporter promotes
nothing", which main also satisfied because it never asked for a binding).

Controls on this branch: same command, exit 0, **18 passed** (91 s): the
17 controls plus `F2ShaBlockIsOneText` (see F2 below).

## Findings and repairs

| | Finding | Repair | Control |
|---|---|---|---|
| F1 | Dedup replay was not bound to the exported build | The audit re-exports the candidate modules and their upstream closure with `--hash-all-loaded` and binds each closure by declaration identity (`decl_identity`, `bind_closure`); only bound pairs reach the verifier; artifacts are re-hashed after replay (`changed-during-replay`) | 3 tests |
| F2 | Blind replay accepted a changed upstream | Oracle schema `blind-replay-oracle/v2` carries an artifact manifest (toolchain, every loaded module, SHA-256); replay checks it before any kernel work (`toolchain-mismatch`, `import-outside-oracle-closure`, `upstream-artifact-mismatch`, `oracle-module-mismatch`). SHA-256 for BlindReplay lives in `AlephIR/Sha256.lean`; `ExportIR.lean` keeps a byte-identical copy so it stays one self-contained file for `lean --run` | 5 tests + 1 guard |
| F3 | An interrupted ingest was published and a restart double-counted | Schema v5: `ingest_generation` table; rows carry `pending_generation` until the run publishes in one transaction; every Rust and Python reader filters unpublished rows (the Python `index_schema` is the same shared v5 schema); budget stops report `counted_as: committed-unpublished`; v4 databases are refused, not migrated in place | 1 test |
| F4 | A DB receipt hashed the file, not the logical snapshot (WAL) | DB audits read a `VACUUM INTO` snapshot taken in one read transaction; the receipt binds that copy (`sqlite-snapshot`) | 1 test |
| F5 | Trim "certified" removals that broke the clean build and a client | No certificate: dependency facts give `scoped-candidates`; in project mode the project is copied without `.lake/build`, every candidate's source range (new exporter field `decl_range`) removed, and `lake build` run; only exit 0 gives `rebuild-verified-scoped`, with `public_interface.status = breaking`; anything else is `refused:rebuild-failed` / `rebuild-unavailable` | 2 tests |
| F6 | Stale `.olean` files passed as the current corpus | Project audits require each `.olean` SHA to match the sync row and `lake build --no-build` to exit 0 (exit 3 gives `build-not-current`) | 1 test |
| F7a | A partial record lost the taint it was known to carry | Census follows the edges a partial record lists (lower bound) and reports it `incomplete` with the found non-standard axioms | 1 test |
| F7b | A universe permutation inside `max` split an L2a class | Canonical labeling: up to 6 universe parameters every relabelling is tried and the least canonical form kept (`l2a-v2`); above 6 the old bounded iteration remains | 1 test |
| F8 | Held-out twins counted as held-out; ill-scoped statements counted as reconstructed; a failed decode left an old output | `cross_split_twins` reported and excluded; ill-scoped statements counted but never archived or counted as reconstructed; `archive-statements` removes the output on failure and writes by rename; mining archives written by rename | 1 test |
| F9 | E-graph text said rules are kernel-checked theorems | Module doc and non-claims say rule-candidates and search authority only | 1 test |

## Checks run on this branch

| Command | Exit | Result |
|---|---|---|
| `pytest tests/test_review_1872_controls.py` (omega_engine/alephir) | 0 | 18 passed |
| `cargo test --lib -j 2` (src/alephir) | 0 | 123 passed |
| `cargo test -j 2 --test <t>` for each of the 14 targets, one at a time | 0 | all pass (r6 11, r7 11, r9 10, r10 25, r12 4, r13 5, r14 6, others 2 to 5) |
| `pytest tests/test_phase08_audit_live.py` | 0 | 8 passed |
| `lake build aleph-export-ir aleph-blind-replay AlephIR aleph-demand-check 'Aleph.«0.0.0.0.1.Mark»'` (fm/lean) | 0 | built |
| `pytest tests` (omega_engine/alephir, full suite) | 0 | 796 passed, 29 skipped, 1 xfailed |
| `pytest tests/test_phase10_blind_replay.py` (after the Mark build) | 0 | 23 passed |

## Existing tests changed, and why

- `r6_phase03_storage` (2 tests): budget-stopped rows are now durable but
  unpublished (F3); the tests count pending rows and check that readers see 0.
- `r12_phase07_normalization` (1): an incomplete closure reaching a
  non-standard axiom is `incomplete`, still flagged (F7a).
- `r13_phase08_audit` (2): a caller export without `--exporter` cannot be
  bound, so a fake verifier is never reached (F1). The attribute and
  dependency gate is still exercised with a real binding by
  `test_phase08_audit_live.py`. **Coverage lost:** the Rust tests no longer
  drive a crashing or malformed verifier through the audit; that path is
  reached only with a working exporter.
- `r14_phase09_schemas` (2): twins and ill-scoped statements are counted, not
  archived (F8).
- `test_phase08_audit_live.py`: trim status `rebuild-verified-scoped`.
- Two lib tests, `test_dual_vertical_v1.py`, `test_ir003_index.py`,
  `test_remediation_slice_a.py`, `test_store_compat_and_recovery.py`: schema
  version 5 (F3).

## Open, not claimed

- The toolchain is bound by `lean --print-libdir` and its githash only, not
  by hashing every toolchain `.olean`.
- JSONL corpora carry no export-time artifact manifest; F1 binding re-exports
  from the current build and refuses when no exporter is given.
- F5 checks the project's own build only; clients outside the project are
  not checked (the removal is reported as breaking).
- L2a is a canonical labeling only up to 6 universe parameters.
- Restore of shards and blobs, HADR, Mathlib-scale runs and Windows were not
  tested. The 99.99% target is not established.
- Committed results JSON under `experiments/schema_mining/results` still
  carries the old "kernel-checked" sentence; those files are historical run
  outputs and were not rewritten.

## Follow-up before merge (2026-12-30)

The acceptance review of this branch
(`reviews/alephir-phases-07-10/acceptance-1876.md`, PR 1872) left F10 open.
F10 is repaired here, with three further defects found while doing it.

| Defect | Seen on `9229a5ec` | Repair | Control |
|---|---|---|---|
| F10: a genuine verifier row from another build or an earlier run was accepted | unequal pair promoted | Each candidate carries a request id: SHA-256 over a 128-bit random nonce, binding manifest, input digests, imports, axiom policy, `verify_replay.py` digest, and the pair with its universe counts. The verifier copies it; `judge_rows` refuses any other id. The parts are in `audit.json` (`replay.request`), the ids in `replay/candidates.json` | `F10VerifierRowBoundToRequest`, 2 lib tests |
| Overlapping ingests: a row moved to a second run that died stayed unpublished although the first run completed | 1 declaration visible, 2 ingested | `publish_generation` publishes every row its run wrote or adopted | `test_completed_run_publishes_rows_another_run_claimed` |
| Trim with a relative `--out` inside the project copied the output folder into itself | `refused:rebuild-unavailable` after deep nesting | Paths are resolved before the copy | `test_relative_output_inside_the_project` |
| A timeout ran `kill -KILL -<pid>`; procps-ng 4.0.4 reads a pid starting with 1 as -1 and kills every process of the user (also on main) | reproduced in a PID namespace: an unrelated process died | `kill -KILL -- -<pid>` | lib test on the arguments |

The request id binds a row to its request. It does not authenticate the
verifier: a program that reads the candidates can still write a false row.

The coverage lost in `r13_phase08_audit` is restored in Python: crash,
malformed, not a list, empty, duplicate, swapped, wrong universes, no id, no
output and timeout all promote nothing behind a real binding.

| Command | Exit | Result |
|---|---|---|
| New controls (5) with the `9229a5ec` binary | 1 | 5 failed |
| `cargo test --lib` | 0 | 125 passed |
| `cargo test` for the other targets | 0 | all pass (14 integration targets) |
| `pytest tests -n 4 --dist loadscope` (omega_engine/alephir, release binary) | 0 | 824 passed, 6 skipped, 1 xfailed |

Toolchain: Lean 4.35.0, cargo 1.100.1, Python 3.13.18, Linux x86_64.
Still open: F11b (re-ingest of a changed declaration keeps both versions) and
F15 (some cross-split twins are not excluded). Verified training data stays on
hold for both.

Merged with `main` at `939ad22498` (memory cap, #1893). Conflicts resolved so
that both hold: a refused or failed `archive-statements` read clears `--out`,
and the replay-binding exporter runs under the child memory cap. The
`lake build` of a trim check is not capped. On the merged tree: `cargo test`
all targets exit 0 (lib 130); `pytest tests -n 3 --dist loadscope` exit 0, 830
passed, 6 skipped, 1 xfailed.
