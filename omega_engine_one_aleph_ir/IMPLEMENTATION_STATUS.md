# Implementation status — MUSE-IR-001 + MUSE-IR-002 remediation

## Final PR review repair — 2026-12-13

Structural identity now compares exported type/body trees and universe
counts, independently of the caller hint. Index schema v4 retains
different axiom audits as separate evidence and excludes superseded
rows from current queries or deduplication returns. Pre-v4 databases
are refused and must be recreated and re-ingested.

The review reproduced four regression failures before repairing them.
Validation uses Lean 4.35.0 and the full Python suite. Missing pilot
artifacts remain explicitly skipped, without a fresh strict-pilot claim.
See the final review entry in REMEDIATION_LOG.md for results and CI scope.

MUSE-IR-002 (PR #1273 review, REQUEST CHANGES): all P0/P1 findings
verified against code, then fixed — none refuted. Persistent DAG
identity (recursive content keys, immutable), verification edge
contracts (kernel-checked-statement ≠ promoted edge), inventory
resume key + two-pass closure, index schema v2 environment-qualified
identities + stale propagation, env digest relabelled partial replay
fingerprint (provenance-binding prohibited), shared versioned schemas
+ end-to-end integration test, strict raw-byte regression with pinned
manifest. Suite: 133 tests OK; strict regression 27/27. Detail:
REMEDIATION_LOG.md. CI failures appear unrelated (missing TS/Rust
paths) but base equivalence unestablished — not claimed.

AuthorityEffect: None. Lean 4.35.0 throughout (toolchain-upgraded vs
Astra's 4.33.0 pilot; 4.33.0 not used). Python 3.12 stdlib only.

## Pilot reproduction (39 files)

Sources fetched from dbccpage/omega_codex; 38/39 Git blobs match pin
`0b2f2e20…`. One drift: `Aleph/1.1.0.0.198.FiniteDistinction.lean`
(`c634a095…`→`8557dd3d…`), fetched bytes used and labelled.
39/39 files compile under 4.35.0 (72 deprecation warnings, 0 errors).

| Measurement | Astra (4.33.0) | Reproduced (4.35.0) |
|---|---:|---:|
| Records | 2,415 | 2,414 |
| Aleph def / theorem | 893 / 1,096 | 888 / 1,100 |
| Math def / theorem | 194 / 232 | 194 / 232 |
| Candidate pairs | 29 | 29, byte-identical `results.tsv` |
| Same-body rfl / diff-body rfl / iff / separated / unresolved | 5/7/1/1/15 | 5/7/1/1/15, byte-identical `adjudicated.tsv` |
| Law hits | 42 (18/15/7/1/1) | 42, byte-identical `laws.tsv` |
| rfl axiom-free | 12/12 | 12/12, byte-identical `checked.log` |
| Bridge probes | — | byte-identical `bridge.log` |

Discrepancies, investigated:
- +4 theorems: fully identified as source drift — 4 additive `Wd2.*`
  theorems in FiniteDistinction; proven by compiling/exporting pinned
  bytes alone (name diff = exactly those 4).
- −5 defs: toolchain effect (4.33→4.35 generated-helper
  emission/visibility), not decl-identified; drift contributes 0 defs,
  38/39 sources byte-pinned, Astra's decl.jsonl not supplied. No effect
  on pairs or laws.
- `verify.py` not run as-is (no `evidence/` tree supplied; hard-asserts
  Astra counts) — replaced by byte diffs + `tests/run_regression.py`
  (19 PASS / 0 FAIL / 0 SKIP with baseline present).

## Slices completed

| Slice | Files | Tests |
|---|---|---:|
| Inventory + IR + index | `lean/ExportIR.lean`, `aleph_ir/{ir,inventory,index}.py` | 13 |
| Detection + laws | `aleph_ir/detect.py` (~1,490 lines) | 34 |
| Verification + obstruction + refinement | `aleph_ir/{verify,obstruction,refine}.py` | 26 |
| Evaluation + adversarial | `aleph_ir/evaluate.py`, 9 fixtures | 15 |
| **Total** | | **88 OK, exit 0 (12.5 s)** |

Integration measurements on the reproduced pilot (coordinator-run):
- `ExportIR.lean` over 39 pilot `.olean`s: exit 0, 2.6 s, 2,569 records
  (theorem 1,332, def 1,082, ctor 75, recursor 40, inductive 40) —
  superset of pilot visibility filter, kinds beyond def/theorem included.
- Index ingest: 2,569/2,569 inserted, 6.4 s, DB 17 MB.
- Detector `--mode cross` on pilot decl.jsonl: 41.5 s, **29 candidate
  pairs (exact pilot match)**, 124 law hits. All 42 pilot hits recovered
  (0 missing); extras are the two extensions beyond pilot shapes:
  reconstruction `d (N x) = q x` (+63 over round-trip 15) and
  certificate_validation (+19, no pilot role). 110 joined profiles,
  3,151 subterm pairs, `incomplete=false`.

## Evaluation (pilot, ground truth = adjudicated.tsv)

| method | cand/query | hits@10 | missed | false prom. | unresolved |
|---|---:|---:|---:|---:|---:|
| name-search | 8.286 | 12 | 1 | 2 | 13 |
| normalized-tree | 0.333 | 5 | 8 | 0 | 15 |
| typed-law | 0.190 | 1 | 12 | 1 | 14 |
| lean-replay | 1.381 | 13 | 0 | 0 | 12 |

Body-tree matching finds only the 5 same-body bridges (pilot's 7-of-12
effect); name search false-promotes; replay promotes nothing from
4.33.0-stamped records against a 4.35.0 check (12 flagged
`toolchain_mismatch_not_promoted`). Synthetic-corpus table in slice report.

## LLR baseline

At the historical IR pilot, `experiments/anomalon/aleph_llr/` had already moved to `fm/aleph_llr/`. The current consolidated location is `omega_engine_one_aleph_ir/llr/` (README, CODEX_FOLLOWUP, five Python harness files, evidence/).
Functionality owners mapped: canonical normalization
(`normalizeColumn`, `structural_iff_decode_normalize`), reconstruction
(`decode`, `boundLLRCheck_reconstructs`), occurrence selection (untyped
`selectOccs`/`restrict*`; typed `OccurrenceSelection` in
`0.8.1.0.6` file not in the 39 — README headline only), append
(`combine*`, `0.8.1.0.7`), composition (`selectOccs_flatten`,
`restrict_flatten`, `incremental_is_batch`), source binding
(`BoundLLR`/`boundLLRCheck*` + receipt hashes). The pilot did not modify LLR. The consolidation of #1283 and #1284 moves the 19 files from
`fm/aleph_llr/` at `cc4b1c4f` into `llr/`. It adds package imports and
`aleph_ir.llr.reference_sweep()`, resolves audit paths against the checkout,
and updates live campaign paths. Historical evidence retains the original
bytes. The reference sweep covers 7,381 row inputs. The integration tests
compare the induced partitions of positions on 121 columns and exercise an append
obstruction. These checks give finite Python evidence only. No Lean
declaration or verification rule changed.

## Failed attempts / limits

- Detector in-bucket pair scoring is quadratic (emission bounded only);
  41.5 s on 2,414 records is dominated by subterm/law passes — profile
  before corpus scale.
- Parameter signatures compare raw de Bruijn indices: conservative join
  refusal, no false merges, some true joins refused.
- `exact-structural` compares freshly exported normalized declarations.
  Caller-supplied verify statements are replayed and checked against
  elaborated contracts; semantic adequacy stays with the owner.
- ExportIR `quot` branch compiles, unexercised. Closure digest resolves
  the complete discovered source tree (`?` for imports outside it).
- Finite-search obstruction claims bounded to their enumeration.

## Unresolved obligations / next executable slice

1. **Corpus inventory dry run**: run inventory over a bounded shard of
   `fm/lean/Aleph` (e.g. 500 files) with batch/resume, measure time and
   status distribution; then extraction from trusted matching artifacts
   only. Missing artifact stays unverified.
2. Detector performance: index rare-subterm scoring to remove quadratic
   in-bucket cost before any >10k-record run.
3. Law-hit adjudication sample: manually verify a sample of the +63
   reconstruction and +19 certificate leads against complete contracts;
   measure lead precision before trusting joined profiles.
4. Hold-out evaluation per spec §4: whole import families held out,
   known-bridge recall; production gate = replayable proof per promoted
   positive edge, replayable separating instance per promoted negative.
5. Typed occurrence-selection owner (`0.8.1.0.6`) fetch + LLR interface
   test against detector profiles.

## MUSE-IR-003 status
Second-review remediation complete in staging: elaborated contract
validation, inventory deletion/batch invalidation, schema-v3 evidence
identity + lifecycle enforcement, evidence levels/recorded-evidence,
adversarial pack tests (test_ir003_*.py), PR #1274 corpus evaluation
(PR1274_EVALUATION.md). Fences: vacuity exact False/Empty only;
partial fingerprint never environment-compatible; pre-v4 DBs refused;
staged FiberDescent import fenced (extracted decls used); CI base
equivalence unestablished.
