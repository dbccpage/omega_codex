# Aleph IR substitution-compression experiment — results

AuthorityEffect: None. Research question only: can a rule learned from
actual substitutions in related declaration bodies reconstruct their
ordered residuals more cheaply than storing the residuals? Nothing in
this folder is a production format, a second pipeline, or a foundation
claim. The candidate loses; the incumbent is retained.

## Verdict (held-out real exports only)

**The candidate does not beat the incumbent. Incumbent retained.**

| held-out (1,258 records) | raw bytes | zlib-9 bytes |
|---|---|---|
| literal (existing owner) | 58,629,765 | 1,109,885 |
| DAG (existing owner) | 4,199,784 | 466,278 |
| DAG + strings (existing owner, best) | **4,028,910** | **462,271** |
| substitution candidate | 58,631,354 | 1,104,371 |

Candidate raw is 14.55× the best baseline raw and 1,589 bytes *worse
than literal*; candidate zlib-9 is 2.39× the best baseline. Per-record
against per-declaration DAG cost the candidate wins on **0** of 1,258
held-out records and loses on all 1,258 (`results/failures.json`).

Why, in the experiment's own numbers: mining on train (309 records,
530 trees) proposed only 22 templates from 6,000 attempted pairs
(refusals: 3,159 unsupported-fragment, 2,745 incompatible-types, 68
unsupported-higher-order) and the greedy pass kept 10 rules; 479 of 530
train trees matched no rule even in-sample. Anti-unification templates
from *pairs* of bodies are rare and shallow in this corpus, while the
DAG baseline exploits the massive exact-subtree repetition inside
families, which substitution rules do not capture. Even on train the
candidate (1,517,289 raw) barely beats literal (1,535,843) and is 3.1×
the DAG+strings baseline (489,474). On the pilot slice with rules
mined on the slice itself: candidate 356,952 vs literal 357,496 vs
DAG+strings 181,819.

Per-family held-out ratios (candidate bytes / DAG bytes, per
declaration): balance_completion 2.65× (best), probabilistic_gluing
8.83×, bounded_loss 11.53×, transition_alphabet 22.40× (worst).

Smallest failure: module `Aleph.«0.3.3.0.0.Passage»`, declaration
`PrimitivePassage.PState` — candidate 539 bytes vs DAG 520 bytes, a
loss of 19 bytes, the smallest delta on any held-out record. (The
smallest candidate archive overall, `PrimitivePassage.PEvent.halt` at
527 vs 486 bytes, loses by 41.)

## Corpus (frozen before mining)

Base commit `5167740bbe1049fcd33866fd06650e0ba16cfd7f` (verified equal
to current origin/main at pin time). Toolchain: Lean 4.35.0
(`Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit
eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`), repo-pinned
exporter `fm/lean/AlephIR/ExportIR.lean`. Records are the production
owner's canonical records (`aleph_ir.production.canon_record`),
exported per module with the production command shapes and validated
against the exporter's own receipts.

- 1,690 records admitted from 15 modules: train 309, held-out 1,258,
  pilot/side 123. Split frozen by dependency closure and family in
  `corpus/split_manifest.json` (sha256
  `9b738059872476531da1f624882f70d308596fe92f9623cda8d6c84339931bbf`)
  before any mining; the driver refuses to run on a digest mismatch.
  Per-record split membership: `corpus/split_names.json`.
- Refusals are recorded in `corpus/corpus_manifest.json`: 15 modules
  dependency-blocked because their closures import modules with no
  source under `fm/lean` (Mathlib-side imports stay outside the Aleph
  core corpus by construction) — including the trunk modules MinusOne
  and Obstruction, so the pilot slice is PreMark/Mark/Relation/Reports.
- One module refused on size: `Aleph.«1.1.0.0.201.LggrVIII»` exported
  successfully but its export is 427,502,918 bytes, over the declared
  64 MiB per-module admission cap in `corpus.py`; status
  `export-too-large`, records not admitted, export retained in scratch
  as evidence. No partial admission, no truncation.
- WSC3 regression fixture: the Fugu WSC3 cube was searched for in the
  tree at base and is **not present**; recorded here as an unavailable
  fixture. Nothing was manufactured to stand in for it, and no WSC2/3
  format was imported.

## Verification ladder ( kept distinct)

- Canonical-record equality, same implementation (Python decoder):
  pilot 123/123, train 309/309, held-out 1,258/1,258, zero field
  mismatches (`results/ledger.json`, `_python_verify` per set).
- Independent implementation: the Rust verifier
  `src/alephir/src/bin/aleph_ir_subst_verify.rs`, written from
  `FORMAT.md` only, decoded all three archives against their
  references: 123/123, 309/309, 1,258/1,258, `ok: true`, exit 0
  (`results/rust_verify.json`). Note: the driver's own `_rust_verify`
  ledger entries read `rust-verifier-not-built` because the driver's
  default verifier path was one directory level too high; the path is
  fixed in `run_experiment.py` and the verification above was run
  directly on the driver's exact output artifacts.
- Env-query re-derivation (pilot slice): ExportIR `--env-query` mode,
  a different code path in a separate Lean process over the compiled
  oleans, re-derived all 123 pilot records; all compared fields match
  (`results/env_query_check.json`). `source_file` differs by exporter
  mode and is reported separately (0 differences observed in the
  compared set beyond that field's exclusion).
- Kernel replay: **not claimed.** `ReconstructIR.lean` is an audit
  harness, not an IR rebuilder; no clean-room kernel rebuild from
  decoded data was performed. The ledger records
  `"kernel_replay": "not-claimed"`.
- Fields the export discards (so no equality claim covers them):
  binder names inside expression trees, `Expr.mdata` payloads,
  metavariable identity.

## Lean bounded core fact

`fm/lean/AlephIR/SubstDemand.lean` (compiled directly with the pinned
Lean 4.35.0, not added to lakefile roots): demand agreement
(`agree_of_factors`, `factors_of_decode`, `code_ne_of_demand_ne`) and
the finite swap family over 2m distinct known rows with at most one
of m disjoint adjacent pairs swapped — multiset factors through a
constant code (`configList_perm`, `multiset_factors_const`), exact
order needs m+1 codes (`exact_order_injective`,
`exact_order_image_card`), single-row identification under the
promise needs m probes worst case (`ProbeTree.depth_ge_of_correct`,
`ProbeTree.probeAll_correct`). The generator (the row list and its
distinctness) is a hypothesis — side information charged separately,
not proved. Axiom audit (`#print axioms`, Lean 4.35.0): the three
demand lemmas depend on no axioms; the swap-family lemmas depend only
on `[propext, Quot.sound]`. No `sorry`/`admit`/added axioms. (Two
choice-dependent core list lemmas were reproved inside the file to
keep Classical.choice out.)

## Costs charged and runtime

All sizes are measured bytes of the canonical serialization; the
candidate's raw figure includes its rule table, dictionaries, escape
tags, order information, exceptions, and the archive envelope, and
the benchmark charges the incremental decoder as
`decoder_source_bytes_incremental` in the ledger (the full
`subst.py` source). Fixed vs amortized: the rule table is a fixed
cost per archive; per-record costs are the encoded trees. Mining:
3.0 s, 10 rules. Benchmark wall time was dominated by baseline
archive construction and verification over the 58 MB held-out set
(held-out encode+bench 476.9 s inside the driver; full driver wall
≈ 80 min on this throttled VM); peak driver RSS 4,905,196 KB. The
Rust verifier checked all 1,690 records in ≈ 10 s total. Corpus
acquisition compiled/exported 15 modules with digest-bound resume;
three earlier corpus runs died to the VM's memory limit on the
427 MB module before the streaming + size-cap design landed — the
refusal above is the surviving record of that module.

## Ownership findings

- `aleph_ir/production.py` pins `TOOLCHAIN = "4.33.0"` while the repo
  pins Lean v4.35.0, so `run_production` would refuse as
  wrong-toolchain at this base. The experiment reused production
  functions as a library with the pinned 4.35.0 and did not edit
  `production.py`; the staleness is reported, not silently fixed.
- Owners reused, none forked: `production.canon_record` /
  `pack_records` internals for all three baselines,
  `generalize.anti_unify` + `substitute` for the matcher/miner,
  ANA-000 consolidation ledger for the `src/alephir` /
  `fm/lean/AlephIR` homes.

## Adversarial fixtures

`test_subst.py`: 20 tests, all passing, covering round-trip, rule
actually used, empty input refused, repeated-hole equality, capture
refusal, hole order, and the adversarial set: reordered rows, missing
row, duplicate row, independent body swap, changed binder reference,
removed hypothesis, corrupted proof, same-statement-different-proof,
swapped residuals, truncated JSON, truncated declaration list,
over-budget expansion, incomplete verification, unknown rule index.
No bit packing is used, so the nonzero-padding case is vacuous and
truncation is a parse refusal. Partially verified output is never
committed: the decoder refuses whole archives on any mismatch.

## Oversized artifacts (hashes; kept out of the PR by size)

Reproducible by re-running `corpus.py` then `run_experiment.py` at
the pinned base; retained in the experiment scratch of the staging
machine.

| artifact | bytes | sha256 |
|---|---|---|
| corpus/reference.jsonl | 60,521,783 | 2bcd2e7e2cf803ccb37871083c5d9d34cc51188fec53c0956250bb7bbcaecf5c |
| results/reference_all.jsonl | 60,521,783 | 2bcd2e7e2cf803ccb37871083c5d9d34cc51188fec53c0956250bb7bbcaecf5c |
| results/archive_all.json | 60,505,772 | 4af9d6b1a483d5debece7332b1ba522d22a5cd13742a177dcd90ad02fd918591 |
| results/archive_heldout.json | 58,631,354 | 1999362d8252762b205364f3f709931326d601bf78d888cd478dfcb892cf08e0 |
| results/reference_heldout.jsonl | 58,629,324 | 8485b4c123de4c637bf9d09bace62e1cc5bdfa7a03b09d9630239c465fba31be |

Pilot and train archives/references are small and are included.
`results/ledger.json` sha256
`7718dc53a9ffdb27e7ec1962b37aa7a6e808b270049c0a615b4aad7c0ed3b290`;
`corpus/corpus_manifest.json` sha256
`d98bca6bdd599656f8b41751aadf52e63702e70c6d02c6bcab0ccbdf4e6f8e18`.
