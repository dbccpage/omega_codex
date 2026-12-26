# Substitution-compression experiment (Aleph IR)

AuthorityEffect: None. Opt-in experiment on an isolated branch. Not
part of the production Ball path, not a new production format, not a
second pipeline, and not a foundation claim — whatever the outcome.

## Question

Can a rule learned from actual substitutions in related declaration
bodies reconstruct their ordered residuals more cheaply than storing
those residuals?

Rules are mined **only** from real exported declaration trees
(ExportIR, `--include-proofs`, pinned Lean 4.35.0) by the existing
anti-unification owner (`aleph_ir.generalize.anti_unify`). The rule
language, archive format, and decoder contract are declared in
[FORMAT.md](FORMAT.md). The incumbent encodings are the production
owner's own literal / DAG / DAG-plus-strings archives
(`aleph_ir.production.pack_records` code path); the incumbent is
retained whenever the candidate loses.

Fugu's WSC3 cube replay is treated as a regression fixture only. It is
not in the tree at the base commit of this experiment, so it is
recorded as an unavailable fixture in the ledger rather than
reconstructed or imitated. No WSC2/WSC3 format is imported.

## Layout

- `corpus.py` — compiles/exports the frozen module set, writes
  `corpus/reference.jsonl`, `corpus/corpus_manifest.json`,
  `corpus/split_manifest.json` (train/held-out frozen by dependency
  family before mining).
- `subst.py` — rule language, miner, encoder, Python decoder,
  field-by-field comparison, benchmark against the three incumbents.
- `run_experiment.py` — driver; writes `results/ledger.json` and the
  per-set archives/references used by the verifiers.
- `test_subst.py` — adversarial fixtures (reordered/missing/duplicate
  rows, swaps, changed binder reference, removed hypothesis, corrupted
  proof, same-statement-different-proof, truncation, over-budget
  expansion, incomplete verification). Fixtures test code paths only.
- `../../src/alephir/src/bin/aleph_ir_subst_verify.rs` — the
  independent Rust decoder/verifier, written from FORMAT.md. A second
  run of the Python implementation is not independent verification;
  this is.
- `fm/lean/AlephIR/SubstDemand.lean` — the bounded core fact in Lean
  (demand agreement; the finite swap family: multiset demand needs no
  variable bits, exact order needs m+1 codes, single-row
  identification under the promise needs m probes in the worst case;
  the generator is fixed side information, charged separately). Lean
  core only; axiom audit in the file header and the ledger.

## Verification ladder (kept distinct)

1. Canonical-record equality — decoded records vs the reference
   canonical records, in order, field by field (13 fields).
2. Independent implementation — the Rust verifier above.
3. Env-query re-derivation — for the pilot slice, records re-derived
   through ExportIR's `--env-query` mode in a separate process and
   compared field by field (identity, level parameters, type, body,
   dependencies separately).
4. Kernel replay — **not claimed**. Nothing here rebuilds Lean
   declarations from decoded trees in a clean environment, and no
   result is stated as kernel preservation.

The exporter erases binder names inside trees, `Expr.mdata` payloads
and metavariable identity (`aleph_ir.production.ERASED_BY_EXPORT`);
those are outside every claim in this folder.
