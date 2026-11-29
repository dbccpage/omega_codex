# OmegaCodexEschaton (`lean4/OmegaCodexEschaton/`)

**AuthorityEffect:** None.

Maintained destination for the piecemeal Lean `v4.33.0` (core Lean only, zero Mathlib, zero `sorry`) Genesis-to-Cosmos reconstruction and correspondence modules in `omega_codex`.

The [Eschaton archive](../../atlas/archive/000_eschaton/README.md) links the manuscript to its historical sources and edition replay. The [education companion](../../education/000_eschaton/README.md) introduces the Pre-Genesis, S(n), and MSS-N material.

## Current Build-Status Boundary

The [native observer](Observation.lean) builds with `lake build EschatonObservation`. Its only project dependencies are `ZeroEquivalence` and `PrimitiveDifference`. Use [ObservationCompat](ObservationCompat.lean) (`lake build EschatonObservationCompat`) to compare against recovered Genesis. From the [lesson directory](../../education/4_genesis_primitives/omega_codex_eschaton/Genesis_Reconstruction.md#the-maintained-observer), run `python verify_obs_descent.py --target native` or `--target compat` to check the corresponding receipt.

1. **Story S1.1.** Build `lake build EschatonObsDescent`. Run `python education/4_genesis_primitives/omega_codex_eschaton/verify_obs_descent.py` to replay the [bridge](ObsDescentBridge.lean) and compare all seven compiler dependency reports with their [receipt](../../education/4_genesis_primitives/omega_codex_eschaton/verification/obs_descent_bridge.json). This is a separate narrow check.
2. **CircleCI root Lean check:** `.circleci/config.yml` currently builds `PrimitiveDifference`, `MirrorNonIdentification`, and `ZeroEquivalence`. A green CI Lean job on the seed branch does **not** compile `_ow/oc_eschaton/` experiments.
3. **Seed experiment replay:** [`../../_ow/oc_eschaton/ThreePointMapInvalidation.lean`](../../_ow/oc_eschaton/ThreePointMapInvalidation.lean) is classified as an **opt-in reproducible seed experiment**, covered by its preserved original receipt (`_ow/oc_eschaton/verification/lean_verification_receipt.json`) and its standalone replay harness (`python _ow/oc_eschaton/replay_three_point.py` -> `_ow/oc_eschaton/verification/lean_replay_receipt.json`).
4. **Promotion rule:** Beginning with Saga 1 / Story 1.1 in [`../../education/4_genesis_primitives/omega_codex_eschaton/EPIC_OMEGA_CODEX_ESCHATON.md`](../../education/4_genesis_primitives/omega_codex_eschaton/EPIC_OMEGA_CODEX_ESCHATON.md), every module added under `lean4/OmegaCodexEschaton/` must be registered as a narrow build target in `lakefile.toml`, compiled under `leanprover/lean4:v4.33.0`, audited with `#print axioms` (reporting `propext`, `Quot.sound`, and any choice dependency explicitly; zero `sorryAx` or undisclosed axioms), and linked to its canonical DAG/derivation record.

## Working Discipline

1. **Reuse and explicit correspondence first:** Before introducing a new structure or proof, check existing maintained modules (`lean4/ZeroEquivalence.lean`, `lean4/PrimitiveDifference.lean`, `lean4/MirrorNonIdentification.lean`, `lean4/OmegaCodex/`, `lean4/WitnessedDifference/`, `lean4/LGGR/`, `lean4/FiniteToContinuum/`, and `RecoveryRegime` in `lakefile.toml`). Prefer adapters, specializations, and proved correspondences over duplicate proofs; do not register `_ow/` copies as competing `Derivation.*` module roots.
2. **Complete slice deliverables:** Every slice updates together: (a) pinned source review & coverage ledger disposition, (b) narrow `OmegaCodexEschaton` Lean module, (c) paired educational lesson in [`../../education/4_genesis_primitives/omega_codex_eschaton/`](../../education/4_genesis_primitives/omega_codex_eschaton/README.md) (sequential GFM Markdown + synchronized two-column HTML/PDF where applicable), (d) five-field derivation dossier, (e) canonical DAG record/evidence, and (f) narrow build + axiom receipt.
3. **Targeted review & honest premise scope:** Independent model reviews (Astra, Sol, Nemotron, Grok via the human/Gemini workflow) are used **targetedly** where a concrete proof obstacle, bridge scrutiny, or countermodel search warrants them—not as a blanket sign-off quota on every file, and never as a substitute for a Lean proof. Test a dropped term with a finite countermodel when necessity is actually claimed; claim minimality or logical independence of a term (`holds_on`) only when established by an explicit counterexample.
