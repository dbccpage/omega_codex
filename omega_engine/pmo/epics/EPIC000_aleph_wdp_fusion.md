# EPIC000 — Aleph, AlephIR, and WDP Fusion (Master PMO Dossier)

**PMO ID:** `EPIC000`  
**AuthorityEffect:** None  
**Status:** Baseline inventory (12 canonical roots), 9-directory audit (772/772 files), `ExportIR.lean` declaration-level deduplication census (`921` shards), LFIR Stage A+B resource integration (`R0–R5`/`F01–F14`), and `src/aleph` Lean↔Rust binary parity + large-carrier fuzzing completed; Phase 1 execution prompt ready for PMO dispatch.  
**Machine-readable ledger companion:** [aleph_wdp_fusion_review_ledger.tsv](aleph_wdp_fusion_review_ledger.tsv) (superseded draft files `000_epic_aleph_wdp_fusion.md` and `aleph_wdp_fusion_review_ledger.md` deleted after full consolidation into this document)  
**Adjacent canonical LFIR resources:** [lfir_rf_mapping.md](../../alephir/documentation/lfir_rf_mapping.md) · [lfir_stage_ab_inventory.md](../../alephir/documentation/lfir_stage_ab_inventory.md)  
**Executable finite core:** [src/aleph](../../../src/aleph) · [AlephCheckMain.lean](../../../atlas/ANA-000-ALEPH/lean4/AlephCore/AlephCheckMain.lean)  
**Wording rule:** Use **terms** (`Terms`, `holds_on`, `supplies_terms`) rather than "admission" for contextual conditions.

---

## 1. Ready-to-Use Phase 1 Kickoff Prompt (PMO Dispatch)

Copy the prompt block below to dispatch Phase 1 of **EPIC000** to an implementation agent or engineering council.

```markdown
# PMO Dispatch Prompt — EPIC000 Phase 1: WDP → Aleph / AlephIR Fusion

**Epic:** `omega_engine/pmo/epics/EPIC000_aleph_wdp_fusion.md`  
**AuthorityEffect:** None  
**Rules:** Use **terms** (`Terms`, `holds_on`, `supplies_terms`) instead of "admission". Introduce **zero new vocabulary**. Keep `fm/lean/Aleph` zero-Mathlib and single-owner. Never delete unverified files. Obey Claim Hygiene (no hype verbs: avoid `proves`, `guarantees`, `mathematically verifies`, `fundamentally`, `impossible`, `universal`, `flawless`, `perfectly`, `clearly`, `obviously`, `simply`, `merely`, `weaponized`). Run at most **one** heavy Cargo or Lake build at a time.

## Objective
Execute Phase 1 of **EPIC000 (Aleph, AlephIR, and WDP Fusion)** from the verified baseline recorded in `omega_engine/pmo/epics/EPIC000_aleph_wdp_fusion.md`:

1. **Tranche 1 — Retire verified byte-identical `OmegaCodex` duplicates:**
   - Re-verify SHA-256 parity between `fm/lean/Math/OmegaCodex/*.lean` and `fm/lean/Aleph/OmegaCodex/*.lean` (baseline: `4/4` byte-identical, matching `atlas/documentation/math_aleph_merge/DELETION_LEDGER.md`).
   - On an explicit branch/PR authorized for removals, remove the 4 obsolete copies in `fm/lean/Math/OmegaCodex/` and confirm `lake build AlephOmegaCodex` in `fm/lean` exits `0`.

2. **Tranche 2A — Reconcile `experiments/wd2_standalone/` & triple-copied reasoning core:**
   - Reconcile `experiments/wd2_standalone/` (11 files: `Census.lean`, `FiniteDistinction.lean`, prose/ledgers, Python checks) into `fm/lean/Aleph/1.1.0.0.198.FiniteDistinction.lean`, `atlas/ANA-004-WDP/docs/` (restoring `wd2_finite_distinction_carriers.md`), and `src/aleph` differential controls.
   - Unify `WitnessedReasoning.lean`, `ExecutableReasoning.lean`, `ReasoningAxioms.lean`, and `RefinementAxioms.lean` copies in `fm/lean/Math/WitnessedDifference/` and `atlas/ANA-300-TFQM/lean4/` onto canonical `fm/lean/Aleph/1.1.3.0.*` owners (3–19 import/provenance line diffs only).

3. **Tranche 2B — Reconcile `ExportIR.lean` declaration-level duplicates (`62994` active declarations across `921` `.olean` shards):**
   - Inspect Section 5 of `EPIC000_aleph_wdp_fusion.md` (baseline: `848` `Aleph`, `58` `WitnessedDifference`, `5` `Reasoning`, `4` `WdpReasoning`, `2` `Imported`, `4` `OmegaCodex` `.olean` shards; `612` cross-root exact `type_key` clusters, `245` cross-root exact `exact_key` clusters, `0` explicit `axiom` declarations).
   - For each cross-root exact match, keep one canonical owner in `fm/lean/Aleph` (preserving public compatibility names where callers depend on them per `fm/lean/Aleph/IDEA_DEDUPLICATION.md`).
   - Keep all 12 `atlas/ANA-004-WDP/lean4/WitnessedDifference/*.lean` modules **fenced outside** zero-Mathlib `fm/lean/Aleph` (11 directly import `Mathlib`, `PacketAdapter.lean` transitively imports `Mathlib` via `EmpiricalModel.lean`).
   - Compile remaining uncompiled zero-Mathlib modules in `fm/lean/Math/WitnessedDifference/`, `fm/lean/Math/Imported/`, `fm/lean/Math/Reasoning/` (96 files, `0` Mathlib/`sorry`/`axiom`), and `fm/lean/Derivations/Reasoning/` (49 files, `0` Mathlib/`sorry`/`axiom`), export via `fm/lean/AlephIR/ExportIR.lean --pairs` (matching `4.33.0` vs `4.35.0`), and re-ingest into `aleph-ir.exe` before moving each batch.

4. **Tranche 3 — Fix open build/config defects & deduplicate Rust trees (primitives, genesis, reasoning):**
   - `atlas/ANA-000-ALEPH/lean4/AlephCore/4.0.ConstructiveSynthesis.lean:1952` (`Unknown identifier Idx3`; declared at line 612 inside `namespace MinusOne`).
   - `fm/lean/lakefile.toml:989` (`EmbeddedLimitsSource` stale path; repoint to `atlas/ANA-006-COGOPS/000_relational_reasoning_and_rsi_impossibility/lean4/EmbeddedLimits.lean`).
   - `code/rust/Cargo.toml` (`default-members` lists `code_manipulation`, absent from `members`).
   - Diff and assign a single canonical owner for: (a) 62 differing primitive modules (`code/rust/core/ooutwire_primitives/` vs `src/omega_engine/wdp/primitives/`), (b) 24 differing `genesis_*.rs` modules (`code/rust/wdp/` vs `src/omega_engine/wdp/`, plus `onlyA: genesis_and_sn.rs`), and (c) 21 active Rust reasoning files (`reasoning_kernel.rs`, `witnessed_reasoning.rs` + distinct 860-line `standalone_calculi/witnessed_reasoning.rs`, `witnessed_reasoning_replay.rs`, `cert_reasoning_gates.rs`, `reasoning_density.rs`, `reasoning_gates_stage8.rs`, tests), plus triage `src/review/reasoning__mcts.rs` (byte-identical to archive `mcts.rs`). Replace copies with re-exports rather than duplicated logic.

5. **Tranche 4 — Keep executable Lean↔Rust parity green:**
   - Run `cargo test --manifest-path src/aleph/Cargo.toml` after any change touching the primitive floor (`PreMark`/`Mark`, `MinusOne`, `Fence`, `Relation`/WIR, `Obstruction.O`, `Refinement.Joint`, `AuthIncompleteness`, `Dual`).
   - Run `cargo test --manifest-path src/alephir/Cargo.toml` after any change touching `AlephIR` or `src/alephir`.

## LFIR Schema & Stage A+B Resource Constraints (Mandatory)
Consult `omega_engine/alephir/documentation/lfir_rf_mapping.md` and `omega_engine/alephir/documentation/lfir_stage_ab_inventory.md`:
- Classify declaration-level outcomes strictly with existing `R0–R5` / `F01–F14` mappings and `distinction_contract.py` `STATUSES` (no third status language; `UNDERDETERMINED` ≠ `OPEN`; `F04`/`F06`/`F07` do **not** establish `F10` without a Stage I/J search residue).
- Keep `fm/lean/Aleph/AlephExternal/` Phase 2 `Finset` residue (`201` `.lean`, `82` chain files, `50` using `Finset`) fenced as a separate core-only `FSet` port commission (`F04`/`F06`, never `F10`).
- Preserve Stage C–N coverage denominators (`files(X, P)`, `decls(X, P)`): failed elaborations stay in the denominator as `F02`/`F03`, never excluded.
- Note that the Python engine recorded as `omega_engine_one_aleph_ir/` at pin `6fa8c1ce` now lives at `omega_engine/alephir/`; Stage C owes a full-tree rerun of its 524 Python tests.

## Required Verification & Stopping Conditions
- Stop and report if: any SHA-256 differs from `DELETION_LEDGER.md`, a Lean move introduces a `Mathlib` or unexpected `Classical.choice` dependency into `fm/lean/Aleph`, or any Lean↔Rust differential case diverges.
- Record exact commands, toolchain versions, exit codes, axiom footprints (`#print axioms`), and the 4-part Claim Hygiene summary (supports / does not support / narrowest defensible claim / next test needed) in the PR/handoff receipt.
- Do not push directly to `origin/main` or merge without explicit human instruction.
```

---

## 2. Canonical Primitive Floor (3-Root Antichain — No New Vocabulary)

Verified directly in Lean `v4.35.0` and `atlas\ANA-000-ALEPH\foundational_dag.md`. Aleph does not use a single linear bottom; on the priced Lean host floor (`Type`, `Prop`, `Eq`, inductives), it starts from an incomparable 3-root antichain:

| Root | Canonical Owner | Content | Boundary |
| --- | --- | --- | --- |
| `Aleph.PreMark` → `Aleph.Mark` | `fm/lean/Aleph/0.0.0.0.0.PreMark.lean`, `0.0.0.0.0.Mark.lean` | Polymorphic reader `Read S := (X : Type) → (S → X) → X`, Yoneda `Natural r`, `noAnonymousChoice` on `Bool`, `no_empty_reader` on `Empty`; inhabited `Mark` (`Unit`) vs `EmptyCarrier` (`Empty`). | Does not imply confrontation (`MinusOne`) or obstruction pairs (`Mark` has no distinct pair). |
| `Aleph.MinusOne` | `fm/lean/Aleph/0.0.0.0.0.MinusOne.lean` | Port-linked polarized confrontation (`Tok`, `Role.adm \| .dem`, `Polarity.hit \| .miss`, `Glue`, `LocusEq`, 4-tier gluing, Lawvere self-pairing, `bitConfrontation` bridge). | Does not supply a `PreMark` reader on its own terms. |
| `AlephCore.Fence` | `atlas/ANA-000-ALEPH/lean4/AlephCore/1.0.Core.lean` | 12-encoding refusal boundary (`Refused` [33 tags], `Encoding` [12 variants], `exposed`, `minExposure = 2`, `exposure_at_least`, `nothing_follows`). | Records host-floor exposure; introduces no continuation. |

Shared kernel layer directly above the antichain:

- `fm/lean/Aleph/0.0.0.0.1.Relation.lean` (`On`, `ofComparison`, `SameAt`, `Irrefl`, `Witnessed` = **WIR**)
- `fm/lean/Aleph/0.0.0.0.2.Reports.lean` (`Report`, `Demand`, `SameByReport`, `Occasion.alpha \| .omega`)
- `fm/lean/Aleph/0.0.0.0.3.Obstruction.lean` (`O`, `Cert`, `Factors`, `FiberConstant`, `O_blocks_factors`, `RelWitness`, `realized_fiber_decode_iff`)
- `fm/lean/Aleph/0.0.0.0.4.Refinement.lean` (`Joint`, `joint_adequate`, `joint_least`)
- `fm/lean/Aleph/0.0.0.0.5.AuthIncompleteness.lean` (`FactorsThrough`, `Adequate`, `split_fiber_blocks_total_authorization`)
- `fm/lean/Aleph/0.0.0.0.6.TeachingInterface.lean`, `0.0.0.0.7.CriterionRetention.lean`, `0.0.0.0.8.GenerativeReconstruction.lean`
- `atlas/ANA-000-ALEPH/lean4/AlephCore/1.0.Core.lean` (`Kernel.finDecode`, `Dual.Words.norm`, `Dual.Cycle.certifyGluing` / `GluingReceipt`)

Use **terms** (`Terms`, `holds_on`, `supplies_terms`) rather than "admission" for contextual conditions, and keep `AuthorityEffect: None`.

---

## Repo-Wide Term Inventory (Verified via `git grep` Across 12 Canonical Roots)

Roots scanned: `src`, `code/rust`, `fm/lean/Aleph`, `fm/lean/AlephIR`, `fm/lean/Math/WitnessedDifference`, `fm/lean/Math/Imported`, `fm/lean/Math/OmegaCodex`, `fm/lean/Derivations`, `atlas/ANA-000-ALEPH`, `atlas/ANA-004-WDP`, `atlas/documentation`, `omega_engine`.

| Term | Files Matched | Top Directory Groups |
| --- | ---: | --- |
| `alpha_engine` | 21 | `atlas/ANA-000-ALEPH/docs`: 6, `src/omega_engine/alpha_engine`: 6, `src/omega_engine/tests`: 4, `atlas/ANA-004-WDP/docs`: 1, `atlas/ANA-004-WDP/paper_claim_ledger.md`: 1, `atlas/documentation/claims_and_dag`: 1 |
| `Aleph` | 1,212 | `fm/lean/Aleph`: 869, `fm/lean/Math`: 76, `atlas/ANA-000-ALEPH/docs`: 40, `fm/lean/Derivations`: 29, `atlas/ANA-000-ALEPH/lean4`: 28, `omega_engine/alephir/tests`: 23 |
| `AlephIR` | 90 | `atlas/ANA-000-ALEPH/docs`: 24, `omega_engine/alephir/aleph_ir`: 13, `omega_engine/alephir/tests`: 9, `omega_engine/alephir/experiments`: 8, `atlas/ANA-000-ALEPH/lean4`: 7, `fm/lean/AlephIR`: 5 |
| `AlephCore` | 60 | `atlas/ANA-000-ALEPH/lean4`: 30, `atlas/ANA-000-ALEPH/docs`: 12, `atlas/ANA-000-ALEPH/archive_historical`: 4, `atlas/ANA-000-ALEPH/anhyp_crosswalk.md`: 1, `omega_engine/alephir/aleph_ir`: 1, `fm/lean/Aleph`: 1 |
| `U0` | 98 | `fm/lean/Aleph`: 43, `atlas/documentation/claims_and_dag`: 15, `code/rust/math`: 7, `code/rust/wdp`: 4, `src/omega_engine/tests`: 4, `src/omega_engine/wdp`: 4 |
| `U1` | 327 | `fm/lean/Aleph`: 263, `src/omega_engine/tests`: 9, `atlas/documentation/claims_and_dag`: 8, `code/rust/math`: 6, `code/rust/wdp`: 4, `code/rust/checks`: 3 |
| `Genesis` | 671 | `code/rust/core`: 95, `fm/lean/Aleph`: 93, `src/omega_engine/wdp`: 78, `atlas/ANA-000-ALEPH/levels`: 55, `src/omega_engine/tests`: 44, `code/rust/wdp`: 33 |
| `Genesis Ongoing` | 94 | `atlas/ANA-000-ALEPH/levels`: 22, `src/omega_engine/tests`: 16, `code/rust/wdp`: 13, `src/omega_engine/wdp`: 11, `atlas/documentation/claims_and_dag`: 10, `atlas/ANA-004-WDP/docs`: 6 (repo-wide incl. `dag/`: 282 files) |
| `Primitive Difference` | 325 | `src/omega_engine/tests`: 48, `code/rust/core`: 33, `fm/lean/Aleph`: 31, `code/rust/checks`: 25, `code/rust/runtime`: 20, `atlas/ANA-000-ALEPH/levels`: 18 |
| `WIR` | 9 | See exact list below |
| `Witnessed Irreflexive Relation` | 26 | See exact list below |
| `WDP` | 1,171 | `src/omega_engine/tests`: 320, `src/omega_engine/wdp`: 226, `code/rust/wdp`: 208, `atlas/ANA-004-WDP/docs`: 62, `code/rust/checks`: 47, `fm/lean/Aleph`: 36 |

### Exact File Paths for `alpha_engine` (21 files)

- `atlas/ANA-000-ALEPH/docs/gen/cosmology_research_projects.md`
- `atlas/ANA-000-ALEPH/docs/gen/cosmology_source_index.tsv`
- `atlas/ANA-000-ALEPH/docs/gen/coverage_ledger.json`
- `atlas/ANA-000-ALEPH/docs/gen/epic_omega_codex_eschaton.md`
- `atlas/ANA-000-ALEPH/docs/gen/meta_theory_deep_research_report.md`
- `atlas/ANA-000-ALEPH/docs/gen/succession_and_duration.md`
- `atlas/ANA-004-WDP/docs/01_substantiated/legacy_observer_inventory.json`
- `atlas/ANA-004-WDP/paper_claim_ledger.md`
- `atlas/documentation/claims_and_dag/reconstruction_tfqm.tsv`
- `src/omega_engine/Cargo.lock`, `src/omega_engine/Cargo.toml`
- `src/omega_engine/alpha_engine/{Cargo.toml,bin/alpha.rs,engine.rs,lib.rs,proposer.rs,receipt.rs}`
- `src/omega_engine/tests/alpha_engine/{crosscheck.rs,driver_a.rs}`
- `src/omega_engine/tests/omega_contracts/math_contract_gate.rs`
- `src/omega_engine/tests/omega_woland/providers/post_caller_census.rs`

### Exact File Paths for `WIR` (9 files)

- `atlas/ANA-000-ALEPH/code/sn_single.py`
- `atlas/ANA-000-ALEPH/code/tests/test_sn_single.py`
- `atlas/ANA-000-ALEPH/docs/gen/03_what_is_primitive.md`
- `atlas/ANA-000-ALEPH/docs/gen/glossary.md`
- `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- `atlas/documentation/claims_and_dag/atlas_claim_map.yaml`
- `atlas/documentation/claims_and_dag/reconstruction_open.tsv`
- `fm/lean/Aleph/0.4.4.0.67.InvolutionPrimitiveTrial.lean`
- `src/omega_engine/woland/pinned_derivation_dag_17dab78b.json`

### Exact File Paths for `Witnessed Irreflexive Relation` (26 files)

- `atlas/ANA-000-ALEPH/code/gen/primitive_difference.py`
- `atlas/ANA-000-ALEPH/docs/gen/{03_what_is_primitive.md,cosmology_source_review.md,glossary.md}`
- `atlas/ANA-000-ALEPH/{foundational_dag.md,paper.md}`
- `atlas/ANA-000-ALEPH/lean4/AlephCore/{000_FoundationalEquivalences.lean,7.4.GenesisPrimitives.lean}`
- `atlas/ANA-000-ALEPH/levels/pregen/03_primitive_difference_cut_and_non_transitivity.md`
- `atlas/documentation/anomalon_cosmos/canonical_aleph_claim_crosswalk.tsv`
- `atlas/documentation/claims_and_dag/{atlas_claim_ledger.md,atlas_claim_map.yaml,reconstruction_tfqm.tsv}`
- `code/rust/checks/checks_g03/snf_retirement.rs`
- `code/rust/math/information_theory/distinction.rs`
- `fm/lean/Aleph/{0.0.0.0.1.Relation.lean,0.0.0.0.3.Obstruction.lean,0.0.2.0.0.PointedInitiality.lean,0.0.2.3.0.PrimDiff.lean,0.0.2.3.1.PrimitiveCore.lean,0.2.3.1.8.FiberDescentClassifier.lean,0.4.4.0.144.WirPrimitiveChecks.lean,1.1.0.0.119.NineReadings.lean,1.2.0.0.10.PrimitiveContact.lean}`
- `fm/lean/Math/Imported/CoordinateWiseAdditivity/PrimitiveDifference.lean`
- `omega_engine/moscow/govt/anomalon_councils/documentation/lexicon.yaml`

---

## Verified Duplication & Single-Owner Consolidation Map

| Pair Compared | Counts (SHA-256) | Inspected Cause of Difference | Consolidation Action |
| --- | --- | --- | --- |
| `fm/lean/Math/OmegaCodex` vs `fm/lean/Aleph/OmegaCodex` | A=4, B=4, **identical=4**, differing=0 | Exact byte-identical copies from Tranche 1 staging. | Ready for Tranche 1 deletion PR per `DELETION_LEDGER.md` (owner: `fm/lean/Aleph/OmegaCodex`). |
| `code/rust/core/ooutwire_primitives` vs `src/omega_engine/wdp/primitives` | A=74, B=64, identical=0, differing=62, onlyA=12, onlyB=2 | Sampled `mark.rs` differs only in `// Origin:` + `// Claim:` URN header lines. | Semantic diff all 62 shared files, select one canonical owner, re-export rather than copy. |
| `code/rust/wdp` vs `src/omega_engine/wdp` (`*genesis*.rs`) | A=25, B=24, identical=0, differing=24, onlyA=1 (`genesis_and_sn.rs`) | Sampled `genesis_refusal.rs` differs only in `// Origin:` header and an appended placeholder `l4_mutation_checks_*` test. | Consolidate into one canonical owner after checking all 24 diffs; reconcile `genesis_and_sn.rs`. |
| `atlas/ANA-004-WDP/lean4/WitnessedDifference` vs `fm/lean/Math/WitnessedDifference` | A=12, B=297, identical=0, differing=9, onlyA=3 (`AmplitudeBridge`, `EmpiricalModel`, `PacketAdapter`) | Real content drift (e.g., `ClassicalCorner.lean`: 24,195 B vs 9,625 B; `Composition.lean`: 11,653 B vs 7,711 B). All 12 `ANA-004-WDP` files directly/transitively import `Mathlib`. | Keep Mathlib-dependent modules fenced outside zero-Mathlib `fm/lean/Aleph`. Run `ExportIR.lean` declaration diff before moving zero-Mathlib modules from `fm/lean/Math/WitnessedDifference`. |

### Pre-Existing Build / Config Defects

- **`atlas/ANA-000-ALEPH/lean4/AlephCore/030_HostCommitmentsAndBoundary.lean:495`:** **Repaired** (`congrArg Fin.val h` → `Fin.mk.inj h`); `lake build AlephCore.«030_HostCommitmentsAndBoundary»` exited 0.
- **`atlas/ANA-000-ALEPH/lean4/AlephCore/4.0.ConstructiveSynthesis.lean:1952`:** Open (`Unknown identifier Idx3`; `Idx3` is declared at line 612 inside `namespace MinusOne`).
- **`fm/lean/lakefile.toml:989`:** `EmbeddedLimitsSource` points to a stale `atlas/papers/000_anomalon_cosmos/...` path (imported by `Aleph.«0.3.5.0.2.DecisionMemory»`); live file is `atlas/ANA-006-COGOPS/000_relational_reasoning_and_rsi_impossibility/lean4/EmbeddedLimits.lean`.
- **`code/rust/Cargo.toml`:** `default-members` lists `code_manipulation`, which is absent from workspace `members`.

---

## Final WDP → Aleph/AlephIR Merge Plan (Ordered Tranches)

1. **Tranche 1 (Lean `OmegaCodex`):** Execute verified `DELETION_LEDGER.md` removal of `fm/lean/Math/OmegaCodex/*` (4/4 byte-identical to `fm/lean/Aleph/OmegaCodex/*`).
2. **Tranche 2A (`WD2` Standalone & Triple-Copied Reasoning Core):** Reconcile `experiments/wd2_standalone/` (11 files) into `fm/lean/Aleph/1.1.0.0.198.FiniteDistinction.lean`, `atlas/ANA-004-WDP/docs/` (resolve missing `wd2_finite_distinction_carriers.md`), and `src/aleph` / `src/omega_engine/wdp`. Unify triple-copied `WitnessedReasoning.lean`, `ExecutableReasoning.lean`, `ReasoningAxioms.lean`, and `RefinementAxioms.lean` onto canonical `fm/lean/Aleph/1.1.3.0.*` owners (diffs are 3–19 import/provenance lines only).
3. **Tranche 2B (Lean `Imported`, `WitnessedDifference`, `Math/Reasoning`, & `Derivations/Reasoning`):** Run `fm/lean/AlephIR/ExportIR.lean` + `src/alephir` declaration-level duplicate/axiom census over all remaining uncompiled zero-Mathlib modules in `fm/lean/Math/Imported/` (6 files), `fm/lean/Math/WitnessedDifference/` (297 files), `fm/lean/Math/Reasoning/` (96 files), `fm/lean/Derivations/Reasoning/` (49 files), and `atlas/ANA-000-ALEPH/lean4/AlephCore/` (37 files). Migrate only zero-Mathlib, single-owner modules into `fm/lean/Aleph`, keeping Mathlib-dependent `ANA-004-WDP` files fenced. Repoint `fm/lean/lakefile.toml:989` (`EmbeddedLimitsSource`) to `atlas/ANA-006-COGOPS/000_relational_reasoning_and_rsi_impossibility/lean4/EmbeddedLimits.lean`.
4. **Tranche 3 (Rust Single-Owner Consolidation — Primitives, Genesis, and Reasoning):** Reconcile the 62 differing primitive modules, 24 differing `genesis_*.rs` modules (`+ genesis_and_sn.rs`), and 21 active Rust reasoning files (`reasoning_kernel.rs`, `witnessed_reasoning.rs` + distinct `standalone_calculi/witnessed_reasoning.rs`, `witnessed_reasoning_replay.rs`, `cert_reasoning_gates.rs`, `reasoning_density.rs`, `reasoning_gates_stage8.rs`, tests) across `code/rust/` and `src/omega_engine/`. Resolve `src/review/reasoning__mcts.rs` (byte-identical to archive `mcts.rs`). Migrate finite kernel / WD2 / witnessed-reasoning logic onto `src/aleph` (or one shared crate) with zero copied files.
5. **Tranche 4 (Executable Parity Expansion):** Expand the JSONL differential corpus between `src/aleph` (`aleph-check.exe`) and `atlas/ANA-000-ALEPH/lean4` (`aleph-lean-check.exe`) beyond the current 229 cases (54 fixtures + 50 baseline random + 125 large-carrier fuzz up to `n = 64`) as each tranche lands.

---

### Closely Related Research Programs and Likely Next Candidates for Aleph and AlephIR Merge

1. **DDC:** `code\rust\wdp\ddc`, `code\rust\wdp\bin\dda_gate.rs`, `code\rust\wdp\bin\ddc_parse.rs`, `src\omega_engine\wdp\ddc`, `src\omega_engine\type\ddc_op.rs`, `src\omega_engine\wdp\bin\omega_coda_cli.rs`
   - 1a. Paper: `atlas\ANA-080-DDC`
2. **Prime Algos:** `code\rust\wdp\prime_algos`, `src\omega_engine\wdp\prime_algos`
   - Paper: `atlas\ANA-081-PRIME-ALGOS`
3. **CODA:** `code\rust\wdp\coda`, `src\omega_engine\wdp\coda`, `src\omega_engine\state`
   - Papers: `atlas\ANA-100-CODA`, `atlas\ANA-101-CODA-A`, `atlas\ANA-102-CODA-Q`, `atlas\ANA-103-CODA-CS-Q`, `atlas\ANA-104-CODA-CS`, `atlas\ANA-105-CODA-OR`, `atlas\ANA-106-CODA-MUR`, `atlas\ANA-107-CODA-FDA`, `atlas\ANA-108-CODA-FOC`, `atlas\ANA-109-CODA-GTLA`, `atlas\ANA-110-CODA-PRIM-AXIOMATICS`
4. **LGGR:** `fm\lean\Math\LGGR`

---

## 3. Verified Repository File & 10-Term Inventory

### 3.1 Subsystem File Inventory

### Aleph

- `src\aleph` — **new standalone Rust crate** (`aleph` lib + `aleph-check` binary, finite mirror of `fm\lean\Aleph\0.0.0.0.*` and `AlephCore\1.0.Core.lean`; note `src\aleph\ir\target\` holds stale build output only with zero `.rs` sources)
- `src\omega_engine\alpha_engine` — depends on `wdp::primitives` (duplicate entry removed)
- `src\omega_engine\lifts`
- `src\omega_engine\terminalizers\pointed_classifier.rs`
- `fm\lean\Aleph` (canonical flat zero-Mathlib Lean core, including `fm\lean\Aleph\OmegaCodex`)
- `fm\lean\Math\OmegaCodex` (byte-identical duplicate of `fm\lean\Aleph\OmegaCodex`; staged in Tranche 1 `DELETION_LEDGER.md`)
- `fm\lean\Math\Owe200`
- `fm\lean\Math\Owe3095`
- `fm\lean\Math\ProjectionObstruction\AlephBridge.lean`
- `fm\lean\Math\ProjectionObstruction\AlephMathlibBridge.lean`
- `fm\lean\Derivations\Owe200` (duplicate line removed)
- `code\rust\wdp\genesis_bridges`
- `code\rust\wdp\genesis_report_runtime`
- `code\rust\wdp\fixtures\genesis_derivation`
- `code\rust\core\ooutwire_primitives` (74 `.rs` files; overlaps `src\omega_engine\wdp\primitives`)
- `code\rust\wdp\genesis_*.rs` (25 top-level `.rs` files) and `src\omega_engine\wdp\genesis_*.rs` (24 top-level `.rs` files)

**Paper & Atlas:**

- `atlas\ANA-000-ALEPH\paper.md`
- `atlas\ANA-000-ALEPH\paper_claim_ledger.md`
- `atlas\ANA-000-ALEPH\paper_change_log.md`
- `atlas\ANA-000-ALEPH\foundational_dag.md`
- `atlas\ANA-000-ALEPH\lean4\AlephCore` (37 Lean files, incl. `AlephCheckMain.lean`)
- `atlas\ANA-000-ALEPH\code` (92 files)
- `atlas\ANA-000-ALEPH\levels` (209 files)
- `atlas\ANA-000-ALEPH\docs` (151 files)
- `atlas\ANA-000-ALEPH\images` (88 files)
- `atlas\ANA-000-ALEPH\archive_historical` (4 files, read-only frozen provenance)
- `atlas\documentation\anomalon_cosmos\canonical_aleph_alignment.md`
- `atlas\documentation\math_aleph_merge\CENSUS_AND_RECEIPT.md`
- `atlas\documentation\math_aleph_merge\DELETION_LEDGER.md`

---

### AlephIR

- `omega_engine\alephir` (renamed from `omega_engine_one_aleph_ir`)
- `omega_engine\alephir\documentation\lfir_rf_mapping.md` (adjacent canonical resource: LFIR `R0–R5` / `F01–F14` mapping onto existing Aleph IR schema, binding `F10` fence, closure-ledger status alignment)
- `omega_engine\alephir\documentation\lfir_stage_ab_inventory.md` (adjacent canonical resource: Stage A+B inventory at pins `6fa8c1ce`/`508e3cfb`, `_aleph_tree` JSON/YAML parity census, `AlephExternal/` Phase 2 `Finset` fence, Stage C–N coverage denominators, and 5 Stage C residuals)
- `fm\lean\AlephIR` (`DemandCheck`, `ExportIR`, `KernelCongruence`, `ReconstructIR`, `SubstDemand`; repaired in Stage A+B)
- `src\alephir` (`aleph-ir` Rust crate, 39/39 tests passing)

---

### WDP

- **RandomPaper:** `atlas\paper_1_time.md`
- **Research Program:** `atlas\ANA-004-WDP`
- **Research Paper:** `atlas\ANA-004-WDP\paper.md`
- **Paper Claim Ledger:** `atlas\ANA-004-WDP\paper_claim_ledger.md`
- **Paper Change Log:** `atlas\ANA-004-WDP\paper_change_log.md`
- **WD2 Standalone Package (`experiments\wd2_standalone`, 11 files):**
  - `Census.lean`, `FiniteDistinction.lean` (zero `Mathlib`, zero `Classical.choice`, zero `sorry`, zero `axiom`; compare with `fm\lean\Aleph\1.1.0.0.198.FiniteDistinction.lean` and `FiniteDistinctionAlephCheck.lean`)
  - `wd2_change_log.md`, `wd2_claim_ledger.md`, `wd2_finite_distinction_carriers_and_history_escape_claim_ledger.md`, `wd2_finite_distinction_carriers.md` (note: missing from `atlas\ANA-004-WDP\docs\01_substantiated\`, which holds `.tex` + companion docs)
  - `witnessed_reasoning_calculus.md`, `witnessed_reasoning_execution.md`
  - `code\deposit_paths.py`, `code\finite_distinction.py`, `code\tests\test_proved_rows.py`
- **Lean Reasoning Files (170 in-scope tracked `.lean` + 2 excluded external false positives):**
  - Canonical `fm\lean\Aleph` owners (4 + adjacent `1.1.3.0.3.RefinementAxioms.lean`): `1.1.0.0.20.EngineReasoningGates.lean`, `1.1.3.0.0.WitnessedReasoning.lean`, `1.1.3.0.1.ExecutableReasoning.lean`, `1.1.3.0.2.ReasoningAxioms.lean`
  - Triple-copied duplicates to unify onto `fm\lean\Aleph\1.1.3.0.*`: `fm\lean\Math\WitnessedDifference\{WitnessedReasoning,ExecutableReasoning}.lean` (2) and `atlas\ANA-300-TFQM\lean4\{WitnessedReasoning,ExecutableReasoning,ReasoningAxioms,RefinementAxioms}.lean` (4)
  - `fm\lean\Math\Reasoning\` (96 files: top-level + `GradeOne\` + `GradeTwo\`; scan: 0 `Mathlib`, 0 `Classical.choice`, 0 `sorry`, 0 `axiom`)
  - `fm\lean\Derivations\Reasoning\` (49 files: `AgentFour\` + `GradeOne\` + top-level; scan: 0 `Mathlib`, 0 `sorry`, 0 `axiom`; 1 `Classical.choice` substring match in `AgentFour\FiniteReaders.lean:104` is an axiom-audit check string, not a dependency)
  - Downstream paper scopes (keep paper-scoped; fix stale link): `atlas\ANA-006-COGOPS\000_relational_reasoning_and_rsi_impossibility\lean4\` (15 files, contains `EmbeddedLimits.lean` — target for stale `fm\lean\lakefile.toml:989`) and `atlas\ANA-200-SR-GR\lean4\Reasoning\WalkHolonomy.lean` (1 file)
  - Excluded external substring false positives (2): `fm\lean\External\cslib-frontier-main\...\Reasonable.lean`
- **Rust Reasoning Files (40 tracked `.rs` files):**
  - Active `code\rust\` ↔ `src\omega_engine\` mirrors (21 files): `reasoning_kernel.rs`, `witnessed_reasoning.rs` (+ distinct `code\rust\wdp\standalone_calculi\witnessed_reasoning.rs`, 860 lines / 46 pub items, zero overlapping top-level names with root `witnessed_reasoning.rs`), `witnessed_reasoning_replay.rs`, `examples\witnessed_reasoning_replay.rs`, `cert_reasoning_gates.rs`, `reasoning_density.rs`, `reasoning_gates_stage8.rs`, and 7 reasoning test files
  - Archive duplicate in review: `src\review\reasoning__mcts.rs` (SHA `14d927231896`, byte-identical to archived `mcts.rs`)
  - Frozen archive (13 files under `0_omega_engine_archive\omega_engine_v0.0.2\ascent\engine\reasoning\*`) and downstream `atlas\ANA-006-COGOPS` companion Rust files (5 files) — keep read-only/paper-scoped
- **Paper Docs:** `atlas\ANA-004-WDP\docs` (86 files, incl. `WDP_DERIVATION_DAG.md`)
- **Paper Lean4 Files:** `atlas\ANA-004-WDP\lean4\WitnessedDifference` (12 files — 11 direct `import Mathlib`, 1 transitive via `EmpiricalModel.lean`; keep fenced outside zero-Mathlib `fm\lean\Aleph`)
- **Canonical Lean4 Files:**
  - `fm\lean\Math\Imported` (6 files)
  - `fm\lean\Math\WitnessedDifference` (297 `.lean` files on disk)
- **Paper Rust/Python Files:** `atlas\ANA-004-WDP\scripts` (Status - Incomplete)
- **Canonical Rust/Python Files:**
  - `code\rust\core\ooutwire_primitives`
  - `code\rust\core`
  - `code\rust\wdp` (contains DDC, Prime Algos, and `genesis_*.rs` belonging in Aleph/AlephIR or archive)
  - `code\python\ddc` (DDC in Python)
  - `src\omega_engine\wdp` (incl. `primitives\` and `genesis_*.rs`)
  - `src\omega_engine\wdp_action_host`

---

## Canonical Primitive Floor (3-Root Antichain — No New Vocabulary)

Verified directly in Lean `v4.35.0` and `atlas\ANA-000-ALEPH\foundational_dag.md`. Aleph does not use a single linear bottom; on the priced Lean host floor (`Type`, `Prop`, `Eq`, inductives), it starts from an incomparable 3-root antichain:

| Root | Canonical Owner | Content | Boundary |
| --- | --- | --- | --- |
| `Aleph.PreMark` → `Aleph.Mark` | `fm/lean/Aleph/0.0.0.0.0.PreMark.lean`, `0.0.0.0.0.Mark.lean` | Polymorphic reader `Read S := (X : Type) → (S → X) → X`, Yoneda `Natural r`, `noAnonymousChoice` on `Bool`, `no_empty_reader` on `Empty`; inhabited `Mark` (`Unit`) vs `EmptyCarrier` (`Empty`). | Does not imply confrontation (`MinusOne`) or obstruction pairs (`Mark` has no distinct pair). |
| `Aleph.MinusOne` | `fm/lean/Aleph/0.0.0.0.0.MinusOne.lean` | Port-linked polarized confrontation (`Tok`, `Role.adm \| .dem`, `Polarity.hit \| .miss`, `Glue`, `LocusEq`, 4-tier gluing, Lawvere self-pairing, `bitConfrontation` bridge). | Does not supply a `PreMark` reader on its own terms. |
| `AlephCore.Fence` | `atlas/ANA-000-ALEPH/lean4/AlephCore/1.0.Core.lean` | 12-encoding refusal boundary (`Refused` [33 tags], `Encoding` [12 variants], `exposed`, `minExposure = 2`, `exposure_at_least`, `nothing_follows`). | Records host-floor exposure; introduces no continuation. |

Shared kernel layer directly above the antichain:

- `fm/lean/Aleph/0.0.0.0.1.Relation.lean` (`On`, `ofComparison`, `SameAt`, `Irrefl`, `Witnessed` = **WIR**)
- `fm/lean/Aleph/0.0.0.0.2.Reports.lean` (`Report`, `Demand`, `SameByReport`, `Occasion.alpha \| .omega`)
- `fm/lean/Aleph/0.0.0.0.3.Obstruction.lean` (`O`, `Cert`, `Factors`, `FiberConstant`, `O_blocks_factors`, `RelWitness`, `realized_fiber_decode_iff`)
- `fm/lean/Aleph/0.0.0.0.4.Refinement.lean` (`Joint`, `joint_adequate`, `joint_least`)
- `fm/lean/Aleph/0.0.0.0.5.AuthIncompleteness.lean` (`FactorsThrough`, `Adequate`, `split_fiber_blocks_total_authorization`)
- `fm/lean/Aleph/0.0.0.0.6.TeachingInterface.lean`, `0.0.0.0.7.CriterionRetention.lean`, `0.0.0.0.8.GenerativeReconstruction.lean`
- `atlas/ANA-000-ALEPH/lean4/AlephCore/1.0.Core.lean` (`Kernel.finDecode`, `Dual.Words.norm`, `Dual.Cycle.certifyGluing` / `GluingReceipt`)

Use **terms** (`Terms`, `holds_on`, `supplies_terms`) rather than "admission" for contextual conditions, and keep `AuthorityEffect: None`.

---

## Repo-Wide Term Inventory (Verified via `git grep` Across 12 Canonical Roots)

Roots scanned: `src`, `code/rust`, `fm/lean/Aleph`, `fm/lean/AlephIR`, `fm/lean/Math/WitnessedDifference`, `fm/lean/Math/Imported`, `fm/lean/Math/OmegaCodex`, `fm/lean/Derivations`, `atlas/ANA-000-ALEPH`, `atlas/ANA-004-WDP`, `atlas/documentation`, `omega_engine`.

| Term | Files Matched | Top Directory Groups |
| --- | ---: | --- |
| `alpha_engine` | 21 | `atlas/ANA-000-ALEPH/docs`: 6, `src/omega_engine/alpha_engine`: 6, `src/omega_engine/tests`: 4, `atlas/ANA-004-WDP/docs`: 1, `atlas/ANA-004-WDP/paper_claim_ledger.md`: 1, `atlas/documentation/claims_and_dag`: 1 |
| `Aleph` | 1,212 | `fm/lean/Aleph`: 869, `fm/lean/Math`: 76, `atlas/ANA-000-ALEPH/docs`: 40, `fm/lean/Derivations`: 29, `atlas/ANA-000-ALEPH/lean4`: 28, `omega_engine/alephir/tests`: 23 |
| `AlephIR` | 90 | `atlas/ANA-000-ALEPH/docs`: 24, `omega_engine/alephir/aleph_ir`: 13, `omega_engine/alephir/tests`: 9, `omega_engine/alephir/experiments`: 8, `atlas/ANA-000-ALEPH/lean4`: 7, `fm/lean/AlephIR`: 5 |
| `AlephCore` | 60 | `atlas/ANA-000-ALEPH/lean4`: 30, `atlas/ANA-000-ALEPH/docs`: 12, `atlas/ANA-000-ALEPH/archive_historical`: 4, `atlas/ANA-000-ALEPH/anhyp_crosswalk.md`: 1, `omega_engine/alephir/aleph_ir`: 1, `fm/lean/Aleph`: 1 |
| `U0` | 98 | `fm/lean/Aleph`: 43, `atlas/documentation/claims_and_dag`: 15, `code/rust/math`: 7, `code/rust/wdp`: 4, `src/omega_engine/tests`: 4, `src/omega_engine/wdp`: 4 |
| `U1` | 327 | `fm/lean/Aleph`: 263, `src/omega_engine/tests`: 9, `atlas/documentation/claims_and_dag`: 8, `code/rust/math`: 6, `code/rust/wdp`: 4, `code/rust/checks`: 3 |
| `Genesis` | 671 | `code/rust/core`: 95, `fm/lean/Aleph`: 93, `src/omega_engine/wdp`: 78, `atlas/ANA-000-ALEPH/levels`: 55, `src/omega_engine/tests`: 44, `code/rust/wdp`: 33 |
| `Genesis Ongoing` | 94 | `atlas/ANA-000-ALEPH/levels`: 22, `src/omega_engine/tests`: 16, `code/rust/wdp`: 13, `src/omega_engine/wdp`: 11, `atlas/documentation/claims_and_dag`: 10, `atlas/ANA-004-WDP/docs`: 6 (repo-wide incl. `dag/`: 282 files) |
| `Primitive Difference` | 325 | `src/omega_engine/tests`: 48, `code/rust/core`: 33, `fm/lean/Aleph`: 31, `code/rust/checks`: 25, `code/rust/runtime`: 20, `atlas/ANA-000-ALEPH/levels`: 18 |
| `WIR` | 9 | See exact list below |
| `Witnessed Irreflexive Relation` | 26 | See exact list below |
| `WDP` | 1,171 | `src/omega_engine/tests`: 320, `src/omega_engine/wdp`: 226, `code/rust/wdp`: 208, `atlas/ANA-004-WDP/docs`: 62, `code/rust/checks`: 47, `fm/lean/Aleph`: 36 |

### Exact File Paths for `alpha_engine` (21 files)

- `atlas/ANA-000-ALEPH/docs/gen/cosmology_research_projects.md`
- `atlas/ANA-000-ALEPH/docs/gen/cosmology_source_index.tsv`
- `atlas/ANA-000-ALEPH/docs/gen/coverage_ledger.json`
- `atlas/ANA-000-ALEPH/docs/gen/epic_omega_codex_eschaton.md`
- `atlas/ANA-000-ALEPH/docs/gen/meta_theory_deep_research_report.md`
- `atlas/ANA-000-ALEPH/docs/gen/succession_and_duration.md`
- `atlas/ANA-004-WDP/docs/01_substantiated/legacy_observer_inventory.json`
- `atlas/ANA-004-WDP/paper_claim_ledger.md`
- `atlas/documentation/claims_and_dag/reconstruction_tfqm.tsv`
- `src/omega_engine/Cargo.lock`, `src/omega_engine/Cargo.toml`
- `src/omega_engine/alpha_engine/{Cargo.toml,bin/alpha.rs,engine.rs,lib.rs,proposer.rs,receipt.rs}`
- `src/omega_engine/tests/alpha_engine/{crosscheck.rs,driver_a.rs}`
- `src/omega_engine/tests/omega_contracts/math_contract_gate.rs`
- `src/omega_engine/tests/omega_woland/providers/post_caller_census.rs`

### Exact File Paths for `WIR` (9 files)

- `atlas/ANA-000-ALEPH/code/sn_single.py`
- `atlas/ANA-000-ALEPH/code/tests/test_sn_single.py`
- `atlas/ANA-000-ALEPH/docs/gen/03_what_is_primitive.md`
- `atlas/ANA-000-ALEPH/docs/gen/glossary.md`
- `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- `atlas/documentation/claims_and_dag/atlas_claim_map.yaml`
- `atlas/documentation/claims_and_dag/reconstruction_open.tsv`
- `fm/lean/Aleph/0.4.4.0.67.InvolutionPrimitiveTrial.lean`
- `src/omega_engine/woland/pinned_derivation_dag_17dab78b.json`

### Exact File Paths for `Witnessed Irreflexive Relation` (26 files)

- `atlas/ANA-000-ALEPH/code/gen/primitive_difference.py`
- `atlas/ANA-000-ALEPH/docs/gen/{03_what_is_primitive.md,cosmology_source_review.md,glossary.md}`
- `atlas/ANA-000-ALEPH/{foundational_dag.md,paper.md}`
- `atlas/ANA-000-ALEPH/lean4/AlephCore/{000_FoundationalEquivalences.lean,7.4.GenesisPrimitives.lean}`
- `atlas/ANA-000-ALEPH/levels/pregen/03_primitive_difference_cut_and_non_transitivity.md`
- `atlas/documentation/anomalon_cosmos/canonical_aleph_claim_crosswalk.tsv`
- `atlas/documentation/claims_and_dag/{atlas_claim_ledger.md,atlas_claim_map.yaml,reconstruction_tfqm.tsv}`
- `code/rust/checks/checks_g03/snf_retirement.rs`
- `code/rust/math/information_theory/distinction.rs`
- `fm/lean/Aleph/{0.0.0.0.1.Relation.lean,0.0.0.0.3.Obstruction.lean,0.0.2.0.0.PointedInitiality.lean,0.0.2.3.0.PrimDiff.lean,0.0.2.3.1.PrimitiveCore.lean,0.2.3.1.8.FiberDescentClassifier.lean,0.4.4.0.144.WirPrimitiveChecks.lean,1.1.0.0.119.NineReadings.lean,1.2.0.0.10.PrimitiveContact.lean}`
- `fm/lean/Math/Imported/CoordinateWiseAdditivity/PrimitiveDifference.lean`
- `omega_engine/moscow/govt/anomalon_councils/documentation/lexicon.yaml`

---

## Verified Duplication & Single-Owner Consolidation Map

| Pair Compared | Counts (SHA-256) | Inspected Cause of Difference | Consolidation Action |
| --- | --- | --- | --- |
| `fm/lean/Math/OmegaCodex` vs `fm/lean/Aleph/OmegaCodex` | A=4, B=4, **identical=4**, differing=0 | Exact byte-identical copies from Tranche 1 staging. | Ready for Tranche 1 deletion PR per `DELETION_LEDGER.md` (owner: `fm/lean/Aleph/OmegaCodex`). |
| `code/rust/core/ooutwire_primitives` vs `src/omega_engine/wdp/primitives` | A=74, B=64, identical=0, differing=62, onlyA=12, onlyB=2 | Sampled `mark.rs` differs only in `// Origin:` + `// Claim:` URN header lines. | Semantic diff all 62 shared files, select one canonical owner, re-export rather than copy. |
| `code/rust/wdp` vs `src/omega_engine/wdp` (`*genesis*.rs`) | A=25, B=24, identical=0, differing=24, onlyA=1 (`genesis_and_sn.rs`) | Sampled `genesis_refusal.rs` differs only in `// Origin:` header and an appended placeholder `l4_mutation_checks_*` test. | Consolidate into one canonical owner after checking all 24 diffs; reconcile `genesis_and_sn.rs`. |
| `atlas/ANA-004-WDP/lean4/WitnessedDifference` vs `fm/lean/Math/WitnessedDifference` | A=12, B=297, identical=0, differing=9, onlyA=3 (`AmplitudeBridge`, `EmpiricalModel`, `PacketAdapter`) | Real content drift (e.g., `ClassicalCorner.lean`: 24,195 B vs 9,625 B; `Composition.lean`: 11,653 B vs 7,711 B). All 12 `ANA-004-WDP` files directly/transitively import `Mathlib`. | Keep Mathlib-dependent modules fenced outside zero-Mathlib `fm/lean/Aleph`. Run `ExportIR.lean` declaration diff before moving zero-Mathlib modules from `fm/lean/Math/WitnessedDifference`. |

### Pre-Existing Build / Config Defects

- **`atlas/ANA-000-ALEPH/lean4/AlephCore/030_HostCommitmentsAndBoundary.lean:495`:** **Repaired** (`congrArg Fin.val h` → `Fin.mk.inj h`); `lake build AlephCore.«030_HostCommitmentsAndBoundary»` exited 0.
- **`atlas/ANA-000-ALEPH/lean4/AlephCore/4.0.ConstructiveSynthesis.lean:1952`:** Open (`Unknown identifier Idx3`; `Idx3` is declared at line 612 inside `namespace MinusOne`).
- **`fm/lean/lakefile.toml:989`:** `EmbeddedLimitsSource` points to a stale `atlas/papers/000_anomalon_cosmos/...` path (imported by `Aleph.«0.3.5.0.2.DecisionMemory»`); live file is `atlas/ANA-006-COGOPS/000_relational_reasoning_and_rsi_impossibility/lean4/EmbeddedLimits.lean`.
- **`code/rust/Cargo.toml`:** `default-members` lists `code_manipulation`, which is absent from workspace `members`.

---

## Final WDP → Aleph/AlephIR Merge Plan (Ordered Tranches)

1. **Tranche 1 (Lean `OmegaCodex`):** Execute verified `DELETION_LEDGER.md` removal of `fm/lean/Math/OmegaCodex/*` (4/4 byte-identical to `fm/lean/Aleph/OmegaCodex/*`).
2. **Tranche 2A (`WD2` Standalone & Triple-Copied Reasoning Core):** Reconcile `experiments/wd2_standalone/` (11 files) into `fm/lean/Aleph/1.1.0.0.198.FiniteDistinction.lean`, `atlas/ANA-004-WDP/docs/` (resolve missing `wd2_finite_distinction_carriers.md`), and `src/aleph` / `src/omega_engine/wdp`. Unify triple-copied `WitnessedReasoning.lean`, `ExecutableReasoning.lean`, `ReasoningAxioms.lean`, and `RefinementAxioms.lean` onto canonical `fm/lean/Aleph/1.1.3.0.*` owners (diffs are 3–19 import/provenance lines only).
3. **Tranche 2B (Lean `Imported`, `WitnessedDifference`, `Math/Reasoning`, & `Derivations/Reasoning`):** Run `fm/lean/AlephIR/ExportIR.lean` + `src/alephir` declaration-level duplicate/axiom census over all remaining uncompiled zero-Mathlib modules in `fm/lean/Math/Imported/` (6 files), `fm/lean/Math/WitnessedDifference/` (297 files), `fm/lean/Math/Reasoning/` (96 files), `fm/lean/Derivations/Reasoning/` (49 files), and `atlas/ANA-000-ALEPH/lean4/AlephCore/` (37 files). Migrate only zero-Mathlib, single-owner modules into `fm/lean/Aleph`, keeping Mathlib-dependent `ANA-004-WDP` files fenced. Repoint `fm/lean/lakefile.toml:989` (`EmbeddedLimitsSource`) to `atlas/ANA-006-COGOPS/000_relational_reasoning_and_rsi_impossibility/lean4/EmbeddedLimits.lean`.
4. **Tranche 3 (Rust Single-Owner Consolidation — Primitives, Genesis, and Reasoning):** Reconcile the 62 differing primitive modules, 24 differing `genesis_*.rs` modules (`+ genesis_and_sn.rs`), and 21 active Rust reasoning files (`reasoning_kernel.rs`, `witnessed_reasoning.rs` + distinct `standalone_calculi/witnessed_reasoning.rs`, `witnessed_reasoning_replay.rs`, `cert_reasoning_gates.rs`, `reasoning_density.rs`, `reasoning_gates_stage8.rs`, tests) across `code/rust/` and `src/omega_engine/`. Resolve `src/review/reasoning__mcts.rs` (byte-identical to archive `mcts.rs`). Migrate finite kernel / WD2 / witnessed-reasoning logic onto `src/aleph` (or one shared crate) with zero copied files.
5. **Tranche 4 (Executable Parity Expansion):** Expand the JSONL differential corpus between `src/aleph` (`aleph-check.exe`) and `atlas/ANA-000-ALEPH/lean4` (`aleph-lean-check.exe`) beyond the current 229 cases (54 fixtures + 50 baseline random + 125 large-carrier fuzz up to `n = 64`) as each tranche lands.

---

### Closely Related Research Programs and Likely Next Candidates for Aleph and AlephIR Merge

1. **DDC:** `code\rust\wdp\ddc`, `code\rust\wdp\bin\dda_gate.rs`, `code\rust\wdp\bin\ddc_parse.rs`, `src\omega_engine\wdp\ddc`, `src\omega_engine\type\ddc_op.rs`, `src\omega_engine\wdp\bin\omega_coda_cli.rs`
   - 1a. Paper: `atlas\ANA-080-DDC`
2. **Prime Algos:** `code\rust\wdp\prime_algos`, `src\omega_engine\wdp\prime_algos`
   - Paper: `atlas\ANA-081-PRIME-ALGOS`
3. **CODA:** `code\rust\wdp\coda`, `src\omega_engine\wdp\coda`, `src\omega_engine\state`
   - Papers: `atlas\ANA-100-CODA`, `atlas\ANA-101-CODA-A`, `atlas\ANA-102-CODA-Q`, `atlas\ANA-103-CODA-CS-Q`, `atlas\ANA-104-CODA-CS`, `atlas\ANA-105-CODA-OR`, `atlas\ANA-106-CODA-MUR`, `atlas\ANA-107-CODA-FDA`, `atlas\ANA-108-CODA-FOC`, `atlas\ANA-109-CODA-GTLA`, `atlas\ANA-110-CODA-PRIM-AXIOMATICS`
4. **LGGR:** `fm\lean\Math\LGGR`

### 3.2 Repo-Wide Term Inventory (12 Canonical Roots)

Roots scanned: `src`, `code/rust`, `fm/lean/Aleph`, `fm/lean/AlephIR`, `fm/lean/Math/WitnessedDifference`, `fm/lean/Math/Imported`, `fm/lean/Math/OmegaCodex`, `fm/lean/Derivations`, `atlas/ANA-000-ALEPH`, `atlas/ANA-004-WDP`, `atlas/documentation`, `omega_engine`.

| Term | Files Matched | Top Directory Groups |
| --- | ---: | --- |
| `alpha_engine` | 21 | `atlas/ANA-000-ALEPH/docs`: 6, `src/omega_engine/alpha_engine`: 6, `src/omega_engine/tests`: 4, `atlas/ANA-004-WDP/docs`: 1, `atlas/ANA-004-WDP/paper_claim_ledger.md`: 1, `atlas/documentation/claims_and_dag`: 1 |
| `Aleph` | 1,212 | `fm/lean/Aleph`: 869, `fm/lean/Math`: 76, `atlas/ANA-000-ALEPH/docs`: 40, `fm/lean/Derivations`: 29, `atlas/ANA-000-ALEPH/lean4`: 28, `omega_engine/alephir/tests`: 23 |
| `AlephIR` | 90 | `atlas/ANA-000-ALEPH/docs`: 24, `omega_engine/alephir/aleph_ir`: 13, `omega_engine/alephir/tests`: 9, `omega_engine/alephir/experiments`: 8, `atlas/ANA-000-ALEPH/lean4`: 7, `fm/lean/AlephIR`: 5 |
| `AlephCore` | 60 | `atlas/ANA-000-ALEPH/lean4`: 30, `atlas/ANA-000-ALEPH/docs`: 12, `atlas/ANA-000-ALEPH/archive_historical`: 4, `atlas/ANA-000-ALEPH/anhyp_crosswalk.md`: 1, `omega_engine/alephir/aleph_ir`: 1, `fm/lean/Aleph`: 1 |
| `U0` | 98 | `fm/lean/Aleph`: 43, `atlas/documentation/claims_and_dag`: 15, `code/rust/math`: 7, `code/rust/wdp`: 4, `src/omega_engine/tests`: 4, `src/omega_engine/wdp`: 4 |
| `U1` | 327 | `fm/lean/Aleph`: 263, `src/omega_engine/tests`: 9, `atlas/documentation/claims_and_dag`: 8, `code/rust/math`: 6, `code/rust/wdp`: 4, `code/rust/checks`: 3 |
| `Genesis` | 671 | `code/rust/core`: 95, `fm/lean/Aleph`: 93, `src/omega_engine/wdp`: 78, `atlas/ANA-000-ALEPH/levels`: 55, `src/omega_engine/tests`: 44, `code/rust/wdp`: 33 |
| `Genesis Ongoing` | 94 | `atlas/ANA-000-ALEPH/levels`: 22, `src/omega_engine/tests`: 16, `code/rust/wdp`: 13, `src/omega_engine/wdp`: 11, `atlas/documentation/claims_and_dag`: 10, `atlas/ANA-004-WDP/docs`: 6 (repo-wide incl. `dag/`: 282 files) |
| `Primitive Difference` | 325 | `src/omega_engine/tests`: 48, `code/rust/core`: 33, `fm/lean/Aleph`: 31, `code/rust/checks`: 25, `code/rust/runtime`: 20, `atlas/ANA-000-ALEPH/levels`: 18 |
| `WIR` | 9 | See exact list below |
| `Witnessed Irreflexive Relation` | 26 | See exact list below |
| `WDP` | 1,171 | `src/omega_engine/tests`: 320, `src/omega_engine/wdp`: 226, `code/rust/wdp`: 208, `atlas/ANA-004-WDP/docs`: 62, `code/rust/checks`: 47, `fm/lean/Aleph`: 36 |

### Exact File Paths for `alpha_engine` (21 files)

- `atlas/ANA-000-ALEPH/docs/gen/cosmology_research_projects.md`
- `atlas/ANA-000-ALEPH/docs/gen/cosmology_source_index.tsv`
- `atlas/ANA-000-ALEPH/docs/gen/coverage_ledger.json`
- `atlas/ANA-000-ALEPH/docs/gen/epic_omega_codex_eschaton.md`
- `atlas/ANA-000-ALEPH/docs/gen/meta_theory_deep_research_report.md`
- `atlas/ANA-000-ALEPH/docs/gen/succession_and_duration.md`
- `atlas/ANA-004-WDP/docs/01_substantiated/legacy_observer_inventory.json`
- `atlas/ANA-004-WDP/paper_claim_ledger.md`
- `atlas/documentation/claims_and_dag/reconstruction_tfqm.tsv`
- `src/omega_engine/Cargo.lock`, `src/omega_engine/Cargo.toml`
- `src/omega_engine/alpha_engine/{Cargo.toml,bin/alpha.rs,engine.rs,lib.rs,proposer.rs,receipt.rs}`
- `src/omega_engine/tests/alpha_engine/{crosscheck.rs,driver_a.rs}`
- `src/omega_engine/tests/omega_contracts/math_contract_gate.rs`
- `src/omega_engine/tests/omega_woland/providers/post_caller_census.rs`

### Exact File Paths for `WIR` (9 files)

- `atlas/ANA-000-ALEPH/code/sn_single.py`
- `atlas/ANA-000-ALEPH/code/tests/test_sn_single.py`
- `atlas/ANA-000-ALEPH/docs/gen/03_what_is_primitive.md`
- `atlas/ANA-000-ALEPH/docs/gen/glossary.md`
- `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- `atlas/documentation/claims_and_dag/atlas_claim_map.yaml`
- `atlas/documentation/claims_and_dag/reconstruction_open.tsv`
- `fm/lean/Aleph/0.4.4.0.67.InvolutionPrimitiveTrial.lean`
- `src/omega_engine/woland/pinned_derivation_dag_17dab78b.json`

### Exact File Paths for `Witnessed Irreflexive Relation` (26 files)

- `atlas/ANA-000-ALEPH/code/gen/primitive_difference.py`
- `atlas/ANA-000-ALEPH/docs/gen/{03_what_is_primitive.md,cosmology_source_review.md,glossary.md}`
- `atlas/ANA-000-ALEPH/{foundational_dag.md,paper.md}`
- `atlas/ANA-000-ALEPH/lean4/AlephCore/{000_FoundationalEquivalences.lean,7.4.GenesisPrimitives.lean}`
- `atlas/ANA-000-ALEPH/levels/pregen/03_primitive_difference_cut_and_non_transitivity.md`
- `atlas/documentation/anomalon_cosmos/canonical_aleph_claim_crosswalk.tsv`
- `atlas/documentation/claims_and_dag/{atlas_claim_ledger.md,atlas_claim_map.yaml,reconstruction_tfqm.tsv}`
- `code/rust/checks/checks_g03/snf_retirement.rs`
- `code/rust/math/information_theory/distinction.rs`
- `fm/lean/Aleph/{0.0.0.0.1.Relation.lean,0.0.0.0.3.Obstruction.lean,0.0.2.0.0.PointedInitiality.lean,0.0.2.3.0.PrimDiff.lean,0.0.2.3.1.PrimitiveCore.lean,0.2.3.1.8.FiberDescentClassifier.lean,0.4.4.0.144.WirPrimitiveChecks.lean,1.1.0.0.119.NineReadings.lean,1.2.0.0.10.PrimitiveContact.lean}`
- `fm/lean/Math/Imported/CoordinateWiseAdditivity/PrimitiveDifference.lean`
- `omega_engine/moscow/govt/anomalon_councils/documentation/lexicon.yaml`

---

### 3.3 Related Research Programs (Next Merge Candidates)

1. **DDC:** `code\rust\wdp\ddc`, `code\rust\wdp\bin\dda_gate.rs`, `code\rust\wdp\bin\ddc_parse.rs`, `src\omega_engine\wdp\ddc`, `src\omega_engine\type\ddc_op.rs`, `src\omega_engine\wdp\bin\omega_coda_cli.rs`
   - 1a. Paper: `atlas\ANA-080-DDC`
2. **Prime Algos:** `code\rust\wdp\prime_algos`, `src\omega_engine\wdp\prime_algos`
   - Paper: `atlas\ANA-081-PRIME-ALGOS`
3. **CODA:** `code\rust\wdp\coda`, `src\omega_engine\wdp\coda`, `src\omega_engine\state`
   - Papers: `atlas\ANA-100-CODA`, `atlas\ANA-101-CODA-A`, `atlas\ANA-102-CODA-Q`, `atlas\ANA-103-CODA-CS-Q`, `atlas\ANA-104-CODA-CS`, `atlas\ANA-105-CODA-OR`, `atlas\ANA-106-CODA-MUR`, `atlas\ANA-107-CODA-FDA`, `atlas\ANA-108-CODA-FOC`, `atlas\ANA-109-CODA-GTLA`, `atlas\ANA-110-CODA-PRIM-AXIOMATICS`
4. **LGGR:** `fm\lean\Math\LGGR`

---

## 4. Verified Duplication & Single-Owner Consolidation Map + Tranches 1–4 Plan

| Pair Compared | Counts (SHA-256) | Inspected Cause of Difference | Consolidation Action |
| --- | --- | --- | --- |
| `fm/lean/Math/OmegaCodex` vs `fm/lean/Aleph/OmegaCodex` | A=4, B=4, **identical=4**, differing=0 | Exact byte-identical copies from Tranche 1 staging. | Ready for Tranche 1 deletion PR per `DELETION_LEDGER.md` (owner: `fm/lean/Aleph/OmegaCodex`). |
| `code/rust/core/ooutwire_primitives` vs `src/omega_engine/wdp/primitives` | A=74, B=64, identical=0, differing=62, onlyA=12, onlyB=2 | Sampled `mark.rs` differs only in `// Origin:` + `// Claim:` URN header lines. | Semantic diff all 62 shared files, select one canonical owner, re-export rather than copy. |
| `code/rust/wdp` vs `src/omega_engine/wdp` (`*genesis*.rs`) | A=25, B=24, identical=0, differing=24, onlyA=1 (`genesis_and_sn.rs`) | Sampled `genesis_refusal.rs` differs only in `// Origin:` header and an appended placeholder `l4_mutation_checks_*` test. | Consolidate into one canonical owner after checking all 24 diffs; reconcile `genesis_and_sn.rs`. |
| `atlas/ANA-004-WDP/lean4/WitnessedDifference` vs `fm/lean/Math/WitnessedDifference` | A=12, B=297, identical=0, differing=9, onlyA=3 (`AmplitudeBridge`, `EmpiricalModel`, `PacketAdapter`) | Real content drift (e.g., `ClassicalCorner.lean`: 24,195 B vs 9,625 B; `Composition.lean`: 11,653 B vs 7,711 B). All 12 `ANA-004-WDP` files directly/transitively import `Mathlib`. | Keep Mathlib-dependent modules fenced outside zero-Mathlib `fm/lean/Aleph`. Run `ExportIR.lean` declaration diff before moving zero-Mathlib modules from `fm/lean/Math/WitnessedDifference`. |

### Pre-Existing Build / Config Defects

- **`atlas/ANA-000-ALEPH/lean4/AlephCore/030_HostCommitmentsAndBoundary.lean:495`:** **Repaired** (`congrArg Fin.val h` → `Fin.mk.inj h`); `lake build AlephCore.«030_HostCommitmentsAndBoundary»` exited 0.
- **`atlas/ANA-000-ALEPH/lean4/AlephCore/4.0.ConstructiveSynthesis.lean:1952`:** Open (`Unknown identifier Idx3`; `Idx3` is declared at line 612 inside `namespace MinusOne`).
- **`fm/lean/lakefile.toml:989`:** `EmbeddedLimitsSource` points to a stale `atlas/papers/000_anomalon_cosmos/...` path (imported by `Aleph.«0.3.5.0.2.DecisionMemory»`); live file is `atlas/ANA-006-COGOPS/000_relational_reasoning_and_rsi_impossibility/lean4/EmbeddedLimits.lean`.
- **`code/rust/Cargo.toml`:** `default-members` lists `code_manipulation`, which is absent from workspace `members`.

---

## Final WDP → Aleph/AlephIR Merge Plan (Ordered Tranches)

1. **Tranche 1 (Lean `OmegaCodex`):** Execute verified `DELETION_LEDGER.md` removal of `fm/lean/Math/OmegaCodex/*` (4/4 byte-identical to `fm/lean/Aleph/OmegaCodex/*`).
2. **Tranche 2A (`WD2` Standalone & Triple-Copied Reasoning Core):** Reconcile `experiments/wd2_standalone/` (11 files) into `fm/lean/Aleph/1.1.0.0.198.FiniteDistinction.lean`, `atlas/ANA-004-WDP/docs/` (resolve missing `wd2_finite_distinction_carriers.md`), and `src/aleph` / `src/omega_engine/wdp`. Unify triple-copied `WitnessedReasoning.lean`, `ExecutableReasoning.lean`, `ReasoningAxioms.lean`, and `RefinementAxioms.lean` onto canonical `fm/lean/Aleph/1.1.3.0.*` owners (diffs are 3–19 import/provenance lines only).
3. **Tranche 2B (Lean `Imported`, `WitnessedDifference`, `Math/Reasoning`, & `Derivations/Reasoning`):** Run `fm/lean/AlephIR/ExportIR.lean` + `src/alephir` declaration-level duplicate/axiom census over all remaining uncompiled zero-Mathlib modules in `fm/lean/Math/Imported/` (6 files), `fm/lean/Math/WitnessedDifference/` (297 files), `fm/lean/Math/Reasoning/` (96 files), `fm/lean/Derivations/Reasoning/` (49 files), and `atlas/ANA-000-ALEPH/lean4/AlephCore/` (37 files). Migrate only zero-Mathlib, single-owner modules into `fm/lean/Aleph`, keeping Mathlib-dependent `ANA-004-WDP` files fenced. Repoint `fm/lean/lakefile.toml:989` (`EmbeddedLimitsSource`) to `atlas/ANA-006-COGOPS/000_relational_reasoning_and_rsi_impossibility/lean4/EmbeddedLimits.lean`.
4. **Tranche 3 (Rust Single-Owner Consolidation — Primitives, Genesis, and Reasoning):** Reconcile the 62 differing primitive modules, 24 differing `genesis_*.rs` modules (`+ genesis_and_sn.rs`), and 21 active Rust reasoning files (`reasoning_kernel.rs`, `witnessed_reasoning.rs` + distinct `standalone_calculi/witnessed_reasoning.rs`, `witnessed_reasoning_replay.rs`, `cert_reasoning_gates.rs`, `reasoning_density.rs`, `reasoning_gates_stage8.rs`, tests) across `code/rust/` and `src/omega_engine/`. Resolve `src/review/reasoning__mcts.rs` (byte-identical to archive `mcts.rs`). Migrate finite kernel / WD2 / witnessed-reasoning logic onto `src/aleph` (or one shared crate) with zero copied files.
5. **Tranche 4 (Executable Parity Expansion):** Expand the JSONL differential corpus between `src/aleph` (`aleph-check.exe`) and `atlas/ANA-000-ALEPH/lean4` (`aleph-lean-check.exe`) beyond the current 229 cases (54 fixtures + 50 baseline random + 125 large-carrier fuzz up to `n = 64`) as each tranche lands.

---

### Closely Related Research Programs and Likely Next Candidates for Aleph and AlephIR Merge

1. **DDC:** `code\rust\wdp\ddc`, `code\rust\wdp\bin\dda_gate.rs`, `code\rust\wdp\bin\ddc_parse.rs`, `src\omega_engine\wdp\ddc`, `src\omega_engine\type\ddc_op.rs`, `src\omega_engine\wdp\bin\omega_coda_cli.rs`
   - 1a. Paper: `atlas\ANA-080-DDC`
2. **Prime Algos:** `code\rust\wdp\prime_algos`, `src\omega_engine\wdp\prime_algos`
   - Paper: `atlas\ANA-081-PRIME-ALGOS`
3. **CODA:** `code\rust\wdp\coda`, `src\omega_engine\wdp\coda`, `src\omega_engine\state`
   - Papers: `atlas\ANA-100-CODA`, `atlas\ANA-101-CODA-A`, `atlas\ANA-102-CODA-Q`, `atlas\ANA-103-CODA-CS-Q`, `atlas\ANA-104-CODA-CS`, `atlas\ANA-105-CODA-OR`, `atlas\ANA-106-CODA-MUR`, `atlas\ANA-107-CODA-FDA`, `atlas\ANA-108-CODA-FOC`, `atlas\ANA-109-CODA-GTLA`, `atlas\ANA-110-CODA-PRIM-AXIOMATICS`
4. **LGGR:** `fm\lean\Math\LGGR`

### 4.1 Ordered Merge Tranches

1. **Tranche 1 (Lean `OmegaCodex`):** Execute verified `DELETION_LEDGER.md` removal of `fm/lean/Math/OmegaCodex/*` (4/4 byte-identical to `fm/lean/Aleph/OmegaCodex/*`).
2. **Tranche 2A (`WD2` Standalone & Triple-Copied Reasoning Core):** Reconcile `experiments/wd2_standalone/` (11 files) into `fm/lean/Aleph/1.1.0.0.198.FiniteDistinction.lean`, `atlas/ANA-004-WDP/docs/` (resolve missing `wd2_finite_distinction_carriers.md`), and `src/aleph` / `src/omega_engine/wdp`. Unify triple-copied `WitnessedReasoning.lean`, `ExecutableReasoning.lean`, `ReasoningAxioms.lean`, and `RefinementAxioms.lean` onto canonical `fm/lean/Aleph/1.1.3.0.*` owners (diffs are 3–19 import/provenance lines only).
3. **Tranche 2B (Lean `Imported`, `WitnessedDifference`, `Math/Reasoning`, & `Derivations/Reasoning`):** Run `fm/lean/AlephIR/ExportIR.lean` + `src/alephir` declaration-level duplicate/axiom census over all remaining uncompiled zero-Mathlib modules in `fm/lean/Math/Imported/` (6 files), `fm/lean/Math/WitnessedDifference/` (297 files), `fm/lean/Math/Reasoning/` (96 files), `fm/lean/Derivations/Reasoning/` (49 files), and `atlas/ANA-000-ALEPH/lean4/AlephCore/` (37 files). Migrate only zero-Mathlib, single-owner modules into `fm/lean/Aleph`, keeping Mathlib-dependent `ANA-004-WDP` files fenced. Repoint `fm/lean/lakefile.toml:989` (`EmbeddedLimitsSource`) to `atlas/ANA-006-COGOPS/000_relational_reasoning_and_rsi_impossibility/lean4/EmbeddedLimits.lean`.
4. **Tranche 3 (Rust Single-Owner Consolidation — Primitives, Genesis, and Reasoning):** Reconcile the 62 differing primitive modules, 24 differing `genesis_*.rs` modules (`+ genesis_and_sn.rs`), and 21 active Rust reasoning files (`reasoning_kernel.rs`, `witnessed_reasoning.rs` + distinct `standalone_calculi/witnessed_reasoning.rs`, `witnessed_reasoning_replay.rs`, `cert_reasoning_gates.rs`, `reasoning_density.rs`, `reasoning_gates_stage8.rs`, tests) across `code/rust/` and `src/omega_engine/`. Resolve `src/review/reasoning__mcts.rs` (byte-identical to archive `mcts.rs`). Migrate finite kernel / WD2 / witnessed-reasoning logic onto `src/aleph` (or one shared crate) with zero copied files.
5. **Tranche 4 (Executable Parity Expansion):** Expand the JSONL differential corpus between `src/aleph` (`aleph-check.exe`) and `atlas/ANA-000-ALEPH/lean4` (`aleph-lean-check.exe`) beyond the current 229 cases (54 fixtures + 50 baseline random + 125 large-carrier fuzz up to `n = 64`) as each tranche lands.

### 4.2 `experiments/wd2_standalone` & Rust/Lean Reasoning Fusion Requirements

This section adds `experiments/wd2_standalone` (11 files), all tracked Lean reasoning files (170 in-scope + 2 excluded external false positives), and all tracked Rust reasoning files (40 files) directly into the EPIC000 WDP → Aleph/AlephIR fusion scope.

#### `experiments/wd2_standalone` (11 files)

| File | Bytes | Fusion Target / Status |
|---|---:|---|
| `Census.lean` | 213 | Zero `Mathlib`, zero `Classical.choice`, zero `sorry`/`axiom`; reconcile against `fm/lean/Aleph/1.1.0.0.198.FiniteDistinction.lean` |
| `FiniteDistinction.lean` | 4,545 | Zero `Mathlib`, zero `Classical.choice`, zero `sorry`/`axiom`; subset/earlier draft of `fm/lean/Aleph/1.1.0.0.198.FiniteDistinction.lean` (35,740 B) |
| `wd2_finite_distinction_carriers.md` | 17,054 | Prose missing from `atlas/ANA-004-WDP/docs/01_substantiated/` (which currently holds `.tex` + companion docs) |
| `wd2_claim_ledger.md`, `wd2_change_log.md`, `wd2_finite_distinction_carriers_and_history_escape_claim_ledger.md` | 7,480 | Reconcile into `atlas/ANA-004-WDP` claim ledger & change log |
| `witnessed_reasoning_calculus.md`, `witnessed_reasoning_execution.md` | 21,471 | Reconcile with `atlas/ANA-004-WDP/docs/01_substantiated/executable_reasoning_*.md` and `fm/lean/Aleph/1.1.3.0.*` |
| `code/deposit_paths.py`, `code/finite_distinction.py`, `code/tests/test_proved_rows.py` | 14,203 | Reference finite model & tests; mirror key finite WD2 invariants in `src/aleph` / differential fixtures during Tranche 2A |

#### Lean Reasoning Files (170 In-Scope + 2 Excluded External)

| Group | Files | Scan / Diff Evidence | Consolidation Disposition |
|---|---:|---|---|
| `fm/lean/Aleph/{1.1.0.0.20.EngineReasoningGates,1.1.3.0.0.WitnessedReasoning,1.1.3.0.1.ExecutableReasoning,1.1.3.0.2.ReasoningAxioms,1.1.3.0.3.RefinementAxioms}.lean` | 4 (+1 adj.) | Canonical zero-Mathlib owners | Keep as single canonical owner |
| `fm/lean/Math/WitnessedDifference/{WitnessedReasoning,ExecutableReasoning}.lean` | 2 | Differ from `Aleph/1.1.3.0.*` by 14 and 19 import/provenance lines only | Retire duplicates onto `fm/lean/Aleph/1.1.3.0.*` (Tranche 2A) |
| `atlas/ANA-300-TFQM/lean4/{WitnessedReasoning,ExecutableReasoning,ReasoningAxioms,RefinementAxioms}.lean` | 3 (+1 adj.) | Differ from `Aleph/1.1.3.0.*` by 3 lines each (import path / `import Init` position) | Point callers to `fm/lean/Aleph/1.1.3.0.*` (Tranche 2A) |
| `fm/lean/Math/Reasoning/` (top-level + `GradeOne/` + `GradeTwo/`) | 96 | `0` `Mathlib`, `0` `Classical.choice`, `0` `sorry`, `0` `axiom` | Export & deduplicate via `ExportIR.lean` + `aleph-ir`; absorb zero-Mathlib single-owner modules into `fm/lean/Aleph` (Tranche 2B) |
| `fm/lean/Derivations/Reasoning/` (`AgentFour/` + `GradeOne/` + top-level) | 49 | `0` `Mathlib`, `0` `sorry`, `0` `axiom`; 1 `Classical.choice` hit in `FiniteReaders.lean:104` is an axiom-audit check string | Export & deduplicate via `ExportIR.lean` + `aleph-ir`; absorb into `fm/lean/Aleph` (Tranche 2B) |
| `atlas/ANA-006-COGOPS/000_relational_reasoning_and_rsi_impossibility/lean4/` | 15 | Contains live `EmbeddedLimits.lean` (target for stale `fm/lean/lakefile.toml:989`) | Keep paper-scoped; repoint `EmbeddedLimitsSource` in `fm/lean/lakefile.toml:989` |
| `atlas/ANA-200-SR-GR/lean4/Reasoning/WalkHolonomy.lean` | 1 | Paper-scoped companion (`Reasoning.WalkHolonomy` already indexed in `.olean` run) | Keep paper-scoped; deduplicate against `Aleph` |
| `fm/lean/External/cslib-frontier-main/.../Reasonable.lean` | 2 | Substring false positive (`Reasonable`) | Excluded external dependency |

#### Rust Reasoning Files (40 Tracked `.rs` Files)

| Group | Files | Diff / Role Evidence | Consolidation Disposition |
|---|---:|---|---|
| `code/rust/core/types/reasoning_kernel.rs` ↔ `src/omega_engine/type/reasoning_kernel.rs` | 2 | 2-line diff (`// Origin:` header only) | Single canonical owner + re-export (Tranche 3) |
| `code/rust/wdp/witnessed_reasoning.rs` ↔ `src/omega_engine/wdp/witnessed_reasoning.rs` | 2 | 118-line diff (`// Origin:`/`// Claim:` + placeholder test in `src/omega_engine/wdp/`) | Consolidate onto one owner (Tranche 3) |
| `code/rust/wdp/standalone_calculi/witnessed_reasoning.rs` | 1 | **Distinct module** (31,641 B, 860 lines, 46 pub items; zero common top-level names with root `witnessed_reasoning.rs`, port of `witnessed_reasoning.py`) | Triage into `src/aleph` or dedicated `witnessed_reasoning_calculus` module without overwriting root `witnessed_reasoning.rs` |
| `code/rust/wdp/witnessed_reasoning_replay.rs` ↔ `src/omega_engine/wdp/witnessed_reasoning_replay.rs` (+ 2 `examples/` copies) | 4 | 118-line diff (`// Origin:`/`// Claim:` + placeholder test) | Consolidate onto one owner (Tranche 3) |
| `code/rust/solvers/cert_reasoning_gates.rs` ↔ `src/omega_engine/solver/cert_reasoning_gates.rs` | 2 | 2-line diff (`// Origin:` only across 141 KB!) | Single canonical owner + re-export (Tranche 3) |
| `code/rust/runtime/runtime/quantum/reasoning_density.rs` ↔ `src/omega_engine/engine/quantum/reasoning_density.rs` | 2 | 4-line diff (`engine_types`→`r#type` + `// Origin:`) | Single canonical owner + re-export (Tranche 3) |
| `code/rust/math/information_theory/information/reasoning_gates_stage8.rs` + 7 test files across `code/rust/checks/` and `src/omega_engine/tests/` | 8 | Active tests/gates mirroring reasoning modules | Align imports to single canonical owner (Tranche 3) |
| `src/review/reasoning__mcts.rs` | 1 | SHA `14d927231896`, **byte-identical** to archived `0_omega_engine_archive/.../mcts.rs` | Triage retirement vs archive pointer (Tranche 3) |
| `0_omega_engine_archive/omega_engine_v0.0.2/ascent/engine/reasoning/*` (+ `reasoning_trace.rs`) | 13 | Frozen historical archive | Read-only archive (do not fuse) |
| `atlas/ANA-006-COGOPS/000_relational_reasoning_and_rsi_impossibility/.../*.rs` | 5 | Paper-scoped companion Rust sources | Keep paper-scoped |

---

## 5. `ExportIR.lean` & `aleph-ir` Declaration-Level Deduplication Census

- **Exporter:** `fm/lean/AlephIR/ExportIR.lean --pairs` (version-matched Lean `4.35.0` and `4.33.0`, proof bodies omitted per default policy).
- **Ingest & analysis engine:** `src/alephir/target/debug/aleph-ir.exe` (`ingest`, `backfill`, `analyze-families`), SQLite `PRAGMA user_version = 4`.
- **Primary 912-shard export (`Aleph`, `WitnessedDifference`, `Imported`, `OmegaCodex`):** `348.66s` across `16` batches (`batch_failures=0`, `receipt_outcomes={'emitted': 912}`, `non_json_stderr=0`).
- **Additional 9-shard reasoning export (`Reasoning`: 5 shards, `WdpReasoning`: 4 shards):** `352` declarations exported (`322` `4.33.0` + `30` `4.35.0`, `1,810` new unique DAG nodes, `0` failures) → **`921` total `.olean` shards indexed**.
- **Database totals (all 921 shards):** `62,994` active declarations, `1,256,785` hash-consed `expr_node` rows, `858` module builds, `missing_sig_decls = 0`, `index_coverage_complete = true`.
- **`aleph-ir analyze-families` (pre-reasoning 912-shard run, `--limit 200`):** outcome `accepted`, `200` clusters returned (limit cap) in each of `exact_expression_clusters`, `shared_body_clusters`, `exact_type_clusters`, `stripped_type_clusters`, and `coercion_stripped_clusters`.

### 5.1 Compiled `.olean` Coverage vs On-Disk `.lean` Sources

| Root | On-Disk `.lean` | Exported `.olean` | Toolchain Split | Ingested Modules | Active Declarations | Kind Breakdown |
|---|---:|---:|---|---:|---:|---|
| `Aleph` | 1,177 | 848 | `4.35.0:147, 4.33.0:701` | 796 | 57,943 | def:28071, theorem:23376, ctor:3305, recursor:1596, inductive:1595 |
| `WitnessedDifference` | 297 | 58 | `4.33.0:36, 4.35.0:22` | 51 | 4,128 | def:1911, theorem:1902, ctor:153, inductive:81, recursor:81 |
| `Imported` | 6 | 2 | `4.33.0:1, 4.35.0:1` | 2 | 208 | def:100, theorem:90, inductive:6, ctor:6, recursor:6 |
| `OmegaCodex` | 4 | 4 | `4.33.0:4` | 4 | 363 | theorem:200, def:145, inductive:6, ctor:6, recursor:6 |
| `Reasoning` | 96 | 5 | `4.33.0:4, 4.35.0:1` | 3 | 121 | def:68, theorem:41, ctor:6, inductive:3, recursor:3 |
| `WdpReasoning` | 4 | 4 | `4.33.0:4` | 2 | 231 | def:118, theorem:68, ctor:19, inductive:13, recursor:13 |

> Coverage note: `.olean` shards cover the pre-built subset of `fm/lean` plus newly built `AnomalonCosmosMathWDCore` and `LpCochains`. Uncompiled `.lean` files on disk are **not** included in this declaration-level census.

### 5.2 Cross-Root Duplicate & Collision Summary (Auto-Generated Boilerplate Excluded)

| Check | Total Clusters / Collisions | `Aleph` ∩ `WD` | `Aleph` ∩ `WdpReasoning` | `Aleph` ∩ `Reasoning` | `Aleph` ∩ `OmegaCodex` | `Aleph` ∩ `Imported` | `WD` ∩ `Imported` |
|---|---:|---:|---:|---:|---:|---:|---:|
| Exact `type_key` (size ≤ 100) | 612 | 458 | 132 | 10 | 18 | 6 | 2 |
| Exact `exact_key` (with body, size ≤ 100) | 245 | 170 | 67 | 5 | 6 | 2 | 0 |
| Structural `skeleton_key` (size ≤ 50) | 593 | 443 | 132 | 6 | 15 | 6 | 2 |

- **Full-name multi-module collisions:** `1,400` total (`543` cross-root).
- **Cross-root leaf-name collisions with `Aleph` (len ≥ 6, non-generic):** `572`.
- **Within-corpus theorem `type_key` clusters (non-boilerplate):** `905` clusters covering `1,965` theorem declarations.
- **Within-corpus exact body clusters (`exact_key`):** `944` clusters covering `2,734` declarations.
- **Explicit `axiom` declarations (`kind = 'axiom'`):** `0`.

### 5.3 Sample Cross-Root Exact `type_key` Matches (First 12)

| Key | Size | Roots | Sample Members |
|---|---:|---|---|
| `0e5dc9a97dad73f4` | 24 | `Aleph,Imported,WitnessedDifference` | `Aleph.0.0.0.0.2.Reports::Aleph.Report.Admission (def)`; `Aleph.0.0.0.0.2.Reports::Aleph.Report.Demand (def)`; `Aleph.0.0.0.0.2.Reports::Aleph.Report.Report (def)`; `Aleph.0.0.0.0.6.TeachingInterface::Aleph.Teaching.Comparison (def)` |
| `778e803d7531a298` | 59 | `Aleph,WitnessedDifference` | `Aleph.0.0.1.0.0.PointedRelations::Aleph.PointedRelations.PtdRel (inductive)`; `Aleph.0.0.2.3.1.PrimitiveCore::PrimitiveCore.Setting (inductive)`; `Aleph.0.0.2.5.0.UnnamedStructure::Unnamed.Unpointed (inductive)`; `Aleph.0.0.2.5.6.Yardstick::UnnamedStructure.C1.PointedBill (def)` |
| `11c99ed6ef32cbb2` | 43 | `Aleph,WitnessedDifference` | `Aleph.0.0.0.0.1.Relation::Aleph.Relation.directed (def)`; `Aleph.0.0.1.0.0.PointedRelations::Aleph.PointedRelations.D2 (def)`; `Aleph.0.0.1.0.0.PointedRelations::Aleph.PointedRelations.S2 (def)`; `Aleph.0.0.1.1.0.BooleanDifference::Aleph.BooleanDifference.S2 (def)` |
| `09a03d7544a1e37c` | 42 | `Aleph,WitnessedDifference` | `Aleph.0.0.0.0.0.MinusOne::Aleph.MinusOne.BitTok (inductive)`; `Aleph.0.0.0.0.0.MinusOne::Aleph.MinusOne.Port (inductive)`; `Aleph.0.0.0.0.1.Relation::Aleph.Relation.On (def)`; `Aleph.0.0.0.0.1.Relation::Aleph.Relation.Witnessed (inductive)` |
| `e10666d98476c333` | 32 | `Aleph,WitnessedDifference` | `Aleph.0.0.1.2.0.Apartness::Aleph.Apartness.IsApart (inductive)`; `Aleph.0.0.2.0.0.PointedInitiality::Aleph.PointedRelations.Irrefl (def)`; `Aleph.0.0.2.1.2.ApartnessSchemaPrices::WitnessedDifference.ApartnessSchemaPrices.Cotrans (def)`; `Aleph.0.0.2.1.2.ApartnessSchemaPrices::WitnessedDifference.ApartnessSchemaPrices.Located (def)` |
| `1d0b16a55d42f962` | 30 | `Aleph,WitnessedDifference` | `Aleph.0.0.1.1.0.BooleanDifference::Aleph.BooleanDifference.counterpart (def)`; `Aleph.0.0.2.1.0.PrimitiveDifference::OmegaCodex.PrimitiveDifference.counterpart (def)`; `Aleph.0.2.4.0.0.CapabilityAdequacy::CognitiveWarfare.CapabilityAdequacy.transferCapability (def)`; `Aleph.0.2.5.0.8.FourStartingPoints::Eschaton.Controls.registerReset (def)` |
| `a3efa466cb8a90dc` | 11 | `Aleph,WitnessedDifference` | `Aleph.0.0.1.0.0.PointedRelations::Aleph.PointedRelations.d2 (def)`; `Aleph.0.0.1.0.0.PointedRelations::Aleph.PointedRelations.s2 (def)`; `Aleph.0.0.2.0.0.PointedInitiality::Aleph.PointedRelations.loop (def)`; `Aleph.0.0.2.0.1.OccurrenceSupport::WitnessedDifference.Beginning.oneOcc (def)` |
| `f18bc8352f7e7a84` | 11 | `Aleph,WitnessedDifference` | `Aleph.0.0.1.0.0.PointedRelations::Aleph.PointedRelations.TwoPointCarrier (def)`; `Aleph.0.1.2.0.0.TwoPointIndexObstruction::Aleph.TwoPointIndexObstruction.NatIndexed (def)`; `Aleph.0.1.5.0.0.ReportCapacity::Aleph.ReportCapacity.HaltsAtMostOne (def)`; `Aleph.1.1.0.0.29.FirstThings::WitnessedDifference.FirstThings.TwoPointCarrier (def)` |
| `db577496fb4109a1` | 9 | `Aleph,WitnessedDifference` | `Aleph.0.0.0.0.0.Mark::Aleph.EmptyCarrier.no_report_in_empty_expr.match_1_1 (def)`; `Aleph.0.0.0.0.0.PreMark::Aleph.PreMark.no_empty_reader.match_1_1 (def)`; `Aleph.0.2.1.3.0.FiniteReportWidth::Anomalon.Observations.empty_observations_control.match_1_1 (def)`; `Aleph.1.2.0.0.18.EdgeWithoutNodes::WitnessedDifference.EdgeWithoutNodes.no_empty_filling.match_1_1 (def)` |
| `4b7a4e160f8b3425` | 5 | `Aleph,WitnessedDifference` | `Aleph.0.0.0.0.0.MinusOne::Aleph.MinusOne.coupledQ1 (def)`; `Aleph.0.0.0.0.0.MinusOne::Aleph.MinusOne.coupledQ2 (def)`; `Aleph.1.1.0.0.201.LggrVIII::LggrVIII.openChainD1 (def)`; `Aleph.LggrVIII::LggrVIII.openChainD1 (def)` |
| `3aef74125a7f9943` | 4 | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport::WitnessedDifference.Beginning.loopStep (def)`; `Aleph.0.2.5.0.8.FourStartingPoints::Eschaton.Controls.emptyRelation (def)`; `Aleph.0.2.5.0.8.FourStartingPoints::Eschaton.Controls.singletonActive (def)`; `WitnessedDifference.Beginning::WitnessedDifference.Beginning.loopStep (def)` |
| `258c002161bf3228` | 2 | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport::WitnessedDifference.Beginning.not_forced_of_model (theorem)`; `WitnessedDifference.Beginning::WitnessedDifference.Beginning.not_forced_of_model (theorem)` |

### 5.4 Sample Cross-Root Exact Body Matches (`exact_key`, First 12)

| Key | Size | Roots | Sample Members |
|---|---:|---|---|
| `b73969e05ece1085` | 77 | `Aleph,OmegaCodex,Reasoning,WitnessedDifference` | `Aleph.0.1.1.1.0.TallyArithmetic::Aleph.Arithmetic.Tally.ofNat.match_1 (def)`; `Aleph.0.1.4.0.0.SeparationProgress::OmegaCodex.MinimalSeparation.allSlotLists4.match_1 (def)`; `Aleph.0.1.5.1.0.GeneratedTallyLaws::Aleph.GeneratedCounting.natToTally.match_1 (def)`; `Aleph.0.1.5.5.0.LiftSchedules::Aleph.LiftSchedules.pow2.match_1 (def)` |
| `bd253d75a4863b79` | 87 | `Aleph,OmegaCodex,WitnessedDifference` | `Aleph.0.1.1.1.0.TallyArithmetic::Aleph.Arithmetic.Tally.toNat_ofNat.match_1_1 (def)`; `Aleph.0.1.4.0.0.SeparationProgress::OmegaCodex.MinimalSeparation.pow_pos_of_pos4.match_1_1 (def)`; `Aleph.0.1.4.0.0.SeparationProgress::OmegaCodex.MinimalSeparation.pow_succ_gap4.match_1_1 (def)`; `Aleph.0.1.5.5.0.LiftSchedules::Aleph.LiftSchedules.S_ge_id.match_1_1 (def)` |
| `c01bce6bf92f125a` | 22 | `Aleph,OmegaCodex,WitnessedDifference` | `Aleph.0.1.1.1.0.TallyArithmetic::Aleph.Arithmetic.Tally.card.match_1 (def)`; `Aleph.0.1.6.0.0.Paper000Relational::Paper000Relational.runWord.match_1 (def)`; `Aleph.0.2.1.3.1.FiberWidth::Aleph.Discovery.FiberWidth.idxOf.match_1 (def)`; `Aleph.0.2.3.1.2.ObservationalAdequacy::Aleph.Discovery.ObservationalAdequacy.dedupList.match_1 (def)` |
| `d96f5acc375ce2aa` | 30 | `Aleph,WitnessedDifference` | `Aleph.0.2.2.0.0.ObserverResolution::Reasoning.ObserverResolution.pick.match_1 (def)`; `Aleph.0.2.4.2.0.GuardedQuery::GuardedQuery.planGo.match_3 (def)`; `Aleph.0.2.4.4.0.ReportFibers::ReportFibers.applyWord.match_1 (def)`; `Aleph.0.3.5.0.0.Paper001Contextual::Paper001Contextual.firstIsZero.match_1 (def)` |
| `434448fad1e68aba` | 24 | `Aleph,WitnessedDifference` | `Aleph.0.0.2.1.2.ApartnessSchemaPrices::WitnessedDifference.ApartnessSchemaPrices.pairView.match_1 (def)`; `Aleph.0.0.2.5.5.ReflectionBridges::Unnamed.Reflective.witnessedVerdict.match_1 (def)`; `Aleph.0.1.3.2.0.ContextualRepair::Aleph.ContextualRepair.pairIndex.match_1 (def)`; `Aleph.0.1.4.0.0.SeparationProgress::OmegaCodex.MinimalSeparation.boolToNat4.match_1 (def)` |
| `677a916a7c58a2c8` | 21 | `Aleph,OmegaCodex` | `Aleph.0.1.1.1.0.TallyArithmetic::Aleph.Arithmetic.Tally.toNat_card.match_1_1 (def)`; `Aleph.0.2.2.0.0.ObserverResolution::Reasoning.ObserverResolution.length_filter_split.match_1_1 (def)`; `Aleph.0.2.3.1.2.ObservationalAdequacy::Aleph.Discovery.ObservationalAdequacy.dedupList_length_le.match_1_1 (def)`; `Aleph.0.2.3.1.2.ObservationalAdequacy::Aleph.Discovery.ObservationalAdequacy.dedupList_nodup.match_1_1 (def)` |
| `c5ab598ad8193f00` | 17 | `Aleph,WdpReasoning` | `Aleph.0.0.2.3.3.DerivationBasic::Derivation.slotOk.match_1 (def)`; `Aleph.0.1.4.0.0.SeparationProgress::OmegaCodex.MinimalSeparation.slotOk4.match_1 (def)`; `Aleph.0.2.3.1.6.Diagnostics::Aleph.Discovery.Pfp.selectLeast.match_1 (def)`; `Aleph.0.2.4.2.0.GuardedQuery::GuardedQuery.planGo.match_1 (def)` |
| `47011bd475ab9da1` | 9 | `Aleph,WitnessedDifference` | `Aleph.0.1.5.1.0.GeneratedTallyLaws::Aleph.GeneratedCounting.partialStepFin3.match_1 (def)`; `Aleph.0.4.0.0.0.CyclePeriod::Aleph.CyclePeriod.tgt.match_1 (def)`; `Aleph.0.4.1.0.0.IntegerCochains::Aleph.CyclePeriod.threeValues.match_1 (def)`; `Aleph.0.4.1.7.0.GraphAutomorphisms::Aleph.GraphAutomorphisms.flipV.match_1 (def)` |
| `d0d86c3d7fe20689` | 9 | `Aleph,WitnessedDifference` | `Aleph.0.0.0.0.0.Mark::Aleph.EmptyCarrier.no_report_in_empty_expr.match_1_1 (def)`; `Aleph.0.0.0.0.0.PreMark::Aleph.PreMark.no_empty_reader.match_1_1 (def)`; `Aleph.0.2.1.3.0.FiniteReportWidth::Anomalon.Observations.empty_observations_control.match_1_1 (def)`; `Aleph.1.2.0.0.18.EdgeWithoutNodes::WitnessedDifference.EdgeWithoutNodes.no_empty_filling.match_1_1 (def)` |
| `43d09501136dc91e` | 7 | `Aleph,WitnessedDifference` | `Aleph.0.2.2.0.0.ObserverResolution::Reasoning.ObserverResolution.memB.match_1 (def)`; `Aleph.0.2.4.4.0.ReportFibers::ReportFibers.evalWindows.go.match_1 (def)`; `Aleph.0.2.5.0.1.ColumnInstallation::OmegaCodex.Genesis.GenesisRealization.columnEvents.match_1 (def)`; `Aleph.0.4.2.3.0.SignedCutProducts::Aleph.SignedCutProducts.joinEdges.match_1 (def)` |
| `640676a6e31b0846` | 6 | `Aleph,WitnessedDifference` | `Aleph.0.0.1.0.0.PointedRelations::Aleph.PointedRelations.TwoPointCarrier (def)`; `Aleph.1.1.0.0.29.FirstThings::WitnessedDifference.FirstThings.TwoPointCarrier (def)`; `Aleph.ANA000.000.PreGen::Aleph.ANA000.«000.PreGen».TwoPointCarrier (def)`; `Aleph.ANA000.PreGenesis::Aleph.ANA000.PreGenesis.TwoPointCarrier (def)` |
| `8b73c90b0f5a3246` | 6 | `Aleph,WitnessedDifference` | `Aleph.0.0.0.0.6.TeachingInterface::Aleph.Teaching.Sameness (def)`; `Aleph.0.0.2.1.4.RelationLabels::Anomalon.Ground.ZeroRelation (def)`; `Aleph.0.0.2.2.0.DifferenceVocabulary::OmegaCodex.Cosmos.PrimitiveVocabulary.ZeroRelation (def)`; `Aleph.0.0.2.5.6.Yardstick::UnnamedStructure.C1.Bill (def)` |

### 5.5 Sample Full-Name Multi-Module Collisions (First 15)

| Constant Name | Roots | Modules |
|---|---|---|
| `WitnessedDifference.Beginning.Forced` | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport`, `WitnessedDifference.Beginning` |
| `WitnessedDifference.Beginning.GlueKer` | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport`, `WitnessedDifference.Beginning` |
| `WitnessedDifference.Beginning.HasSecondEdge` | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport`, `WitnessedDifference.Beginning` |
| `WitnessedDifference.Beginning.HasThird` | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport`, `WitnessedDifference.Beginning` |
| `WitnessedDifference.Beginning.IsEnd` | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport`, `WitnessedDifference.Beginning` |
| `WitnessedDifference.Beginning.Supported` | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport`, `WitnessedDifference.Beginning` |
| `WitnessedDifference.Beginning.beginningBill` | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport`, `WitnessedDifference.Beginning` |
| `WitnessedDifference.Beginning.beginning_embeds` | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport`, `WitnessedDifference.Beginning` |
| `WitnessedDifference.Beginning.bill_leaves_open` | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport`, `WitnessedDifference.Beginning` |
| `WitnessedDifference.Beginning.collapse` | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport`, `WitnessedDifference.Beginning` |
| `WitnessedDifference.Beginning.collapse_not_rehousing` | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport`, `WitnessedDifference.Beginning` |
| `WitnessedDifference.Beginning.isEnd_iff_glue` | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport`, `WitnessedDifference.Beginning` |
| `WitnessedDifference.Beginning.loopStep` | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport`, `WitnessedDifference.Beginning` |
| `WitnessedDifference.Beginning.loop_step_not_oneway` | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport`, `WitnessedDifference.Beginning` |
| `WitnessedDifference.Beginning.merge_makes_loop` | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport`, `WitnessedDifference.Beginning` |

### 5.7 LFIR Schema Mapping (`R0–R5` / `F01–F14`), Stage A+B Census, & Coverage Denominators

Integrated from the adjacent canonical resources [lfir_rf_mapping.md](../../alephir/documentation/lfir_rf_mapping.md) and [lfir_stage_ab_inventory.md](../../alephir/documentation/lfir_stage_ab_inventory.md) (inventory pins `6fa8c1ce` / base `508e3cfb`, `AuthorityEffect: None`, Lean `v4.35.0`). No second IR or competing Aleph enumeration is introduced.

#### Reconstruction Levels `R0–R5`

| Level | Meaning | Existing Surface | Verdict |
|---|---|---|---|
| `R0` Indexed | Source declaration identified | `ir.py` `DeclRecord`/`Interner`; `inventory.py`; Rust `inventory.rs` + `store.rs` | Covered (no new machinery) |
| `R1` Classified | Assigned canonical Aleph path(s) | Rust `inventory.rs` vs `_aleph_tree` (`aleph_address_tree_v1`); `index.py` | Covered (`R1 ≠ R2`: assignment is not decomposition) |
| `R2` Structurally decomposed | Decomposed into declared Aleph constructions | `detect.py`, `generalize.py`, `conditions.py`, `transport_ir.py` | Partial (add record field in Stage C) |
| `R3` Definitionally reconstructed | Definitional equivalence under a specified Lean environment | `reconstruction.py`; Lean `ReconstructIR` / `KernelCongruence` | Covered as procedure (failed `rfl`/replay does not establish inequivalence) |
| `R4` Mathematically reconstructed | Independent mathematical equivalence established | `verify.py` + `evaluate.py` `evidence_status` ladder | Partial (bind `R4` to named evidence level in Stage C) |
| `R5` Foundation-relative reconstruction | Justified from declared Aleph primitive basis, external assumptions disclosed | Adjacent only (`distinction_contract.py`, `DemandCheck`) | New record field, not a new system (Stage E/F; `R3`/`R4` do not imply `R5`) |

#### Failure Classes `F01–F14` & Closure-Ledger Status Alignment

Existing Rust failure surface: `MathematicalOutcome::{Obstructed, Refused, Unresolved, BudgetExhausted}` (`src/alephir/src/outcome.rs`).

| Codes | Status | Mapping Notes |
|---|---|---|
| `F01`–`F05`, `F08`, `F12`, `F13` | Covered | Parse/elaboration/deps/unsupported/unclassified/digest-mismatch/`BudgetExhausted`/`Unresolved` |
| `F06`, `F07`, `F09`, `F11`, `F14` | Partial | Missing decomposition/reconstruction rule (currently absence), missing assumption (demand-side covered by `DemandCheck`), ambiguity (`transport_ir.py` / `ObstructionResult.by_class`), unaccounted host commitment (per-claim Stage §14 work) |
| `F10` (Candidate missing primitive) | New, gated | **Binding fence:** `F04`, `F06`, and `F07` do **not** establish `F10`. `F10` may only be recorded after Stage I/J structural search, equivalence tests, and reconstruction attempts leave a residue. |

Closure-ledger vocabulary (reusing `distinction_contract.py` `STATUSES`): already present are `PROVED`, `FINITELY CHECKED`, `CONJECTURED`, `REFUTED`. Charter additions: `VERIFIED` (bound to `evidence_status` ≥ toolchain-compatible with a checker receipt), `ASSUMED`, `UNDERDETERMINED` (distinct from `OPEN`: `OPEN` is a work state, `UNDERDETERMINED` is a conclusion about the demand), and `IMPLEMENTATION BLOCKED` / `RECONSTRUCTION BLOCKED` / `RESOURCE BLOCKED` (ledger states mapped to F-class / `BudgetExhausted`).

#### Stage A+B Enumeration Census, `AlephIR` Repair, & Phase 2 `Finset` Fence

- **`_aleph_tree` parity (`6fa8c1ce`):** `fm/lean/Aleph/_aleph_tree.json` and `_aleph_tree.yaml` agree with each other and with `git ls-tree` (`1,203` total files, `1,177` `.lean`, `826` address files, `809` address nodes, `16` shared addresses, `351` non-address modules, `62` sciences annex, `102` sciences external). Earlier Dec 25 drift (`797` vs `896`) is superseded. Authoritative generator: `fm/lean/Aleph/build_aleph_tree.py`.
- **Lean `AlephIR` repair:** stale `FiniteLiftObstruction` and `MarkedPartition` roots removed (absorbed into `fm/lean/Aleph/0.8.1.0.{9,10}.*.lean`); orphan `SubstDemand` registered. Post-repair build: `lake build AlephIR aleph-demand-check` exited `0` (9 jobs, Lean `v4.35.0`).
- **LLR successor:** `fm/aleph_llr/` is absent; surviving code lives in `omega_engine/alephir/llr/` (renamed from `omega_engine_one_aleph_ir/`) and `aleph_ir/llr.py`.
- **Phase 2 `AlephExternal/` `Finset` fence:** `201` `.lean` files in `fm/lean/Aleph/AlephExternal/` (`82` in `0.4.4.0.*`/`0.4.5.0.*`, `50` using `Finset`, keystone `0.4.4.0.48.Finite.lean`, `96` distinct `Finset.*` grep hits). `Finset` is absent from Lean core `v4.35.0`; this remains a separate core-only `FSet` port commission (`F04`/`F06` residue, never `F10`).
- **Stage C–N coverage denominators (pin `6fa8c1ce` / base `508e3cfb`):** `files(repo, P) = 228,654` tracked `.lean` files (`fm/lean/Math`: `190,783`, `fm/lean/External`: `28,059`, `fm/lean/Aleph`: `1,177`, `fm/lean/Sciences`: `166`, `fm/lean/AlephIR`: `18`). `decls(X, P)` keeps elaboration failures inside the denominator as `F02`/`F03` (never excluded).
- **Stage C residuals:** (1) add `R`-level and `F`-code fields to existing `ir.py`/`store.rs` record (`R2`/`R4`/`R5`, `F06`/`F07`/`F09`/`F11`/`F14`); (2) full-tree rerun of the 524 Python tests under `omega_engine/alephir/` (sparse-checkout Stage A+B run: `471` passed / `8F` / `29E` / `16` skipped); (3) full `fm/lean` lake build + `build_aleph_dag.py --check` / `check_import_boundary.py`; (4) separate Phase 2 `FSet` port commission; (5) Stage H Mathlib pin and ingestion.

---

## 6. Lean↔Rust Executable Binary & Large-Carrier Differential Fuzzing Evidence

- **Lean 4 binary:** `atlas/ANA-000-ALEPH/lean4/.lake/build/bin/aleph-lean-check.exe` (Lean `v4.35.0`, built from `AlephCore/AlephCheckMain.lean`, zero `sorry`/`axiom`/`Mathlib`).
- **Rust binary:** `src/aleph/target/debug/aleph-check.exe` (`src/aleph/Cargo.toml`, standalone crate matching `src/alephir/Cargo.toml`).
- **Differential suite result:** 5/5 tests passed in 0.18s (`unit_core_invariants`, `lean_and_rust_binaries_match_fixture_corpus` [54/54], `differential_detects_perturbed_verdict`, `lean_and_rust_match_seeded_random_cases` [50/50], `lean_and_rust_match_large_carrier_fuzz` [125/125, max `n=64`, Rust `66ms`, Lean `99ms`]; total `229/229` differential cases matched).
- **Large-carrier fuzz coverage (`lean_and_rust_match_large_carrier_fuzz`, seed `0xA1EF_F022_C0DE_0064`, 125 cases):**
  - `words_norm`: 20 cases, word lengths `24..=64`
  - `obstruction_check`: 20 cases, `n ∈ 16..=64` (includes 3 explicit fiber-constant large carriers at `n = 32, 48, 64`)
  - `fin_decode`: 20 cases, `n ∈ 16..=64` (start, middle, end, duplicate, and absent queries)
  - `refinement_joint`: 15 cases, `n ∈ 16..=48`
  - `auth_check`: 15 cases, `n ∈ 16..=48` (with and without `authorize_map`)
  - `minus_one_check`: 15 cases, `num_toks ∈ 10..=32`, `glue ∈ 0..=48` edges (multi-hop `LocusEq` chains, role-preserving & cross-role, coherent & incoherent)
  - `relation_wir`: 10 cases, square matrices `n ∈ 12..=32`
  - `cycle_certify_gluing`: 5 cases, signed ints in `[-100_000, 100_000]` (exact coboundaries and non-exact cochains)
  - `finite_models_control`: 5 cases, `u64` coords up to `10_000_000`, `mem_values` length `24..=48`, `history` length `20..=40`
  - Negative controls: perturbed verdicts rejected on both the 54-case fixture corpus and the 125-case large-carrier fuzz stream.
- **`src/alephir` regression baseline:** `cargo test --manifest-path src/alephir/Cargo.toml` (`39 passed; 0 failed; 0 ignored`).

---

## 7. 9-Directory Review Synthesis (772 / 772 Files)

| Directory | Files | `CANONICAL_OWNER` | `DUPLICATE_CANDIDATE` | `MATHLIB_FENCED` | `HISTORICAL_FROZEN` | `GAP_TO_CLOSE` | `SUPPORTING_ASSET` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `atlas/ANA-000-ALEPH/levels` | 209 | 0 | 12 | 0 | 0 | 0 | 197 |
| `atlas/ANA-000-ALEPH/images` | 88 | 0 | 0 | 0 | 0 | 0 | 88 |
| `atlas/ANA-000-ALEPH/docs` | 151 | 0 | 2 | 0 | 0 | 0 | 149 |
| `atlas/ANA-000-ALEPH/archive_historical` | 4 | 0 | 0 | 0 | 4 | 0 | 0 |
| `atlas/ANA-000-ALEPH/code` | 92 | 14 | 0 | 0 | 0 | 0 | 78 |
| `atlas/ANA-004-WDP/docs` | 86 | 1 | 0 | 0 | 0 | 0 | 85 |
| `atlas/ANA-004-WDP/lean4/WitnessedDifference` | 12 | 0 | 1 | 11 | 0 | 0 | 0 |
| `atlas/ANA-000-ALEPH/lean4/AlephCore` | 37 | 29 | 5 | 0 | 0 | 3 | 0 |
| `atlas/documentation` | 93 | 4 | 2 | 0 | 4 | 0 | 83 |
| **Total** | **772** | **48** | **22** | **11** | **8** | **3** | **680** |

*Note:* `atlas/ANA-000-ALEPH/lean4/AlephCore` had 36 pre-existing files plus `AlephCheckMain.lean` added for the Lean↔Rust differential binary (`37` total).

Term counts observed across the 9 directories (file-level match counts):

- `One`: 131 | `WDP`: 109 | `PrimDiff` (`primitive difference`): 60 | `Terms` (`Terms`/`holds_on`/`supplies_terms`): 59
- `AlephIR`: 51 | `GenOngoing` (`genesis ongoing`): 40 | `U0`: 16 | `U1`: 11 | `Alpha` (`alpha_engine`/`alpha_kernel`): 6 | `WIR`: 5

### 2.1 `atlas/ANA-004-WDP/lean4/WitnessedDifference` (12 files) — Mathlib Fence Confirmed

Direct inspection and import scanning confirm that **all 12 files are transitively Mathlib-dependent** and must remain fenced outside the zero-Mathlib `fm/lean/Aleph` core:

- **11 files directly `import Mathlib`** (or `Mathlib.*`): `AmplitudeBridge.lean`, `ClassicalCorner.lean`, `ClassicalPackage.lean`, `Composition.lean`, `DyadicCompactOpen.lean`, `EmpiricalModel.lean` (also uses `Classical.choice`), `InstrumentAdapter.lean`, `PresentationCompletion.lean`, `PresentationDuality.lean`, `ProtectedCharacterQuotient.lean`, `ToleranceAdapter.lean` (also uses `Classical.choice`).
- **1 file transitively imports Mathlib:** `PacketAdapter.lean` imports `WitnessedDifference.EmpiricalModel` alongside `Aleph.«1.1.0.0.117.Measurement»` (its header explicitly notes rational/empty-set notation collision between Mathlib and core modules).
- **Zero proof `sorry`/`admit`/`axiom` declarations:** A targeted declaration-line check (`^\s*axiom |^\s*sorry\b|^\s*admit\b`) returned 0 hits across both `AlephCore/` and `atlas/ANA-004-WDP/lean4/WitnessedDifference/`. (Earlier raw-text flags on `ClassicalCorner.lean`, `AlephCheckMain.lean`, and others came from prose/comments or the string literal `"admit"` in JSON parsing.)

### 2.2 `atlas/ANA-000-ALEPH/lean4/AlephCore` (37 files)

- **Repaired build defect:** `030_HostCommitmentsAndBoundary.lean` line 495 (`congrArg Fin.val h` → `Fin.mk.inj h`) now compiles cleanly via `lake build AlephCore.«030_HostCommitmentsAndBoundary»`.
- **Remaining recorded gaps (`GAP_TO_CLOSE`):**
  - `4.0.ConstructiveSynthesis.lean` line 1952: `Unknown identifier Idx3` — `Idx3` is defined at line 612 inside `namespace MinusOne` (closed line 702), while `namespace LiftForgetAndCohomology` (line 1641) opens `MinusOne`; verify namespace shadowing/disambiguation before editing.
  - `5.4.SnSyntaxDescent.lean`: conservatively retained (12 unmapped declarations noted in prior audit).
- **Stem overlaps (`DUPLICATE_CANDIDATE`, verify parity before retiring):** `1.0.Core.lean`, `2.2.Transport.lean`, `3.3.IrLedgerCore.lean` (26-byte forwarding import to `Aleph.IrLedgerCore`), `3.4.IrLedgerCounterexamples.lean` (37-byte forwarding import to `Aleph.IrLedgerCounterexamples`), `9.0.PhysicsAscent.lean` (27-byte forwarding import to `Aleph.PhysicsAscent`).
- **New Lean executable added:** `AlephCheckMain.lean` builds cleanly to `.lake/build/bin/aleph-lean-check.exe` using `AlephCore.«1.0.Core»` and `Lean.Data.Json`.

### 2.3 Exact SHA-256 Duplicate Groups Across the 9 Directories (6 groups)

1. Six identical empty/stub `__init__.py` files under `atlas/ANA-000-ALEPH/levels/mssn/{ansi_sql,computation,cosmology_astrophysics,llms,mathematics,physics}/code/__init__.py`.
2. `atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/databases/README.md` == `atlas/ANA-000-ALEPH/levels/mssn/physics/databases/README.md`.
3. `atlas/ANA-000-ALEPH/levels/mssn/cosmology_astrophysics/hypothesis_ledger.md` == `atlas/ANA-000-ALEPH/levels/mssn/physics/hypothesis_ledger.md`.
4. `atlas/ANA-000-ALEPH/levels/mssn/cosmology_astrophysics/lean4/CosmologyAstrophysicsCore.lean` == `.../CosmologyCore.lean`.
5. `atlas/ANA-000-ALEPH/docs/followup_import_audit.txt` == `atlas/ANA-000-ALEPH/docs/import_audit.txt`.
6. `atlas/documentation/long_horizon_v4_pilot/m2a_m3/canonical_hashes_out_a.json` == `.../canonical_hashes_out_b.json` (expected paired-run hash receipt — keep both).

### 2.4 `atlas/ANA-000-ALEPH/images` (88 files)

- **66 of 88 SVGs** under `images/{gen,mssn,sn}/` (22 each) had no matching filename reference in `.md`/`.tex`/`.json`/`.yaml`/`.py`/`.html`/`.toml` files scanned across `ANA-000-ALEPH`, `ANA-004-WDP`, and `atlas/documentation`. Keep them in place pending a reader-tab or external-link check before any archival decision.

### 2.5 `atlas/ANA-004-WDP/docs` (86 files)

- `WDP_DERIVATION_DAG.md` reports 68 core WDP/WD2 nodes (50 `PROVED_LEAN`, 18 `DEFINITION`, 0 `PROVED_PROSE`, 0 `OPEN`) and 151 nodes with upstream prerequisites (114 `PROVED_LEAN`, 33 `DEFINITION`, 2 `ADMITTED_PRIMITIVE`, 2 `SOURCE_RECORD`). This is the prose DAG summary; it links to `dag/derivation_dag.json` and does not itself re-run Lean builds.

### 2.6 `atlas/ANA-000-ALEPH/code` (92 files) & `archive_historical` (4 files)

- `aleph_finite_models.py` supplies the finite controls (`near`/`separated`, `memory_report`, `HistoryEvent`, EK `table_count`) mirrored in `src/aleph/src/finite_models.rs`.
- `archive_historical` (4 files) remains frozen and read-only (`HISTORICAL_FROZEN`).

### 2.7 `atlas/documentation` (93 files)

- Active canonical records: `anomalon_cosmos/canonical_aleph_alignment.md`, `math_aleph_merge/CENSUS_AND_RECEIPT.md`, `math_aleph_merge/DELETION_LEDGER.md`, and this ledger.
- Note that `canonical_aleph_alignment.md` records `ANA-000`–`ANA-003` alignment and CODA boundaries explicitly: no second cosmos beside `fm/lean/Aleph`, and `O` is symmetric while arbitrary WIR is not.

---

## 8. Claim Hygiene Summary

1. **What EPIC000 supports:** Verified on-disk inventory for all 10 fusion terms across 12 canonical roots plus `experiments/wd2_standalone` (11 files), tracked Lean reasoning files (170 in-scope + 2 external), and tracked Rust reasoning files (40 files); complete 772/772 file accounting across the 9 requested directories; integrated LFIR Stage A+B schema mapping (`R0–R5` / `F01–F14`), `_aleph_tree` parity census (`6fa8c1ce`/`508e3cfb`), `AlephExternal/` `Finset` fence, and coverage denominators linked from `omega_engine/alephir/documentation/`; live `ExportIR.lean` + `aleph-ir` declaration-level deduplication census over 921 compiled `.olean` shards (`62,994` active declarations, `0` explicit `axiom` declarations); clean compilation of `AlephCore.«030_HostCommitmentsAndBoundary»` and `aleph-lean-check.exe` under Lean `v4.35.0`; and identical canonical JSON verdicts between the Lean 4 and Rust binaries on 229 differential cases (54 fixtures + 50 baseline random + 125 large-carrier fuzz cases up to `n = 64`), with passing mutation negative controls.
2. **What EPIC000 does not support:** It does not establish formal semantic equivalence between arbitrary Rust code and Lean propositions, does not cover uncompiled `.lean` files outside the 921 exported `.olean` shards (including most of `Math/Reasoning/` and `Derivations/Reasoning/`), does not replace the owed full-tree rerun of the 524 Python tests under `omega_engine/alephir/` (Stage A+B ran in a sparse checkout), does not absorb the 12 Mathlib-dependent `ANA-004-WDP` Lean files or the 201 `AlephExternal/` files, and does not delete or merge duplicate files on disk.
3. **Narrowest defensible claim:** Under the local Lean (`v4.33.0`/`v4.35.0`) and Rust toolchains, all 772 files in the 9 target directories plus `experiments/wd2_standalone` and Rust/Lean reasoning files are inventoried, LFIR `R0–R5`/`F01–F14` boundaries and Stage C–N denominators are attached from the adjacent canonical resources, the 921 compiled `.olean` shards are indexed in `aleph-ir` for Tranche 1–2B deduplication triage, and the Lean and Rust `src/aleph` binaries agree on all 229 tested finite cases.
4. **Next test needed:** Execute Tranche 1 (`fm/lean/Math/OmegaCodex/*` SHA-verified removal PR), Tranche 2A (`wd2_standalone` + triple-copied `Aleph/1.1.3.0.*` reasoning unification), compile the remaining uncompiled zero-Mathlib `WitnessedDifference/`, `Imported/`, `Math/Reasoning/`, and `Derivations/Reasoning/` modules for a full-estate `ExportIR.lean` rescan, rerun the 524 Python tests under `omega_engine/alephir/` in a full checkout, and run semantic diffs over the 62 primitive, 24 `genesis_*.rs`, and 21 active Rust reasoning duplicate pairs.

---

## Appendix A — Complete 9-Directory Review Ledger (772 Rows)

Embedded verbatim from `omega_engine/pmo/epics/aleph_wdp_fusion_review_ledger.tsv` (`772` file rows).

| directory | rel_path | kind | bytes | sha256_short | lean_deps_or_imports | mathlib_or_classical | key_terms | disposition | notes |
|---|---|---|---|---|---|---|---|---|---|
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/00_presentation_void.md | markdown | 1535 | d8cf50fa6340 |  |  |  | SUPPORTING_ASSET | H1=Level 00: Opaque supply; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/00_primordial_seed.md | markdown | 5042 | 0901e52ea55f |  |  | GenOngoing,Terms | SUPPORTING_ASSET | H1=Level 00: the base seed, two terms and `arb`; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/01_external_admission_datum.md | markdown | 1584 | b529e1cc0001 |  |  |  | SUPPORTING_ASSET | H1=Level 01: Datum admission; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/01_relation_embedding.md | markdown | 3601 | 0931b51c29b2 |  |  | GenOngoing | SUPPORTING_ASSET | H1=Level 01: a second relation, derivations 8 and 9; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/02_loop_ban_mss002.md | markdown | 3504 | f502533224c9 |  |  | GenOngoing | SUPPORTING_ASSET | H1=Level 02: when an identification makes `xrx`; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/02_primitive_difference_separation.md | markdown | 1765 | becba3bac9af |  |  | PrimDiff | SUPPORTING_ASSET | H1=Level 02: Difference and a demand for separation; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/03_discrete_cost_factor2.md | markdown | 3724 | 0571e2d8353d |  |  | GenOngoing | SUPPORTING_ASSET | H1=Level 03: fewest changes, claim D8; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/03_judgment_form_arities.md | markdown | 1541 | 8d5f46134241 |  |  |  | SUPPORTING_ASSET | H1=Level 03: Form signatures; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/04_bifurcation_lattice.md | markdown | 4280 | 50ba7e4fa6e6 |  |  | GenOngoing | SUPPORTING_ASSET | H1=Level 04: state and step versus a side record; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/04_instance_admission.md | markdown | 1717 | bb05ac3539ac |  |  |  | SUPPORTING_ASSET | H1=Level 04: Instance admission; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/05_metatheoretic_regime_state.md | markdown | 1606 | 3723eb19e330 |  |  |  | SUPPORTING_ASSET | H1=Level 05: Regime and state; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/05_monotone_mass_growth.md | markdown | 3036 | 9c3b409b6942 |  |  | GenOngoing | SUPPORTING_ASSET | H1=Level 05: counted assertions do not decrease; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/06_minimal_candidate_response.md | markdown | 1848 | ec1f2673ca19 |  |  | One | SUPPORTING_ASSET | H1=Level 06: Cost of a separating response; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/06_stage_embeddings.md | markdown | 3150 | 8fca78a4e5af |  |  | GenOngoing | SUPPORTING_ASSET | H1=Level 06: `Step2.toStep3`; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/07_graph_reachability_closure.md | markdown | 1952 | 6ca7a0bcb5e0 |  |  | GenOngoing | SUPPORTING_ASSET | H1=Level 07: D9 and N5; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/07_observational_context_profiles.md | markdown | 1653 | 3d0d0727a033 |  |  |  | SUPPORTING_ASSET | H1=Level 07: Context profiles; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/08_discrete_primal_dual.md | markdown | 2054 | 476ca2be2045 |  |  | GenOngoing | SUPPORTING_ASSET | H1=Level 08: the D8 bound and its path witness; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/08_structural_isomorphism_quotient.md | markdown | 1788 | 89678029bfec |  |  |  | SUPPORTING_ASSET | H1=Level 08: Isomorphism and search; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/09_involution_swap.md | markdown | 3185 | be687a2793e2 |  |  | GenOngoing | SUPPORTING_ASSET | H1=Level 09: `swap9_swap`; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/09_readings_branch_closure.md | markdown | 1720 | 011b6131c94e |  |  |  | SUPPORTING_ASSET | H1=Level 09: Readings and closure; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/100_open_horizon_claim_ledger.md | markdown | 1900 | 19809513ef93 |  |  | WDP | SUPPORTING_ASSET | H1=Level 100: Final closeout and remaining questions; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/10_epistemic_quarantine.md | markdown | 1653 | 2b76c8c85cd3 |  |  |  | SUPPORTING_ASSET | H1=Level 10: Axiom evidence; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/10_five_structural_ceilings.md | markdown | 1618 | 36bc6d3c5249 |  |  | GenOngoing | SUPPORTING_ASSET | H1=Level 10: N5, the base expressive ceiling; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/11_positioned_confluence.md | markdown | 2402 | 0e3927d18166 |  |  | GenOngoing | SUPPORTING_ASSET | H1=Level 11: a writing that can collide terms; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/11_trace_algebra_confluence.md | markdown | 1760 | 64706ee20ce2 |  |  |  | SUPPORTING_ASSET | H1=Level 11: Traces and native swaps; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/12_deterministic_replay_export.md | markdown | 1783 | e79c3fa6c77d |  |  |  | SUPPORTING_ASSET | H1=Level 12: Replay and exported evidence; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/12_meta_layer_apparatus.md | markdown | 1925 | 88d1be7c2cd3 |  |  | GenOngoing | SUPPORTING_ASSET | H1=Level 12: the OEWAS gates in `ci/`; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/13_cycle_classification.md | markdown | 2035 | 7ecffe8bb64d |  |  | GenOngoing | SUPPORTING_ASSET | H1=Level 13: `Reach5.cycles`; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/13_primitive_passage_routing.md | markdown | 1718 | 37b1f416c0df |  |  |  | SUPPORTING_ASSET | H1=Level 13: Active obstruction routing; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/14_bounded_search_horizon.md | markdown | 1761 | 33aa9249cb49 |  |  | GenOngoing | SUPPORTING_ASSET | H1=Level 14: the declared bound and D12; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/14_search_exhaustion_gate.md | markdown | 1728 | 71c007806630 |  |  |  | SUPPORTING_ASSET | H1=Level 14: Bounded search outcomes; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/15_admission_record_boundary.md | markdown | 2729 | 6cd60256a864 |  |  | GenOngoing | SUPPORTING_ASSET | H1=Level 15: reaching a result does not admit it; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/15_progress_licensing_contract.md | markdown | 1856 | 6e4c7af77f27 |  |  |  | SUPPORTING_ASSET | H1=Level 15: Evaluation and authorization; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/16_derivation_lattice.md | markdown | 2123 | b1288eff6674 |  |  | GenOngoing | SUPPORTING_ASSET | H1=Level 16: the 21-row review and the four later papers; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/16_presentation_descent_coherence.md | markdown | 1841 | e4f00aa43f16 |  |  |  | SUPPORTING_ASSET | H1=Level 16: Retraction and observed transport; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/17_digest_identity_compression.md | markdown | 1731 | 91c22a7dffb0 |  |  |  | SUPPORTING_ASSET | H1=Level 17: Bytes, digests and retained history; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/17_packaging_isolation.md | markdown | 2006 | 666557ef9655 |  |  | GenOngoing | SUPPORTING_ASSET | H1=Level 17: one directory per derivation; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/18_discrete_cochain_fencing.md | markdown | 1850 | bc8485ec67a5 |  |  | WDP | SUPPORTING_ASSET | H1=Level 18: Admitted cochain models; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/18_leftovers_unboundedness.md | markdown | 2867 | 0c3b7e531324 |  |  | GenOngoing | SUPPORTING_ASSET | H1=Level 18: leftover feedback, `Reach16.unbounded`; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/19_round_r1_cancellation.md | markdown | 3932 | 79d1bc434e33 |  |  | GenOngoing | SUPPORTING_ASSET | H1=Level 19: H1 cancellation, installed as derivation 22; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/19_spectral_zeta_fencing.md | markdown | 1664 | 139ed1885aea |  |  |  | SUPPORTING_ASSET | H1=Level 19: Finite spectral data; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/20_autopoietic_reflection_symmetry.md | markdown | 1773 | a31044cd0fdc |  |  |  | SUPPORTING_ASSET | H1=Level 20: Demand, synthesis and symmetry; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/20_round_r2_state_raising.md | markdown | 3575 | a7cf7f552ea8 |  |  | GenOngoing | SUPPORTING_ASSET | H1=Level 20: H2 raising, scored on derivation 23; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/21_combinatorial_simplex_ceiling.md | markdown | 1746 | 7ccb2c54bd39 |  |  |  | SUPPORTING_ASSET | H1=Level 21: An explicit four-simplex; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/21_round_r3_twin_fills.md | markdown | 4063 | 9cf477273205 |  |  | GenOngoing | SUPPORTING_ASSET | H1=Level 21: H3 twin fills, derivations 24 and 25; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/22_conservative_family_embedding.md | markdown | 1860 | d57f26da580b |  |  |  | SUPPORTING_ASSET | H1=Level 22: Flat families as heterogeneous families; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/23_observer_descent_gluing.md | markdown | 1748 | 391415f019d7 |  |  |  | SUPPORTING_ASSET | H1=Level 23: Two-chart gluing; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/29_native_structure_separations.md | markdown | 2055 | 68c289c708ae |  |  |  | SUPPORTING_ASSET | H1=Level 29: Native cells and cost cohomology; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/32_local_class_visibility_bounds.md | markdown | 1873 | 7e65bb48cc82 |  |  |  | SUPPORTING_ASSET | H1=Level 32: Fixed local-observer capacity; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/47_complex_pairs_no_signalling.md | markdown | 1818 | 706e5be1340e |  |  |  | SUPPORTING_ASSET | H1=Level 47: Exact supplied complex arithmetic; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/55_no_signaling_marginal_bounds.md | markdown | 1829 | d798f67bfe70 |  |  |  | SUPPORTING_ASSET | H1=Level 55: Compatible normalized marginals; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/65_quantum_gravity_bridge_commuting.md | markdown | 1913 | fafafbdfb840 |  |  |  | SUPPORTING_ASSET | H1=Level 65: Observation-preserving translations; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/66_signed_sum_character_refusal.md | markdown | 1803 | baf30c3c4d91 |  |  |  | SUPPORTING_ASSET | H1=Level 66: Signed products and transport; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/80_scoped_authorization_invariants.md | markdown | 1833 | c459e4040944 |  |  |  | SUPPORTING_ASSET | H1=Level 80: Reachable invariants and authorization; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/gen/93_compiler_preservation_translation.md | markdown | 1984 | d8956394cf94 |  |  |  | SUPPORTING_ASSET | H1=Level 93: Typed translation and cycles; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/bisimulation_receipt.md | markdown | 653 | 6b2b088ef387 |  |  |  | SUPPORTING_ASSET | H1=Status of the former bisimulation receipt; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/claim_ledger.md | markdown | 5568 | 7108b46df529 |  |  |  | SUPPORTING_ASSET | H1=Relational example ledger; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/code/__init__.py | python | 22 | 65c8f4a28b78 |  |  |  | DUPLICATE_CANDIDATE | exact_sha_dup_with=atlas/ANA-000-ALEPH/levels/mssn/computation/code/__init__.py(+4) |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/code/ansi_sql_kernel.py | python | 1067 | 374596f19265 | .domain_ansi_sql_kernel,domain_ansi_sql_kernel |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/code/bisimulation_bridge.py | python | 42063 | 943766ef9c84 | dataclasses,domain_computation_kernel,pathlib,simplicial_cte_evaluator,sqlite3,subprocess,sys,typing |  | PrimDiff | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/code/byzantine_bisimulation_bridge.py | python | 7267 | a7bb8bac1819 | byzantine_consensus_evaluator,dataclasses,pathlib,subprocess,sys,typing |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/code/byzantine_consensus_evaluator.py | python | 12295 | 542279fca5ff | __future__,dataclasses,hashlib,pathlib,sqlite3,typing |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/code/distributed_bisimulation_bridge.py | python | 9677 | 5c348ad58ac1 | dataclasses,distributed_shard_evaluator,pathlib,subprocess,sys,typing |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/code/distributed_shard_evaluator.py | python | 13209 | 4b8aa9d7cd4c | pathlib,sqlite3,typing |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/code/domain_ansi_sql_kernel.py | python | 26280 | d72b26a9447c | dataclasses,pathlib,sqlite3,typing |  | PrimDiff | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/code/domain_kernel.py | python | 1074 | 89eace924bb2 | .domain_ansi_sql_kernel,domain_ansi_sql_kernel |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/code/homology_cte_evaluator.py | python | 10736 | 90d9ab7e7afc | json,sqlite3,typing |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/code/k_simplex_bisimulation_bridge.py | python | 8783 | f9a335ec98c6 | dataclasses,homology_cte_evaluator,pathlib,subprocess,sys,typing |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/code/kitaev_honeycomb_evaluator.py | python | 9939 | 7cae929afe16 | __future__,dataclasses,math,numpy,pathlib,sys,typing |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/code/nonabelian_anyon_bisimulation_bridge.py | python | 7100 | 565a0662e21b | __future__,cmath,dataclasses,math,nonabelian_anyon_evaluator,pathlib,subprocess |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/code/nonabelian_anyon_evaluator.py | python | 19853 | 088b52e73ce2 | __future__,cmath,dataclasses,math,pathlib,sqlite3,typing |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/code/quantum_state_transfer_bisimulation_bridge.py | python | 6808 | 099c35aa812e | __future__,dataclasses,pathlib,quantum_state_transfer_evaluator,subprocess |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/code/quantum_state_transfer_evaluator.py | python | 11212 | ef66f14a10f0 | __future__,dataclasses,pathlib,sqlite3,typing |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/code/queries/bareiss_determinant.sql | sql | 559 | fae91fafa3b9 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/code/queries/fermion_gin_index.sql | sql | 1542 | 6488ee4e60cf |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/code/queries/root_w_relational_schema.sql | sql | 1619 | 9345cbbb7fdf |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/code/simplicial_cte_evaluator.py | python | 22406 | e6bb1b1721b2 | sqlite3,typing |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/code/smith_normal_form_cte_evaluator.py | python | 14398 | 73fb7cb0b15e | sqlite3,typing |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/code/toric_surface_code_bisimulation_bridge.py | python | 5170 | 917651ac303b | __future__,dataclasses,pathlib,subprocess,toric_surface_code_evaluator |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/code/toric_surface_code_evaluator.py | python | 14359 | 1b0db6f65ae9 | __future__,dataclasses,pathlib,sqlite3,typing |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/code/torsion_bisimulation_bridge.py | python | 13187 | 5f2a4dfdc9c6 | dataclasses,pathlib,smith_normal_form_cte_evaluator,subprocess,sys,typing |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/databases/byzantine_consensus_schema.sql | sql | 4467 | 2dd322c9b9c7 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/databases/distributed_shard_schema.sql | sql | 4793 | 5cb3ebb99df4 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/databases/k_simplex_boundary_morphisms.sql | sql | 3079 | 349d744bfa27 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/databases/kitaev_honeycomb_schema.sql | sql | 4039 | 353c8217f3fc |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/databases/nonabelian_anyon_schema.sql | sql | 7254 | 7fb672da2e7c |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/databases/normal_forms_schema.sql | sql | 8298 | ec2f33226fd5 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/databases/quantum_state_transfer_schema.sql | sql | 6684 | 549161d2f8f3 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/databases/README.md | markdown | 499 | 2f7cc058cf46 |  |  |  | DUPLICATE_CANDIDATE | H1=Finite-example SQL schemas; exact_sha_dup_with=atlas/ANA-000-ALEPH/levels/mssn/physics/databases/README.md |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/databases/simplicial_boundary_morphisms.sql | sql | 2476 | a37bb08803ec |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/databases/smith_normal_form_morphisms.sql | sql | 3594 | c543bf459caa |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/databases/toric_surface_code_schema.sql | sql | 11188 | ab7a59464dec |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/genesis_domain_ansi_sql.md | markdown | 3122 | 24c4450a598c |  |  |  | SUPPORTING_ASSET | H1=Finite relational and SQL examples; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/hypothesis_ledger.md | markdown | 2786 | 4650e6587ff1 |  |  | PrimDiff | SUPPORTING_ASSET | H1=Hypothesis Ledger for Relational Algebra & Database Theory; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/lean4/AnsiSqlCore.lean | lean | 1770 | 2e0937ccfb20 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/lean4/ByzantineConsensusCore.lean | lean | 5111 | 2fbe79d1b49b |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/lean4/DistributedShardingCore.lean | lean | 4156 | c3d50618d515 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/lean4/KitaevHoneycombCore.lean | lean | 385 | da8a571cd0d9 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/lean4/NonAbelianAnyonCore.lean | lean | 6879 | 94ae3bc5fde9 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/lean4/QuantumStateTransferCore.lean | lean | 5651 | 1cdc6219850c |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/lean4/ToricSurfaceCodeCore.lean | lean | 5698 | 4b0e8fe77a5b |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/normal_forms/README.md | markdown | 220 | 6f78a9f8a255 |  |  |  | SUPPORTING_ASSET | H1=Moved; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/README.md | markdown | 2604 | fd22c8b6878d |  |  |  | SUPPORTING_ASSET | H1=9_ansi_sql — Domain Research Package; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/tests/test_adversarial_sql_boundary.py | python | 8117 | 637ac799f24b | pathlib,pytest,random,sqlite3 |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/tests/test_ansi_sql.py | python | 9935 | 2c0720afcb4e | domain_ansi_sql_kernel,pathlib,pytest,re,sqlite3,sys |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/tests/test_bisimulation.py | python | 25277 | a0b7a25a4a2a | SQL,bisimulation_bridge,pathlib,simplicial_cte_evaluator,sys |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/tests/test_byzantine_consensus_bisimulation.py | python | 3582 | 8eff2dcb921a | byzantine_bisimulation_bridge,byzantine_consensus_evaluator,pathlib,sys |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/tests/test_distributed_shard_bisimulation.py | python | 3865 | b85a64154749 | distributed_bisimulation_bridge,pathlib,sys |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/tests/test_honeycomb_flux.py | python | 980 | dfd3e948099b | kitaev_honeycomb_evaluator,numpy,pathlib,sys |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/tests/test_integral_homology_torsion_bisimulation.py | python | 3727 | 5ed37b663863 | pathlib,smith_normal_form_cte_evaluator,sys,torsion_bisimulation_bridge |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/tests/test_k_simplex_homology_bisimulation.py | python | 4577 | 67064a304161 | homology_cte_evaluator,k_simplex_bisimulation_bridge,pathlib,sys |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/tests/test_nonabelian_anyon_bisimulation.py | python | 9211 | 68cb6304a520 | __future__,cmath,math,nonabelian_anyon_bisimulation_bridge,nonabelian_anyon_evaluator,pathlib,subprocess,sys |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/tests/test_quantum_state_transfer_bisimulation.py | python | 7147 | bc53e6a7be86 | __future__,pathlib,quantum_state_transfer_bisimulation_bridge,quantum_state_transfer_evaluator,subprocess,sys |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/tests/test_toric_surface_code_bisimulation.py | python | 6973 | 7842c696041d | __future__,pathlib,subprocess,sys,toric_surface_code_bisimulation_bridge,toric_surface_code_evaluator |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/computation/claim_ledger.md | markdown | 2297 | 3c988f9c254f |  |  |  | SUPPORTING_ASSET | H1=Claim Ledger for Theoretical Computer Science & Automata Theory; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/computation/code/__init__.py | python | 22 | 65c8f4a28b78 |  |  |  | DUPLICATE_CANDIDATE | exact_sha_dup_with=atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/code/__init__.py(+4) |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/computation/code/computation_kernel.py | python | 946 | 3c39764ef322 | .domain_computation_kernel,domain_computation_kernel |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/computation/code/domain_computation_kernel.py | python | 27673 | ee76345a8707 | dataclasses,enum,typing |  | PrimDiff | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/computation/code/domain_kernel.py | python | 941 | aad77caaa377 | .domain_computation_kernel,domain_computation_kernel |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/computation/genesis_domain_computation.md | markdown | 3399 | 237c24305532 |  |  |  | SUPPORTING_ASSET | H1=Finite transition and fuel examples; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/computation/hypothesis_ledger.md | markdown | 2259 | 391dced75365 |  |  | PrimDiff | SUPPORTING_ASSET | H1=Hypothesis Ledger for Theoretical Computer Science & Automata Theory; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/computation/lean4/ComputationCore.lean | lean | 4909 | 36faec002838 |  |  | One | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/computation/README.md | markdown | 1887 | db047a5cfc70 |  |  |  | SUPPORTING_ASSET | H1=4_computation — Domain Research Package; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/computation/tests/test_computation.py | python | 13058 | f3e81e4bb512 | bisimulation_bridge,domain_computation_kernel,pathlib,pytest,sys |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/cosmology_astrophysics/claim_ledger.md | markdown | 841 | d0d1dbf3b846 |  |  | PrimDiff | SUPPORTING_ASSET | H1=Finite-order and boundary evidence ledger; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/cosmology_astrophysics/code/__init__.py | python | 22 | 65c8f4a28b78 |  |  |  | DUPLICATE_CANDIDATE | exact_sha_dup_with=atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/code/__init__.py(+4) |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/cosmology_astrophysics/code/cosmology_astrophysics_kernel.py | python | 1102 | caa4b976c155 | .domain_cosmology_kernel,domain_cosmology_kernel,pathlib,sys |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/cosmology_astrophysics/code/cosmology_kernel.py | python | 1087 | d019fa01fd7b | .domain_cosmology_kernel,domain_cosmology_kernel,pathlib,sys |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/cosmology_astrophysics/code/domain_cosmology_astrophysics_kernel.py | python | 1109 | 8ae37774f510 | .domain_cosmology_kernel,domain_cosmology_kernel,pathlib,sys |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/cosmology_astrophysics/code/domain_cosmology_kernel.py | python | 25085 | b816f8d0c406 | dataclasses,typing |  | PrimDiff | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/cosmology_astrophysics/code/domain_kernel.py | python | 1084 | db9f35f27690 | .domain_cosmology_kernel,domain_cosmology_kernel,pathlib,sys |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/cosmology_astrophysics/genesis_domain_cosmology_astrophysics.md | markdown | 1106 | 93e7c96baff7 |  |  | PrimDiff | SUPPORTING_ASSET | H1=Illustrative admission scenario: cosmology_astrophysics; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/cosmology_astrophysics/hypothesis_ledger.md | markdown | 361 | 14c355d2ddc7 |  |  |  | DUPLICATE_CANDIDATE | H1=Open model obligations; exact_sha_dup_with=atlas/ANA-000-ALEPH/levels/mssn/physics/hypothesis_ledger.md |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/cosmology_astrophysics/lean4/CosmologyAstrophysicsCore.lean | lean | 1856 | 655ed880aab0 |  |  |  | DUPLICATE_CANDIDATE | exact_sha_dup_with=atlas/ANA-000-ALEPH/levels/mssn/cosmology_astrophysics/lean4/CosmologyCore.lean |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/cosmology_astrophysics/lean4/CosmologyCore.lean | lean | 1856 | 655ed880aab0 |  |  |  | DUPLICATE_CANDIDATE | exact_sha_dup_with=atlas/ANA-000-ALEPH/levels/mssn/cosmology_astrophysics/lean4/CosmologyAstrophysicsCore.lean |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/cosmology_astrophysics/README.md | markdown | 983 | aeef30df00a2 |  |  | PrimDiff | SUPPORTING_ASSET | H1=Finite orders and boundary examples; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/cosmology_astrophysics/tests/test_adversarial_cosmology.py | python | 11859 | 0477e609ae1e | domain_cosmology_kernel,itertools,pathlib,pytest,sys |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/cosmology_astrophysics/tests/test_cosmology.py | python | 6157 | c1b95ab70131 | domain_cosmology_kernel,pathlib,pytest,sys |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/cosmology_astrophysics/tests/test_cosmology_astrophysics.py | python | 1801 | a94aad29b6be | domain_cosmology_astrophysics_kernel,pathlib,sys |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/cosmology_astrophysics/tests/test_relation_fraction.py | python | 669 | f5f9f6ce8a16 | domain_cosmology_kernel,pathlib,sys |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/llms/claim_ledger.md | markdown | 954 | c00fe7b37845 |  |  |  | SUPPORTING_ASSET | H1=Claim Ledger for Machine Learning, LLMs & Transformer Token Dynamics; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/llms/code/__init__.py | python | 22 | 65c8f4a28b78 |  |  |  | DUPLICATE_CANDIDATE | exact_sha_dup_with=atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/code/__init__.py(+4) |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/llms/code/domain_kernel.py | python | 965 | 273cda824745 | .domain_llms_kernel,domain_llms_kernel,pathlib,sys |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/llms/code/domain_llms_kernel.py | python | 16970 | 25528b29619d | dataclasses,typing |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/llms/code/llms_kernel.py | python | 957 | e2aeb87700dc | .domain_llms_kernel,domain_llms_kernel,pathlib,sys |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/llms/genesis_domain_llms.md | markdown | 3148 | 5ea87c097445 |  |  |  | SUPPORTING_ASSET | H1=Finite token and precedence examples; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/llms/hypothesis_ledger.md | markdown | 1573 | e74fbac32474 |  |  | PrimDiff | SUPPORTING_ASSET | H1=Hypothesis Ledger for Machine Learning, LLMs & Transformer Token Dynamics; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/llms/lean4/LlmsCore.lean | lean | 1781 | b889ce6ddf9b |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/llms/README.md | markdown | 1914 | a1924f696693 |  |  |  | SUPPORTING_ASSET | H1=10_llms — Domain Research Package; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/llms/tests/test_adversarial_llms.py | python | 2137 | 430751ba1013 | domain_llms_kernel,pathlib,sys |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/llms/tests/test_llms.py | python | 4566 | 68484b2006ce | domain_llms_kernel,pathlib,sys |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/mathematics/claim_ledger.md | markdown | 1708 | f9f69bfed868 |  |  |  | SUPPORTING_ASSET | H1=Claim Ledger for Pure Mathematics, Category Theory & Homological Algebra; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/mathematics/code/__init__.py | python | 22 | 65c8f4a28b78 |  |  |  | DUPLICATE_CANDIDATE | exact_sha_dup_with=atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/code/__init__.py(+4) |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/mathematics/code/domain_kernel.py | python | 391 | e2a24edc411a | domain_mathematics_kernel |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/mathematics/code/domain_mathematics_kernel.py | python | 9793 | ffea98a0be9c | dataclasses,typing |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/mathematics/code/mathematics_kernel.py | python | 396 | 7ca8dfdd6ac3 | domain_mathematics_kernel |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/mathematics/code/smith_normal_form.py | python | 14369 | a9a97708e663 | dataclasses,typing |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/mathematics/databases/README.md | markdown | 3061 | 90f71155d4d9 |  |  |  | SUPPORTING_ASSET | H1=Relational Database Schemas: Discrete Mathematics & Simplicial Homology; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/mathematics/genesis_domain_mathematics.md | markdown | 3218 | c7e1adcc9711 |  |  |  | SUPPORTING_ASSET | H1=Finite relations and simplicial examples; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/mathematics/hypothesis_ledger.md | markdown | 1481 | c836259b1ae4 |  |  | PrimDiff | SUPPORTING_ASSET | H1=Hypothesis Ledger for Pure Mathematics, Category Theory & Homological Algebra; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/mathematics/lean4/IntegralHomologyTorsion.lean | lean | 3674 | ed7e66841acd |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/mathematics/lean4/KSimplexHomology.lean | lean | 3493 | 321e6f2e442f |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/mathematics/lean4/MathematicsCore.lean | lean | 1794 | 6437ab423605 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/mathematics/lean4/SimplicialComplex.lean | lean | 7555 | 90a9124f0764 |  |  | One | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/mathematics/README.md | markdown | 2102 | a637f7188ff8 |  |  |  | SUPPORTING_ASSET | H1=2_mathematics — Domain Research Package; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/mathematics/tests/conftest.py | python | 305 | 37732c576a6b | pathlib,sys |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/mathematics/tests/test_adversarial_simplicial.py | python | 22483 | 41f9e9e2c57c | domain_mathematics_kernel,domain_physics_kernel,numpy,pathlib,pytest,random,scipy.spatial,sys |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/mathematics/tests/test_adversarial_smith_snf.py | python | 10066 | 7106e623f5b6 | pathlib,random,smith_normal_form,sys,typing |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/mathematics/tests/test_mathematics.py | python | 1813 | c8326e3a9411 | domain_mathematics_kernel,pathlib,sys |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/mathematics/tests/test_simplicial_complex.py | python | 6027 | 1e142a6a9491 | domain_mathematics_kernel,numpy,pytest |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/mathematics/tests/test_smith_normal_form.py | python | 4162 | 8a65ba7397dd | pathlib,smith_normal_form,sys |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/physics/claim_ledger.md | markdown | 1591 | 095a2fc0ff41 |  |  |  | SUPPORTING_ASSET | H1=Finite-model evidence ledger; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/physics/code/__init__.py | python | 22 | 65c8f4a28b78 |  |  |  | DUPLICATE_CANDIDATE | exact_sha_dup_with=atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/code/__init__.py(+4) |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/physics/code/cdt_matter_coupling.py | python | 12016 | 509aaa309052 | cdt_spectral_dimension,dataclasses,math,pathlib,random,sqlite3,typing |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/physics/code/cdt_overlap_evaluator.py | python | 10757 | bb22804addec | dataclasses,numpy,pathlib,sqlite3,typing |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/physics/code/cdt_spectral_dimension.py | python | 11129 | cfa6f483afea | __future__,dataclasses,math,pathlib,sqlite3,typing |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/physics/code/cdt_zolotarev_evaluator.py | python | 7757 | 4cc2eae58e98 | cdt_overlap_evaluator,dataclasses,math,numpy,pathlib,scipy.special,sqlite3,time |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/physics/code/domain_kernel.py | python | 313 | 82f6575d45e0 | domain_physics_kernel |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/physics/code/domain_physics_kernel.py | python | 10161 | 53773734f4eb | dataclasses,numpy,typing |  | PrimDiff | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/physics/code/higher_order_regge_cohomology.py | python | 15007 | 80603a8edf30 | __future__,collections,dataclasses,itertools,numpy,typing |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/physics/code/pachner_lp_scaling.py | python | 23167 | 9dbf41460398 | __future__,itertools,numpy,pathlib,random,scipy.optimize,sqlite3,time |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/physics/code/physics_kernel.py | python | 314 | 1a9d9b1177d6 | domain_physics_kernel |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/physics/code/regge_wdw_evaluator.py | python | 42386 | 11addfcb6351 | __future__,dataclasses,itertools,math,numpy,pathlib,scipy.optimize,sqlite3 |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/physics/databases/README.md | markdown | 499 | 2f7cc058cf46 |  |  |  | DUPLICATE_CANDIDATE | H1=Finite-example SQL schemas; exact_sha_dup_with=atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/databases/README.md |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/physics/databases/regge_wdw_schema.sql | sql | 14534 | f090ea0e457c |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/physics/genesis_domain_physics.md | markdown | 1854 | b6e57b8c5ea1 |  |  |  | SUPPORTING_ASSET | H1=Illustrative admission scenario: physics; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/physics/hypothesis_ledger.md | markdown | 361 | 14c355d2ddc7 |  |  |  | DUPLICATE_CANDIDATE | H1=Open model obligations; exact_sha_dup_with=atlas/ANA-000-ALEPH/levels/mssn/cosmology_astrophysics/hypothesis_ledger.md |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/physics/lean4/HigherOrderCohomologyCore.lean | lean | 3967 | 95a8222c91b0 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/physics/lean4/PhysicsCore.lean | lean | 1156 | 698d95465f40 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/physics/lean4/ReggeWdwCore.lean | lean | 2056 | 8e5b2bc56a58 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/physics/normal_forms/README.md | markdown | 276 | 1d63e0848561 |  |  |  | SUPPORTING_ASSET | H1=Moved; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/physics/README.md | markdown | 1748 | 66f622421aa9 |  |  |  | SUPPORTING_ASSET | H1=Finite geometry and operator examples; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/physics/tests/conftest.py | python | 340 | 5b4c4e6d0853 | pathlib,sys |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/physics/tests/test_cdt_matter_coupling.py | python | 3419 | 248d88b9e25f | cdt_matter_coupling,math,pathlib,random,subprocess,sys,yaml |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/physics/tests/test_cdt_overlap_fermions.py | python | 2247 | d6a1b5424343 | cdt_overlap_evaluator,numpy,pathlib,subprocess,sys,yaml |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/physics/tests/test_cdt_spectral_dimension.py | python | 2677 | 5d69a1a3bcdb | cdt_spectral_dimension,math,pathlib,subprocess,sys,yaml |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/physics/tests/test_cdt_zolotarev_overlap.py | python | 2715 | 6aa77630104a | cdt_zolotarev_evaluator,numpy,pathlib,subprocess,yaml |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/physics/tests/test_gr002_recreation.py | python | 3360 | fd1bafebfdbe | __future__,math,pytest,regge_wdw_evaluator |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/physics/tests/test_higher_order_regge_cohomology.py | python | 6448 | 3789eb320eb9 | higher_order_regge_cohomology,numpy,pathlib,sys |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/physics/tests/test_pachner_lp_scaling.py | python | 7880 | 843188a51c38 | pachner_lp_scaling,pathlib,pytest,random,sys,yaml |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/physics/tests/test_physics.py | python | 7501 | 0056604cb080 | domain_physics_kernel,numpy,pathlib,sys |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/physics/tests/test_regge_wdw_normal_forms.py | python | 11273 | 3ab623ad8734 | math,pathlib,pytest,regge_wdw_evaluator,subprocess,sys |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/mssn/README.md | markdown | 1680 | 6d848df3fb89 |  |  |  | SUPPORTING_ASSET | H1=MSS-N Domain Packages; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/pregen/01_containerless_ground_and_grammar.md | markdown | 17027 | 28d86a9c7776 |  |  | One,Terms | SUPPORTING_ASSET | H1=01 — Containerless Ground, Quiescence, and `pre_genesis.ebnf`; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/pregen/02_experience_reports_and_hidden_contributions.md | markdown | 18055 | a696380806bf |  |  | One,PrimDiff,Terms | SUPPORTING_ASSET | H1=02 — Experience Reports, Collapsed Records, and Hidden Contributions (Exercises 01–06); prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/pregen/03_primitive_difference_cut_and_non_transitivity.md | markdown | 18596 | 33a4f7e2651a |  |  | One,PrimDiff,Terms | SUPPORTING_ASSET | H1=03 — Primitive Difference, Symmetry Breaking, Cuts, and Non-Transitivity (Transcripts 03–0; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/pregen/04_cost_metrics_scaling_and_metatheory.md | markdown | 14884 | bd1db79b9a7b |  |  | PrimDiff | SUPPORTING_ASSET | H1=04 — Cost Metrics, Simplicial Scaling, Non-Forcing, and Metatheoretic Boundaries (Transcri; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/pregen/05_decision_memory_authority_and_handoff.md | markdown | 13140 | 18a871f7956d |  |  | One,WDP,PrimDiff,Terms | SUPPORTING_ASSET | H1=05 — Decision Memory, Authority Boundaries, and Cosmos Handoff (Exercises 10–12); prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/levels | atlas/ANA-000-ALEPH/levels/pregen/README.md | markdown | 14233 | 2b1d02ef6a47 |  |  | One,WDP,PrimDiff,Terms | SUPPORTING_ASSET | H1=Pre-Genesis Original-System Encyclopedia (`levels/`); prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_00_presentation_void.svg | svg | 10792 | a3130a2a178b |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_01_external_admission_datum.svg | svg | 9792 | dff31818f7bd |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_02_primitive_difference_separation.svg | svg | 10254 | b74d6d40d03c |  |  | PrimDiff | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_03_judgment_form_arities.svg | svg | 10324 | d8dccd3356a7 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_04_instance_admission.svg | svg | 11140 | 031346b6c445 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_05_metatheoretic_regime_state.svg | svg | 9994 | d819f2ea888b |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_06_minimal_candidate_response.svg | svg | 10236 | aa88509c8782 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_07_observational_context_profiles.svg | svg | 10342 | 7b47d830fb2f |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_08_structural_isomorphism_quotient.svg | svg | 9931 | 26364a892fd2 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_09_readings_branch_closure.svg | svg | 11135 | 0c24cc781708 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_10_epistemic_quarantine.svg | svg | 9837 | 17792e24d7b9 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_11_trace_algebra_confluence.svg | svg | 8778 | 2e184d8e2b1b |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_12_deterministic_replay_export.svg | svg | 8855 | 87332da27e42 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_13_primitive_passage_routing.svg | svg | 8974 | 8164aa54a257 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_14_search_exhaustion_gate.svg | svg | 8852 | 9aa35cecba5c |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_15_progress_licensing_contract.svg | svg | 8541 | 26322f9017f3 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_16_presentation_descent_coherence.svg | svg | 9301 | 34a3cf5eb9be |  |  | Terms | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_17_digest_identity_compression.svg | svg | 8650 | eb58820add18 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_18_discrete_cochain_fencing.svg | svg | 9128 | 652ec6e8e111 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_19_spectral_zeta_fencing.svg | svg | 8071 | a7d45272d587 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_20_autopoietic_reflection_symmetry.svg | svg | 8669 | 032984f3d9de |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_21_combinatorial_simplex_ceiling.svg | svg | 9129 | abd2c6de4cd9 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_ongoing_00_primordial_seed.svg | svg | 8504 | e7978e2b06b4 |  |  | One,Terms | SUPPORTING_ASSET | referenced |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_ongoing_01_relation_embedding.svg | svg | 8186 | 67e47f08fd8c |  |  | Terms | SUPPORTING_ASSET | referenced |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_ongoing_02_loop_ban_mss002.svg | svg | 9218 | 8af217268296 |  |  |  | SUPPORTING_ASSET | referenced |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_ongoing_03_discrete_cost_factor2.svg | svg | 7661 | a1f64534876d |  |  |  | SUPPORTING_ASSET | referenced |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_ongoing_04_bifurcation_lattice.svg | svg | 8011 | bbccfd4406b9 |  |  |  | SUPPORTING_ASSET | referenced |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_ongoing_05_monotone_mass_growth.svg | svg | 8401 | 1456bf6eb7ed |  |  |  | SUPPORTING_ASSET | referenced |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_ongoing_06_stage_embeddings.svg | svg | 8558 | ac4fa56a6170 |  |  |  | SUPPORTING_ASSET | referenced |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_ongoing_07_graph_reachability_closure.svg | svg | 8386 | e40f38fa72f7 |  |  |  | SUPPORTING_ASSET | referenced |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_ongoing_08_discrete_primal_dual.svg | svg | 7556 | 2607ab697959 |  |  |  | SUPPORTING_ASSET | referenced |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_ongoing_09_involution_swap.svg | svg | 8165 | 0419e2af69a4 |  |  |  | SUPPORTING_ASSET | referenced |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_ongoing_10_five_structural_ceilings.svg | svg | 7697 | e94ffacab2ab |  |  | One | SUPPORTING_ASSET | referenced |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_ongoing_11_positioned_confluence.svg | svg | 8015 | fc447824de98 |  |  |  | SUPPORTING_ASSET | referenced |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_ongoing_12_meta_layer_apparatus.svg | svg | 7146 | 942d09b8e077 |  |  |  | SUPPORTING_ASSET | referenced |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_ongoing_13_cycle_classification.svg | svg | 8249 | e4c0e5e9fd35 |  |  |  | SUPPORTING_ASSET | referenced |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_ongoing_14_bounded_search_horizon.svg | svg | 7496 | 6be2c7705150 |  |  | Terms | SUPPORTING_ASSET | referenced |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_ongoing_15_admission_record_boundary.svg | svg | 7520 | a1fb0904bd10 |  |  |  | SUPPORTING_ASSET | referenced |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_ongoing_16_derivation_lattice.svg | svg | 13095 | d14c2d24d876 |  |  |  | SUPPORTING_ASSET | referenced |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_ongoing_17_packaging_isolation.svg | svg | 12049 | 710ccb82b706 |  |  |  | SUPPORTING_ASSET | referenced |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_ongoing_18_leftovers_unboundedness.svg | svg | 10852 | 769d33bb17ca |  |  |  | SUPPORTING_ASSET | referenced |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_ongoing_19_round_r1_cancellation.svg | svg | 10951 | 283bccd5fdb2 |  |  | One | SUPPORTING_ASSET | referenced |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_ongoing_20_round_r2_state_raising.svg | svg | 11456 | 148d70a04d30 |  |  | Terms | SUPPORTING_ASSET | referenced |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/gen/genesis_ongoing_21_round_r3_twin_fills.svg | svg | 11850 | 1b205efe97de |  |  |  | SUPPORTING_ASSET | referenced |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/mssn/mss_00_ground.svg | svg | 7505 | 3d0a2d376b35 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/mssn/mss_01_symbol_genesis.svg | svg | 7770 | ea1d68121148 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/mssn/mss_02_relational_pairings.svg | svg | 9293 | 16e06f8a3aab |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/mssn/mss_03_abstract_simplices.svg | svg | 9912 | 388a8318b0ee |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/mssn/mss_04_simplex_graph_expansions.svg | svg | 8223 | 22a5147777a9 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/mssn/mss_05_regge_metric_simplices.svg | svg | 8296 | d041cee7fc10 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/mssn/mss_06_tower_extension_retraction.svg | svg | 8225 | b30ab572f1b4 |  |  | Terms | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/mssn/mss_07_transfer_operators_orbits.svg | svg | 8884 | c6a5b7dd4e04 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/mssn/mss_08_monadic_adjunction_cochains.svg | svg | 8922 | b17c72b04943 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/mssn/mss_09_dagger_monads_reversal.svg | svg | 8846 | 923ff8d45a6b |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/mssn/mss_10_spectral_epistemic_quarantine.svg | svg | 8479 | 7c89e617ecd7 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/mssn/mss_11_polygraph_confluence_peaks.svg | svg | 8904 | f287939f028f |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/mssn/mss_12_observer_stack_dda.svg | svg | 10800 | a7f87c96e643 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/mssn/mss_13_alternation_cycle_detection.svg | svg | 8569 | 7c287e3da06d |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/mssn/mss_14_bounded_quantifier_grammar.svg | svg | 9178 | c63d3cabe49b |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/mssn/mss_15_rbg_authority_separation.svg | svg | 8892 | 34ab1621515a |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/mssn/mss_16_filtered_ind_objects.svg | svg | 8080 | aa58c8731b75 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/mssn/mss_17_per_lift_dialects.svg | svg | 9486 | 585432d7b778 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/mssn/mss_18_discrete_hodge_decomposition.svg | svg | 8671 | dbe297c755f9 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/mssn/mss_19_zeta_spectral_shadow.svg | svg | 7954 | 049da83f3c60 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/mssn/mss_20_autopoietic_reflection.svg | svg | 8624 | 0ccbe024f3e3 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/mssn/mss_21_discrete_4d_regge_curvature.svg | svg | 9477 | 41d0d1f7a63f |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/sn/sn_00_ground.svg | svg | 2261 | ff15bf917479 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/sn/sn_01_symbol_genesis.svg | svg | 2183 | 5bb6dceff0fc |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/sn/sn_02_relational_pairings.svg | svg | 2121 | d6476cdddb1a |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/sn/sn_03_abstract_simplices.svg | svg | 2063 | 746e95775f8d |  |  | One | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/sn/sn_04_simplex_graph_expansions.svg | svg | 2246 | 0a2d85e00371 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/sn/sn_05_regge_metric_simplices.svg | svg | 2075 | 0da650fe6b9d |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/sn/sn_06_tower_extension_retraction.svg | svg | 1706 | 9226633ff5c3 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/sn/sn_07_transfer_operators_orbits.svg | svg | 2107 | 62cdfe9e6e1c |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/sn/sn_08_monadic_adjunction_cochains.svg | svg | 2037 | 6f841b6f0835 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/sn/sn_09_dagger_monads_reversal.svg | svg | 1975 | e77755857861 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/sn/sn_10_spectral_epistemic_quarantine.svg | svg | 2037 | 23571c254017 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/sn/sn_11_polygraph_confluence_peaks.svg | svg | 2019 | aad722369d86 |  |  | One | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/sn/sn_12_observer_stack_dda.svg | svg | 1949 | 7cb0e696f7ae |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/sn/sn_13_alternation_cycle_detection.svg | svg | 2079 | 9d677e528ed7 |  |  | One | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/sn/sn_14_bounded_quantifier_grammar.svg | svg | 2029 | 8122eca51aa2 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/sn/sn_15_rbg_authority_separation.svg | svg | 2033 | 1b3f7289d277 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/sn/sn_16_filtered_ind_objects.svg | svg | 2029 | 7d9a862b9c27 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/sn/sn_17_per_lift_dialects.svg | svg | 2047 | aa28befda4a5 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/sn/sn_18_discrete_hodge_decomposition.svg | svg | 2019 | 45ef14b4d99e |  |  | One | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/sn/sn_19_zeta_spectral_shadow.svg | svg | 1848 | c1cb9e9a4ec5 |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/sn/sn_20_autopoietic_reflection.svg | svg | 2001 | 18b119fcedcc |  |  | One | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/images | atlas/ANA-000-ALEPH/images/sn/sn_21_discrete_4d_regge_curvature.svg | svg | 2087 | a0181e4ef06b |  |  |  | SUPPORTING_ASSET | unreferenced_by_md_tex_json_in_checked_roots |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/00_workload.json | json | 1903 | 94cf38cc5374 |  |  | AlephIR | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/01_candidates.json | json | 301 | bc58a2143c57 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/02_generator.json | json | 1601 | 13aab29a0483 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/03_substitutions.json | json | 1371 | 76a8a1ce0f24 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/04_cost.json | json | 1083 | 0e77e624fc9d |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/adjudicated.tsv | tsv | 2526 | 29e94933fe12 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/aleph_ir_004_compression_experiments.md | markdown | 25929 | d470a0c99d8a |  |  | One,AlephIR | SUPPORTING_ASSET | H1=ALEPH-IR-004 compression experiments; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/aleph_ir_consolidation_2026_12_25.md | markdown | 28398 | 5c6a37ae9dd4 |  |  | AlephIR | SUPPORTING_ASSET | H1=Aleph IR consolidation — census and verdicts (2026-12-25); prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/aleph_ir_nf.md | markdown | 12211 | e697b01b4842 |  |  | One | SUPPORTING_ASSET | H1=Aleph and Math \| Detecting normal forms in Lean; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/aleph_ir_source_readme.md | markdown | 16231 | 4a771c1a5853 |  |  | One,AlephIR | SUPPORTING_ASSET | H1=aleph_ir — typed declaration IR and normal-form detector; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/ana_absorption_inventory.json | json | 1617 | f47a3f5fa38c |  |  | AlephIR | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/benchmarks.jsonl | jsonl | 19255 | 11a5348be434 |  |  | One | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/canonical_counterexamples.json | json | 176 | 3942e15cd827 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/checkpoint.json | json | 204 | 778ce0b7ff95 |  |  | AlephIR | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/checkpoints.md | markdown | 6102 | 66773f3220f9 |  |  | One,AlephIR | SUPPORTING_ASSET | H1=MUSE-IR-004 — Which distinctions must survive? Checkpoints; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/claim_ledger.md | markdown | 23151 | 68bc5b5d4bd9 |  |  | One,AlephIR | SUPPORTING_ASSET | H1=Claim ledger — MUSE-IR-001 + MUSE-IR-002 remediation; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/cleanup_ledger_2026_12_25.md | markdown | 11636 | 884038ee6b3d |  |  | AlephIR | SUPPORTING_ASSET | H1=AlephIR silo cleanup ledger — 2026-12-25; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/codex_followup.md | markdown | 1412 | 16c71591aad0 |  |  |  | SUPPORTING_ASSET | H1=Codex follow-up for the last-literal report; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/contract.yaml | yaml | 1210 | 8a19964852ef |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/convergence.md | markdown | 13706 | 5a0b159d3c7f |  |  | AlephIR | SUPPORTING_ASSET | H1=Aleph IR V1 convergence; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/convergence_v1.json | json | 361694 | b9460c7df7ed |  |  | AlephIR | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/cp1_report.md | markdown | 16881 | 241108fbb292 |  |  | One,AlephIR | SUPPORTING_ASSET | H1=MUSE-IR-004 Checkpoint 1 + owners inspection; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/cross_corpus_structural_compression.md | markdown | 8913 | 18ef4f055414 |  |  | AlephIR | SUPPORTING_ASSET | H1=Cross-corpus structural compression; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/custody.md | markdown | 1528 | 60c38188bfed |  |  | AlephIR | SUPPORTING_ASSET | H1=AlephPilot custody; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/dag_parity_sample.jsonl | jsonl | 2336 | 2aac49019729 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/decisions.md | markdown | 22294 | bdef4ceebd0e |  |  | One,WDP,AlephIR | SUPPORTING_ASSET | H1=Aleph IR Architectural Decisions; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/declaration_audit.md | markdown | 14511 | 240e0e5ff49b |  |  | One,AlephIR | SUPPORTING_ASSET | H1=Declaration audit and discovery; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/distinctions_readme.md | markdown | 1908 | 2dc36fbec85c |  |  | AlephIR | SUPPORTING_ASSET | H1=MUSE-IR-004 — Distinctions; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/dts_len2.json | json | 407 | bff0e77b59d2 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/dts_len2.receipt.json | json | 7206 | bacb18c597b6 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/dual_vertical_implementation_plan.md | markdown | 19270 | 28f105837ecd |  |  | One,AlephIR | SUPPORTING_ASSET | H1=Aleph IR: Dual-Vertical Implementation Plan (Work Package A & Work Package B); prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/experiments.json | json | 2246 | 430e2278d236 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/expr_dag.md | markdown | 5486 | a16ffcf744dd |  |  | One,AlephIR | SUPPORTING_ASSET | H1=From Lean expressions to One; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/followup_differential.txt | txt | 8902 | 5f53d3d97378 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/followup_import_audit.txt | txt | 1246 | 047a3663b13d |  |  |  | DUPLICATE_CANDIDATE | exact_sha_dup_with=atlas/ANA-000-ALEPH/docs/import_audit.txt |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/followup_lake_build.txt | txt | 20177 | 4eacdce0d56b |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/fugu_ultra_exchange.json | json | 582 | 6c8673676e0f |  |  | One,AlephIR | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/01_the_first_mark.md | markdown | 10459 | 4d93ccd2fd61 |  |  | One | SUPPORTING_ASSET | H1=The first mark, and what you must bring to see it; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/02_two_things_no_names.md | markdown | 7822 | 17c6b244244a |  |  | PrimDiff | SUPPORTING_ASSET | H1=Two Things, No Names; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/02b_the_mirror.md | markdown | 8659 | 8ca165248d76 |  |  |  | SUPPORTING_ASSET | H1=The Mirror; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/03_what_is_primitive.md | markdown | 10417 | 12330b964848 |  |  | WIR | SUPPORTING_ASSET | H1=What is primitive in one arrow between two dots; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/03b_the_flip_and_the_ladder.md | markdown | 8990 | dbc5df000cb0 |  |  |  | SUPPORTING_ASSET | H1=The flip that undoes itself, and the ladder of occurrences; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/04_the_sign_character.md | markdown | 10283 | 407ac1748683 |  |  | One | SUPPORTING_ASSET | H1=The Swap Tally and the Twisted Loop; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/05_what_you_may_forget.md | markdown | 9667 | 52b92c8c6749 |  |  | One | SUPPORTING_ASSET | H1=What you may forget, and what it costs to tell things apart; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/05b_keeping_and_refusing.md | markdown | 10203 | 538d5b5e875f |  |  |  | SUPPORTING_ASSET | H1=A notebook, a doorkeeper, and the price of looking; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/06_locally_fine_globally_stuck.md | markdown | 11715 | 48fe480a46d4 |  |  |  | SUPPORTING_ASSET | H1=Locally Fine, Globally Stuck; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/07_witnessed_difference.md | markdown | 8770 | 6d09b3f661cf |  |  | WDP | SUPPORTING_ASSET | H1=What "Witnessed" Adds to "Different"; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/07b_way_of_seeing.md | markdown | 8919 | 29165cb1d147 |  |  | One | SUPPORTING_ASSET | H1=One Way of Seeing: Counting Sweets Into Jars; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/08_what_a_shadow_eats.md | markdown | 10650 | ea68cab34101 |  |  | WDP,PrimDiff | SUPPORTING_ASSET | H1=What a Shadow Eats; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/09_from_dots_to_a_line.md | markdown | 8619 | 89db06d56b4f |  |  | One | SUPPORTING_ASSET | H1=From Dots to a Line; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/10_what_a_rule_follower_can_do.md | markdown | 8442 | f756aebd8a30 |  |  |  | SUPPORTING_ASSET | H1=What a Rule-Follower Can Do; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/11_stages_and_the_ledger.md | markdown | 14122 | 34ed30d5fbb4 |  |  | One | SUPPORTING_ASSET | H1=Stages S(n): the open list and the receipt book; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/11b_smallest_alphabets.md | markdown | 15091 | 75a44a00f607 |  |  | One | SUPPORTING_ASSET | H1=The Smallest Alphabet That Can Still Say It; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/12_the_genesis_ladder.md | markdown | 11569 | 2aa96a874a52 |  |  | One,PrimDiff,GenOngoing | SUPPORTING_ASSET | H1=The Genesis ladder; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/12b_a_language_for_saying_only_what_you_have.md | markdown | 6445 | 942afe168005 |  |  | GenOngoing | SUPPORTING_ASSET | H1=A language for saying only what you have; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/13_finite_quantum_next_door.md | markdown | 10764 | 2ad5db6ae55f |  |  |  | SUPPORTING_ASSET | H1=The Far-Apart Coin Game, and the Sibling Repository Next Door; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/architecture_blueprint.md | markdown | 15486 | 34fbd1fd16f0 |  |  | One,WDP,PrimDiff,GenOngoing,Terms | SUPPORTING_ASSET | H1=Omega Codex Cosmos Atlas — Chunk 0 Architecture Blueprint; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/boundary_weights.md | markdown | 4274 | fae9660536c9 |  |  |  | SUPPORTING_ASSET | H1=Why do the corners cancel?; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/campaign_audit.md | markdown | 11241 | 5bf64d189ec2 |  |  | One,WDP | SUPPORTING_ASSET | H1=What could two parties recover from the same report?; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/clock_and_cone.md | markdown | 4272 | 6513259e7380 |  |  | Terms | SUPPORTING_ASSET | H1=What would calibrate a clock?; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/closure_continuation.md | markdown | 3272 | 16bacaa5ad86 |  |  |  | SUPPORTING_ASSET | H1=Can you still use yesterday’s move?; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/cosmology__dag.md | markdown | 14084 | bacffce81350 |  |  |  | SUPPORTING_ASSET | H1=Dependency map; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/cosmology_readme.md | markdown | 17145 | 79761dbf453c |  |  | One,PrimDiff | SUPPORTING_ASSET | H1=A cosmology without an outside viewer; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/cosmology_research_projects.md | markdown | 26327 | e683e01bde98 |  |  | PrimDiff,Alpha | SUPPORTING_ASSET | H1=Guide to the 19L57G1 research experiments; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/cosmology_source_index.tsv | tsv | 559783 | 3e2f7f0bbcc9 |  |  | One,WDP,PrimDiff,Alpha | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/cosmology_source_review.md | markdown | 27000 | 612327947371 |  |  | One,PrimDiff | SUPPORTING_ASSET | H1=What you proved in Lean; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/cosmology_try_it.html | html | 7380 | 3ca3b6c7a747 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/coverage_ledger.json | json | 540226 | 8af4a48de6b7 |  |  | PrimDiff,Alpha,Terms | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/crossover_questions.md | markdown | 9518 | c5aaef238bd1 |  |  | Terms | SUPPORTING_ASSET | H1=Does agreement at every finite stage give you a world?; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/decision_memory/consultations.json | json | 6228 | 137bfbfbbba6 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/decision_memory/README.md | markdown | 847 | 0109669abdf8 |  |  |  | SUPPORTING_ASSET | H1=Unpointed decision memory; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/decision_memory/receipt.json | json | 2737 | 83c90be4c534 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/decision_memory/reference_review.json | json | 740 | b61881fbc070 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/decision_memory/replay.py | python | 17630 | 4abc45217b8e | argparse,dataclasses,hashlib,json,omega_engine_operations.domain.rop.result,omega_engine_woland.entrypoints.researcher_cli,omega_engine_woland.infrastructure.researcher.native_research_host,pathlib |  | One | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/docs__supply_erasure_note.md | markdown | 8669 | 1af40433f6b8 |  |  |  | SUPPORTING_ASSET | H1=Supply erasure at the replay level (Genesis, genesis_primitives); prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/epic_omega_codex_eschaton.md | markdown | 34632 | 45d275c0725b |  |  | One,WDP,PrimDiff,Alpha,Terms | SUPPORTING_ASSET | H1=EPIC: Omega Codex Eschaton — Genesis-to-Cosmos Piecemeal Reconstruction, Education & DAG C; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/factor_domains.md | markdown | 4426 | 4192a771731f |  |  | Terms | SUPPORTING_ASSET | H1=Where does the answer have to agree?; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/finite_quantum_fixtures.md | markdown | 5356 | cf54f680e6e5 |  |  |  | SUPPORTING_ASSET | H1=Can one mark serve nine questions?; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/genesis_reconstruction.md | markdown | 31506 | 907bb2d8402d |  |  | Terms | SUPPORTING_ASSET | H1=Genesis Reconstruction; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/glossary.md | markdown | 10907 | 168f77bcd157 |  |  | One,WIR | SUPPORTING_ASSET | H1=Glossary; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/how_we_know__integration_waves.md | markdown | 10677 | 0ec96b2d2d7a |  |  | One,GenOngoing | SUPPORTING_ASSET | H1=Integration waves: moving house one labelled box at a time; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/how_we_know__reading_the_map.md | markdown | 7628 | d6c5980ef3dd |  |  | PrimDiff | SUPPORTING_ASSET | H1=Reading the map: the derivation graph and a receipt; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/how_we_know__status_words.md | markdown | 5165 | ad8de46df19d |  |  | One | SUPPORTING_ASSET | H1=The six status words; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/interpreter_limits.md | markdown | 3875 | b18d824459e7 |  |  |  | SUPPORTING_ASSET | H1=What can a table of interpreters describe?; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/language_spec.md | markdown | 12265 | 25f26c3f2c71 |  |  |  | SUPPORTING_ASSET | H1=Admit; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/live_transition_handoff.md | markdown | 1854 | b2d681fe7ca6 |  |  |  | SUPPORTING_ASSET | H1=Independent review question for S1.3; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/machine_context.json | json | 39293 | c2980f4c0cae |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/meta_theory_deep_research_report.md | markdown | 96363 | e52914747f72 |  |  | One,WDP,PrimDiff,Alpha,Terms | SUPPORTING_ASSET | H1=Genesis / 19L57G1 as a Meta-Foundational Substrate for Formal World Models; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/network_fidelity.md | markdown | 3596 | 121eccd1a4fb |  |  |  | SUPPORTING_ASSET | H1=What comes back after a trip around the square?; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/observer_pairs.md | markdown | 4136 | 090a93dd0b8d |  |  | One | SUPPORTING_ASSET | H1=What can you read from a pile of cards?; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/observer_visibility.md | markdown | 26701 | 65f8664f34bc |  |  | Terms | SUPPORTING_ASSET | H1=What does a zero report let you conclude?; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/passage_attachment.md | markdown | 4507 | 46ce37850a9a |  |  |  | SUPPORTING_ASSET | H1=Can repairing a view add a vertex?; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/pointed_occurrence.md | markdown | 4446 | cf7c4b69b261 |  |  | One | SUPPORTING_ASSET | H1=What does one arrow account for?; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/primitive_witness.md | markdown | 3850 | 90db1e9635db |  |  | One | SUPPORTING_ASSET | H1=When does a mark give you two?; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/primitives_monograph.md | markdown | 42107 | 374cabc322bf |  |  | One,WDP,PrimDiff | SUPPORTING_ASSET | H1=Genesis Primitives Monograph: Foundational Structures, Composed Types & Formal Carrier Spe; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/projection_quotient_descent.md | markdown | 12463 | 71ef768f1982 |  |  | Terms | SUPPORTING_ASSET | H1=Projection, Quotient, Obstruction, and Descent; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/reading_f_classes.md | markdown | 14136 | 3e9341488557 |  |  | One,PrimDiff,Terms | SUPPORTING_ASSET | H1=How many ways can two entries tell 1 from 2?; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/relative_compression.md | markdown | 4388 | 567bdd71da20 |  |  | One,Terms | SUPPORTING_ASSET | H1=How many piles does your question need?; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/report_collision.md | markdown | 4199 | f900ed406567 |  |  | One,PrimDiff | SUPPORTING_ASSET | H1=Can the record tell you how many times you tried?; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/response_prices.md | markdown | 4555 | a1bf3bcbe01d |  |  |  | SUPPORTING_ASSET | H1=What does it cost to tell two data apart?; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/stage_refinement.md | markdown | 3726 | 3ef4fc58dca4 |  |  |  | SUPPORTING_ASSET | H1=Which card did you start with?; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/succession_and_duration.md | markdown | 22877 | 4523d519e6c4 |  |  | One,Alpha | SUPPORTING_ASSET | H1=What can the last page of a history tell you?; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/supply_and_demand.md | markdown | 3371 | 3e794dc3268d |  |  |  | SUPPORTING_ASSET | H1=What makes the empty sheet change?; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/transport_and_obstruction.md | markdown | 14785 | 8cad27568ea7 |  |  |  | SUPPORTING_ASSET | H1=Can you read the inside from the boundary?; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/verify_archived_profiles.py | python | 3603 | 7152f9b054ce | argparse,os,pathlib,subprocess,sys,tempfile,verify_obs_descent |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/verify_obs_descent.py | python | 12954 | e970ef6e7c17 | argparse,hashlib,json,pathlib,re,subprocess,tomllib |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/wdp_integration.md | markdown | 6305 | 449c00538d54 |  |  | WDP | SUPPORTING_ASSET | H1=Genesis in the Witnessed Difference Programme; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/window_capacity.md | markdown | 7415 | f8b12f03db1f |  |  |  | SUPPORTING_ASSET | H1=When do all local readers miss the same distinction?; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/witness_erasure_and_budget.md | markdown | 6052 | fd76a91ecf36 |  |  |  | SUPPORTING_ASSET | H1=Which end did you erase?; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/gen/worked_examples_appendix.md | markdown | 6845 | ebe0d6592e20 |  |  | WDP,Terms | SUPPORTING_ASSET | H1=Omega Codex Cosmos Atlas — Worked Finite Examples & Reference Tables; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/heldout.md | markdown | 2817 | 5fecf170c0c6 |  |  |  | SUPPORTING_ASSET | H1=HELDOUT — pre-registered predictions (MUSE-IR-004 CP3); prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/implementation_status.md | markdown | 18983 | df49435d0a34 |  |  | One,AlephIR | SUPPORTING_ASSET | H1=Implementation status — MUSE-IR-001 + MUSE-IR-002 remediation; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/import_audit.txt | txt | 1246 | 047a3663b13d |  |  |  | DUPLICATE_CANDIDATE | exact_sha_dup_with=atlas/ANA-000-ALEPH/docs/followup_import_audit.txt |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/lake_build.txt | txt | 20300 | c781e0ed502c |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/laws.tsv | tsv | 4006 | 3e13cd96fa3a |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/llr_laws2_contains_sorry_ax.txt | txt | 6609 | 8d76f59cba5c |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/llr_readme.md | markdown | 7678 | 55eaa73352dc |  |  | AlephIR | SUPPORTING_ASSET | H1=Last-literal report audit harness; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/llr_superseded_readme.md | markdown | 210 | 34d5e843a9ef |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/merged_final.md | markdown | 242397 | ba6b4130b83d |  |  | One,PrimDiff,AlephIR | SUPPORTING_ASSET | H1=Address semantics, as far as a scan went; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/physics_claim_cleanup.md | markdown | 8699 | b58b91286641 |  |  |  | SUPPORTING_ASSET | H1=Physics claim and implementation cleanup; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/pilot_readme.md | markdown | 2847 | 4e5a3fce8503 |  |  | AlephIR | SUPPORTING_ASSET | H1=Aleph IR and normal-form pilot; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/pr1274_evaluation.md | markdown | 1240 | ffb68b2ff1ea |  |  |  | SUPPORTING_ASSET | H1=PR #1274 corpus evaluation (MUSE-IR-003); prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/pregen_sn_mssn.md | markdown | 36826 | aeb378b63e18 |  |  | One,Terms | SUPPORTING_ASSET | H1=From `<>` to a Directed Cut: Pre-Genesis, the $S(n)$ Tower, and MSS-N; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/proof.md | markdown | 10519 | f59d72a00b3a |  |  | Terms | SUPPORTING_ASSET | H1=PROOF — marked partition characterization (MUSE-IR-004 CP3); prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/readme_transport_ir.md | markdown | 20733 | 9ed676b669d7 |  |  | One,AlephIR | SUPPORTING_ASSET | H1=Transport IR slice (`aleph_ir/transport_ir.py`); prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/receipt.v1.json | json | 21046 | e95e4894c472 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/receipt.v2.json | json | 5582 | 642ab6af8b82 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/redundant.json | json | 616 | 844669258a3c |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/redundant.receipt.json | json | 3705 | 7a4fb80403a4 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/reference_sweep.txt | txt | 904 | be1617cdabe4 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/remediation_log.md | markdown | 27925 | f96dbcdee7cc |  |  | One,AlephIR | SUPPORTING_ASSET | H1=Remediation log (MUSE-IR-002); prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/report_cp2.md | markdown | 7628 | b2f5a92380f0 |  |  |  | SUPPORTING_ASSET | H1=MUSE-IR-004 Checkpoint 2 — Finite Quotient Tool + Independent Checker; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/report_cp3.md | markdown | 6141 | ae15cd339850 |  |  | AlephIR | SUPPORTING_ASSET | H1=REPORT — MUSE-IR-004 Checkpoint 3; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/report_cp4.md | markdown | 9726 | 4417f1f92b90 |  |  | One | SUPPORTING_ASSET | H1=MUSE-IR-004 Checkpoint 4 — Report; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/reproduced_draft_build.txt | txt | 20908 | 988fdf3692c2 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/reproduction_manifest.json | json | 3439 | 6b3c4a93945e |  |  | AlephIR | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/research_aleph_ir_006_mergedjson.json | json | 60443 | a1bb839ccc53 |  |  | AlephIR | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/research_aleph_ir_006_mergedmarkdown.md | markdown | 982796 | 95f892dff15c |  |  | One,PrimDiff,AlephIR | SUPPORTING_ASSET | H1=ALEPH-IR-006 common research packet; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/research_aleph_ir_006_mergedtext.txt | txt | 10879 | 432561885d72 |  |  | AlephIR | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/research_aleph_ir_006_reconstruction_experiment_001.md | markdown | 40379 | ccc25aca16b6 |  |  | One,AlephIR,Terms | SUPPORTING_ASSET | H1=Reconstruction Experiment 001 — Dual-Vertical Convergence Report; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/result.json | json | 299 | 9a6181ca7d37 |  |  | AlephIR | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/results.tsv | tsv | 2525 | dcab83d1eed3 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/retrieval_query_set_v1.jsonl | jsonl | 8211 | d1b862621a84 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/roadmap.md | markdown | 32148 | bb0a561f4549 |  |  | One,AlephIR | SUPPORTING_ASSET | H1=Aleph IR Product Roadmap; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/schema_v1.json | json | 2124 | 59f5dacc7d65 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/sources.json | json | 3379 | d37d9b58af95 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/spec.md | markdown | 9168 | 5b89de048e91 |  |  |  | SUPPORTING_ASSET | H1=MUSE-IR-004 Checkpoint 2 — Finite Quotient: Input & Receipt Specification (v1); prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/src_20261213_025_fig_bolshaya_shtuka.jpg | binary_image | 123644 | e73d082919ce |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/summary_page_cp4.md | markdown | 3404 | 61a7866b338b |  |  | Terms | SUPPORTING_ASSET | H1=The quotient must keep every distinction some word can see; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/test_plan.md | markdown | 24398 | 58d36893b2e0 |  |  | One,AlephIR | SUPPORTING_ASSET | H1=Aleph IR Persistent Test Plan; prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/docs | atlas/ANA-000-ALEPH/docs/toolchain_mismatch.record.json | json | 295 | eaf6a1d72344 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-000-ALEPH/archive_historical | atlas/ANA-000-ALEPH/archive_historical/minus_one.md | markdown | 87568 | 39241d03e375 |  |  | One | HISTORICAL_FROZEN | H1=Missing primitive diagnosis; frozen historical provenance; read-only |
| atlas/ANA-000-ALEPH/archive_historical | atlas/ANA-000-ALEPH/archive_historical/minus_one_to_toe.md | markdown | 113445 | b2f65773969f |  |  | One,PrimDiff | HISTORICAL_FROZEN | H1=MinusOneToTOE.lean — Complete Constructive Synthesis:; frozen historical provenance; read-only |
| atlas/ANA-000-ALEPH/archive_historical | atlas/ANA-000-ALEPH/archive_historical/minus_one_to_toe_further_research.md | markdown | 178440 | 7fce07e51744 |  |  | One,PrimDiff,AlephIR | HISTORICAL_FROZEN | H1=MinusOne to TOE: Consolidated Mathematical Analysis; frozen historical provenance; read-only |
| atlas/ANA-000-ALEPH/archive_historical | atlas/ANA-000-ALEPH/archive_historical/minus_one_to_toe_further_research_targets_v001.md | markdown | 251543 | 6745c8b3ca15 |  |  | One,AlephIR | HISTORICAL_FROZEN | H1=Target 1 — Exact Constructive Price of Factoring Failure: $\neg\mathrm{Factors} \Rightarro; frozen historical provenance; read-only |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/aleph_finite_models.py | python | 12220 | 570d99edd5fb | __future__,collections.abc,dataclasses,enum,functools,typing |  |  | CANONICAL_OWNER | executable Python control/model |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/aleph_ir_distinctions_check.py | python | 6515 | 30d545251589 | itertools |  | AlephIR | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/check_grammars.py | python | 13213 | fb1ba7d24f73 | __future__,argparse,functools,importlib.util,json,omega_engine_pfp.domain.tower,pathlib,re |  | One | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/check_mssn.py | python | 2066 | d869e3212daf | __future__,check_grammars,json,pathlib,sys |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/check_pre_genesis.py | python | 4561 | fc1e1a2f5704 | __future__,check_grammars,json,pathlib,sys,typing |  |  | CANONICAL_OWNER | executable Python control/model |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/chunk1_rungs01_controls.py | python | 14888 | 270e20df0dd8 | __future__,dataclasses,itertools,json,pathlib,typing |  |  | CANONICAL_OWNER | executable Python control/model |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/chunk2_sn_endogenous_controls.py | python | 11458 | 50838bfcb15f | __future__,itertools,typing |  | One | CANONICAL_OWNER | executable Python control/model |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/chunk3_foc_bell_controls.py | python | 6228 | bbce97d7d026 | __future__,fractions,itertools |  |  | CANONICAL_OWNER | executable Python control/model |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/chunk4_auth_wdp_controls.py | python | 8147 | 6d78252ce247 | __future__,itertools,math |  | WDP,Terms | CANONICAL_OWNER | executable Python control/model |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/apartness.py | python | 4058 | 6f92a02923fb | __future__,itertools,typing |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/attachment_ladder.py | python | 2680 | 29f99b3107ea | .primitive_passage,__future__,typing |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/canonical.py | python | 8000 | 3f4e2f004126 | __future__,collections.abc,dataclasses,fractions,functools,json,types,typing |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/check_genesis.py | python | 1459 | 768561b61339 | __future__,check_grammars,json,pathlib,sys |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/controller_category.py | python | 2737 | f0dd6464651a | .primitive_passage,__future__,itertools,typing |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/demos__demo_01_genesis_ascent.py | python | 13323 | 07bb3b300690 | __future__,importlib.util,pathlib,sys |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/demos__demo_02_observer_presheaf_cech_bell.py | python | 6538 | 04b61f06ac5a | __future__,importlib.util,pathlib,sys |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/demos__demo_03_regge_cech_curvature.py | python | 10964 | 44f13cc1f39d | __future__,importlib.util,math,pathlib,sys |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/demos__demo_04_sheaf_hott_quantum_regge.py | python | 14532 | 35bc5b32e449 | __future__,fractions,importlib.util,pathlib,sys |  | WDP | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/derivation_engine.py | python | 6721 | da4b109f418d | .canonical,.seed_and_regime,__future__,dataclasses,typing |  | One | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/endogenous_fidelity.py | python | 2129 | f0bf2f718d14 | .canonical,.represented_progress,__future__,dataclasses,typing |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/hott_primitives.py | python | 8963 | 29d95572e755 | __future__,dataclasses,typing |  | WDP | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/observer_inventory.py | python | 17403 | bedd2ec7d5aa | .canonical,.seed_and_regime,__future__,dataclasses,itertools,math,typing |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/omega_codex_eschaton__audit_coverage.py | python | 18422 | 53efcd133983 | argparse,csv,hashlib,json,pathlib,subprocess,tomllib |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/omega_codex_eschaton__generate_handout.py | python | 45030 | 12feb8167482 | __future__,argparse,dataclasses,fitz,fractions,hashlib,html,json |  | Terms | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/presentation_relativity.py | python | 2050 | 64d203636849 | .canonical,__future__,dataclasses,typing |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/primitive_contact.py | python | 3286 | 62daef4d8e8e | .canonical,__future__,dataclasses,typing |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/primitive_difference.py | python | 9731 | c15822e85473 | .canonical,__future__,dataclasses,typing |  | PrimDiff | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/primitive_passage.py | python | 11016 | efe90889b356 | .canonical,__future__,dataclasses,typing |  | One | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/quantum_regge.py | python | 16211 | 17813f277cff | .simplicial_complex,__future__,cmath,dataclasses,math,typing |  | WDP | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/refusal_and_boundary.py | python | 9825 | e4e2201b5ded | .canonical,__future__,dataclasses,typing |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/renaming_structure.py | python | 2235 | 8fe56b931425 | __future__,itertools |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/represented_progress.py | python | 2563 | cbee3eced8e4 | .canonical,__future__,dataclasses,typing |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/seed_and_regime.py | python | 10483 | 3be7320baaaf | .canonical,__future__,dataclasses,typing |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/sheaf_theory.py | python | 26854 | be3a11c1d17d | __future__,dataclasses,fractions,itertools,typing |  | WDP | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/simplicial_complex.py | python | 27675 | c65e4003b446 | .canonical,.observer_inventory,__future__,dataclasses,math,typing |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/stable_content.py | python | 1302 | aae5e7e88bdf | .primitive_passage,__future__,typing |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/tests/test_audit_coverage.py | python | 2321 | 8d9863ba8542 | audit_coverage,json,pathlib,tempfile,unittest,unittest.mock |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/tests/test_genesis_grammar.py | python | 1253 | 908d3e2e3e8f | __future__,check_grammars,json,pathlib,pytest,sys |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/tests/test_genesis_primitives.py | python | 35007 | 2d1fa8502a06 | __future__,dataclasses,importlib.util,math,pathlib,pytest,re,shutil |  | PrimDiff | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/tests/test_primitive_boundaries.py | python | 9543 | c5e3d899926e | __future__,dataclasses,fractions,importlib,json,pytest |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/tests/test_sheaf_hott_quantum_regge.py | python | 23190 | 4c7face4174f | __future__,fractions,importlib.util,math,pathlib,pytest,sys |  | WDP | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/tests/test_supply_erasure.py | python | 3775 | 6aeb0981b630 | __future__,importlib.util,pathlib,random,sys |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/trace_algebra.py | python | 3367 | 3363391bcd3b | .canonical,.primitive_passage,.transition_and_trace,__future__,dataclasses,typing |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/transition_and_trace.py | python | 6507 | 6d30fb354be7 | .canonical,.primitive_passage,__future__,dataclasses,typing |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/gen/weight_profile.py | python | 2933 | 2cc95925aad9 | __future__,typing |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/mssn_codec.py | python | 23647 | 56626b2520b7 | __future__,dataclasses,re,typing |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/mssn_extended_codec.py | python | 7311 | 53b22e336659 | __future__,math,re,typing |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/observation_construction.py | python | 10338 | 93351a167362 | __future__,dataclasses,fractions,itertools,typing |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/pyproject.toml | toml | 70 | 305a51ded827 |  |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/rust/Cargo.lock | lock | 3890 | 67e559e82818 |  |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/rust/Cargo.toml | toml | 1226 | 65c720755cce |  |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/rust/src/exact_linear_algebra/gaussian_rational.rs | rs | 4566 | 120ed827847b |  |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/rust/src/exact_linear_algebra/mod.rs | rs | 922 | eb8b5b0dc9de |  |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/rust/src/exact_linear_algebra/quadratic_extension.rs | rs | 4460 | 9f48b00f3e64 |  |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/rust/src/exact_linear_algebra/regge_exact/bivector.rs | rs | 1862 | a90c55e8ce6b |  |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/rust/src/exact_linear_algebra/regge_exact/cayley_menger.rs | rs | 3655 | e4c2e6448def |  |  | One | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/rust/src/exact_linear_algebra/regge_exact/gaussian.rs | rs | 3386 | ef75d48ddbe0 |  |  | One | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/rust/src/exact_linear_algebra/regge_exact/mod.rs | rs | 2031 | f56d5fdd3bec |  |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/rust/src/exact_linear_algebra/regge_exact/so4.rs | rs | 4331 | 5dfba915c9f8 |  |  | One | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/rust/src/exact_linear_algebra/scalars.rs | rs | 3698 | 4cfdf9ac9c3f |  |  | One | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/rust/src/finite_algebra.rs | rs | 10596 | 5bdca95c19ef |  |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/rust/src/lib.rs | rs | 17459 | 08704314ed0d |  |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/rust/src/main.rs | rs | 2062 | 58488471ee52 |  |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/rust/src/obstruction_detector.rs | rs | 9116 | 439bafc4a902 |  |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/rust/src/quantum_state_transfer.rs | rs | 21311 | 51b8b78844e4 |  |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/rust/src/simplicial_gauge_gravity.rs | rs | 11605 | f52dc1227c75 |  |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/rust/src/smith_normal_form.rs | rs | 7398 | 78cf459f4d86 |  |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/sn_single.py | python | 70305 | 196020fb1c28 | __future__,argparse,check_grammars,collections,dataclasses,fractions,hashlib,itertools |  | WIR | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/tests/finite_models/test_aleph_finite_models.py | python | 4165 | dc697f843cda | aleph_finite_models,pytest |  |  | CANONICAL_OWNER | executable Python control/model |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/tests/rust/test_4simplex_gauge_gravity.rs | rs | 5949 | dd3b2f22cc5e |  |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/tests/rust/test_exact_linear_algebra.rs | rs | 4763 | cbd16c5f774c |  |  | One | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/tests/rust/test_finite_algebra.rs | rs | 9781 | e1eda87f6fa3 |  |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/tests/rust/test_obstruction_detector.rs | rs | 7516 | a8f81ccbe0fe |  |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/tests/rust/test_quantum_state_transfer.rs | rs | 8049 | 344bfacadd95 |  |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/tests/rust/test_signed_pairing_regressions.rs | rs | 1213 | 0dbae1820442 |  |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/tests/rust/test_smith_normal_form.rs | rs | 3455 | fad998f0fa58 |  |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/tests/rust/test_stage_024.rs | rs | 4056 | 6acf4b517957 |  |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/tests/test_atlas_bindings.py | python | 3847 | 86154ea34d2b | __future__,importlib.util,pathlib,sys,unittest |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/tests/test_chunk1_rungs01.py | python | 7983 | ca24dec3a8d8 | __future__,dataclasses,importlib.util,json,pathlib,sys,tempfile,unittest |  |  | CANONICAL_OWNER | executable Python control/model |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/tests/test_chunk2_sn_endogenous.py | python | 3197 | 0f72ef48289f | __future__,importlib.util,pathlib,sys,unittest |  |  | CANONICAL_OWNER | executable Python control/model |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/tests/test_chunk3_foc_bell.py | python | 2640 | 0e0bfd6d6dbb | __future__,fractions,importlib.util,pathlib,sys,unittest |  |  | CANONICAL_OWNER | executable Python control/model |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/tests/test_chunk4_auth_wdp.py | python | 2685 | 849240cb5ddf | __future__,importlib.util,pathlib,sys,unittest |  | WDP | CANONICAL_OWNER | executable Python control/model |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/tests/test_mssn_codec.py | python | 9670 | 7ff5a057fa3c | __future__,check_mssn,json,mssn_codec,pathlib,pytest,sys |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/tests/test_observation_construction.py | python | 3879 | b246386fb230 | observation_construction |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/tests/test_physics_claim_regressions.py | python | 3502 | ccfb7242e533 | cdt_matter_coupling,cdt_overlap_evaluator,cdt_spectral_dimension,nonabelian_anyon_evaluator,numpy,pathlib,pytest,regge_wdw_evaluator |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/tests/test_pre_genesis_grammar.py | python | 3947 | 02485575b060 | __future__,check_pre_genesis,json,pathlib,pytest,sys |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/tests/test_regression_controls.py | python | 8128 | 8bfecc3a649a | fractions,itertools |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/tests/test_retraction_codec.py | python | 5105 | 7c19a52befce | __future__,mssn_extended_codec,pathlib,pytest,sys |  |  | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/tests/test_sn_single.py | python | 29549 | 7965177e4cc4 | __future__,json,math,pathlib,pytest,random,sn_single,string |  | WIR | SUPPORTING_ASSET | code/fixture/config asset |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/verify_atlas_bindings.py | python | 9340 | 4200dbe03010 | __future__,pathlib,re,sys |  | WDP | CANONICAL_OWNER | executable Python control/model |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/verify_chunk0_custody.py | python | 12741 | 74beb63edfca | __future__,argparse,hashlib,pathlib,re,subprocess,sys |  | GenOngoing,Terms | CANONICAL_OWNER | executable Python control/model |
| atlas/ANA-000-ALEPH/code | atlas/ANA-000-ALEPH/code/verify_lean4_atlas.py | python | 4902 | f5e38a3d80a8 | __future__,argparse,collections,os,pathlib,subprocess,sys,tempfile |  |  | CANONICAL_OWNER | executable Python control/model |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/additive_tensor_completion_derivation.md | markdown | 16471 | 4446c2e12f03 |  |  | WDP | SUPPORTING_ASSET | H1=Additive alternatives, signed completion, and universal tensor composition; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/admission_execution_refinement.md | markdown | 10443 | 282dcb5b2711 |  |  |  | SUPPORTING_ASSET | H1=Source-specific admission execution and the COUNT minimum; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/antibody_transfer_and_amortization.md | markdown | 13845 | a430e6dc92bf |  |  |  | SUPPORTING_ASSET | H1=Antibody transfer and amortization: checked finite scope; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/certified_preserver_derivation.md | markdown | 34137 | 02377b8574e4 |  |  | WDP | SUPPORTING_ASSET | H1=From certified separation to reversible transformations; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/certified_progress_proof_and_evidence.md | markdown | 7730 | 4fdc1d0f257f |  |  |  | SUPPORTING_ASSET | H1=Certified progress: proof and evidence supplement; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/ch18_o01_q2_reconstruction_package.md | markdown | 8626 | 783616e82669 |  |  | One,WDP,PrimDiff | SUPPORTING_ASSET | H1=Selected package Q2: a finite bipartite representation; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/ch19_o01_sensor_repair.md | markdown | 9804 | 8de8a1a4f37f |  |  | One,WDP | SUPPORTING_ASSET | H1=Selected sensor pair: trial premises and the repair; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/ch19_o02_composition_admission.md | markdown | 7102 | 36db4353b5d1 |  |  | WDP | SUPPORTING_ASSET | H1=Admitted composition package behind the CHSH bound; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/ch19_o03_phase_readout.md | markdown | 5878 | c7cc58b5c49c |  |  | WDP | SUPPORTING_ASSET | H1=Scalar, phase, and readout choices; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/coda_component_source_index.md | markdown | 4760 | 74a584fd9866 |  |  | WDP | SUPPORTING_ASSET | H1=Retained CODA and Prime publication sources; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/coda_mathematical_decomposition.md | markdown | 15651 | 773f03ef2a23 |  |  | One,WDP | SUPPORTING_ASSET | H1=CODA mathematics inside the Witnessed Difference Programme; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/coda_prime_integration.md | markdown | 4818 | d3bce4b4979a |  |  | WDP | SUPPORTING_ASSET | H1=CODA, Prime, and WDP: one maintained mathematical account; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/complex_tensor_balancing.md | markdown | 9242 | 9a158b9d0ff6 |  |  | WDP | SUPPORTING_ASSET | H1=Local composition in the declared quantum realification; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/consolidation_validation.md | markdown | 4449 | 10eeab3d382a |  |  | One,WDP | SUPPORTING_ASSET | H1=Consolidation candidate: validation and remaining work; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/cs_q_presentation_completion.md | markdown | 23783 | 02d49686e301 |  |  | WDP | SUPPORTING_ASSET | H1=Presentation closure from CODA-CS to CODA-Q and the circle dual; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/current_claim_evidence.md | markdown | 15332 | 9c4d7c062f91 |  |  | One,WDP | SUPPORTING_ASSET | H1=Current statement and execution evidence; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/dagger_observer_pairing_derivation.md | markdown | 12104 | 244b6daf10c2 |  |  | WDP | SUPPORTING_ASSET | H1=Dagger extension, positive observer pairings, and the radical of knowing; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/ddc_integration.md | markdown | 2622 | f2953216488d |  |  | WDP | SUPPORTING_ASSET | H1=Discrete Deformation Calculus: retained source package; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/derivation_evidence.md | markdown | 26932 | 019d94454b49 |  |  | WDP | SUPPORTING_ASSET | H1=Three derivations: proof and evidence map; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/derivation_review.md | markdown | 12654 | 74df63031697 |  |  | WDP,GenOngoing | SUPPORTING_ASSET | H1=WDP derivations and production Rust integration; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/derivations readme.md | markdown | 2838 | 071d3f4d4ba2 |  |  | WDP | SUPPORTING_ASSET | H1=Active derivation supplements; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/dyadic_refinement_and_duality.md | markdown | 10202 | ca55edc3099d |  |  | One,WDP | SUPPORTING_ASSET | H1=Dyadic refinement, character duals and the declared circle completion; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/executable_reasoning_execution.md | markdown | 5834 | d610ecb50154 |  |  | WDP | SUPPORTING_ASSET | H1=WDP executable refinement: execution and remaining obligations; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/executable_reasoning_refinement.md | markdown | 11096 | 2d4e1dd398a9 |  |  | WDP | SUPPORTING_ASSET | H1=Executable certificate refinement into witnessed reasoning; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/faithful_representation_and_relative_completeness.md | markdown | 20132 | 43ca63ace41c |  |  | One,WDP | SUPPORTING_ASSET | H1=Faithful representation and relative completeness; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/finite_hermitianization_derivation.md | markdown | 13058 | 3355bf619c90 |  |  | WDP | SUPPORTING_ASSET | H1=Finite Hermitianization of witnessed-difference carriers; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/finite_process_composition_derivation.md | markdown | 10143 | 80b1dae78241 |  |  | WDP | SUPPORTING_ASSET | H1=Certified finite process composition and the exact gate boundary; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/finite_state_effect_readout_derivation.md | markdown | 11052 | 817dd4af90e9 |  |  | WDP | SUPPORTING_ASSET | H1=Certified finite states, effects and readout; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/four_source_inventory.md | markdown | 23224 | adb54b4a14f8 |  |  | One,WDP | SUPPORTING_ASSET | H1=Four-source inventory before the distinct-image closure; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/gauge_result_refinement.md | markdown | 8497 | 3bea42ab4f35 |  |  | WDP | SUPPORTING_ASSET | H1=Actual raising results, complete keys and obstruction certificates; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/gen_wdp_o01_admission_floor.md | markdown | 4024 | d95bc9d4b1d1 |  |  | WDP | SUPPORTING_ASSET | H1=Admitted primitive-to-witness floor; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/generative_histories_contextual_compression_derivation.md | markdown | 13543 | 0d63c7751c0a |  |  | WDP | SUPPORTING_ASSET | H1=Generative histories, contextual compression, and the derived cochain law; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/genesis_construction.md | markdown | 8847 | 3e8636fbccc2 |  |  | WDP | SUPPORTING_ASSET | H1=From literal `<>` to an executable chain complex; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/guarded_chain_transport_lean_build.txt | txt | 13966 | 1a71d76c3610 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/guarded_schedule_topology.md | markdown | 29115 | 9351fd997373 |  |  | WDP | SUPPORTING_ASSET | H1=The topology of guarded remove/add schedules; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/guarded_schedule_topology_lean_build.txt | txt | 9564 | ab1a1c6949ff |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/guarded_schedule_topology_verification.md | markdown | 7264 | 20bc505b4694 |  |  | WDP | SUPPORTING_ASSET | H1=Guarded schedule classification: proof and verification; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/lane_e_character_duality_completion.md | markdown | 30313 | 418070cfb902 |  |  |  | SUPPORTING_ASSET | H1=Lane E: characters, presentation stability and completion duality; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/legacy_observer_inventory.json | json | 1332158 | 2ce07d45fdf4 |  |  | One,WDP,PrimDiff | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/marked_result_refinement.md | markdown | 9920 | 28f68b288432 |  |  | One,WDP | SUPPORTING_ASSET | H1=Complete marked results and their carrier boundary; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/minimum_cost_sufficient_observation.md | markdown | 11357 | 48d49793c5c8 |  |  |  | SUPPORTING_ASSET | H1=Minimum cost of sufficient finite observation; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/native_future_retention.md | markdown | 17176 | 311ee73743ef |  |  | WDP | SUPPORTING_ASSET | H1=Minimum retained information for two native edits; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/native_owner_decomposition.md | markdown | 10794 | ce85a4cd77f2 |  |  | WDP | SUPPORTING_ASSET | H1=Native owner decomposition and the Genesis contract boundary; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/observer_adapter_completion.md | markdown | 9039 | bbceff125846 |  |  |  | SUPPORTING_ASSET | H1=Completion of the remaining observer-adapter derivation; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/paper_contract.md | markdown | 9239 | e41326887106 |  |  | WDP | SUPPORTING_ASSET | H1=Literal research-paper contract; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/plan_odm_toric_boundary.md | markdown | 2678 | 59c58d4479ea |  |  |  | SUPPORTING_ASSET | H1=Toric model boundary; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/primitive_admission_and_transport.md | markdown | 6776 | b131483c5a2f |  |  | WDP | SUPPORTING_ASSET | H1=Admission floors and lawful cochain transport; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/primitive_execution_refinement.md | markdown | 10821 | e11e1cd7d3ab |  |  | WDP | SUPPORTING_ASSET | H1=Actual primitive admission and persistent challenge floor; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/programme_completion_audit.md | markdown | 30219 | ed7c1f4f485a |  |  | WDP | SUPPORTING_ASSET | H1=Full programme completion audit; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/protected_subgroup_character_quotients.md | markdown | 17557 | ea4a6a8ed89a |  |  | One | SUPPORTING_ASSET | H1=Protected subgroup quotients and compact-open character separation; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/protected_subgroup_verification.md | markdown | 9347 | 2ee7b6c772dd |  |  | WDP | SUPPORTING_ASSET | H1=Protected subgroup increment: local verification; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/question_preserving_encoding.md | markdown | 8990 | 52c413799e77 |  |  | WDP | SUPPORTING_ASSET | H1=Question-preserving encoding and a checked finite experiment; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/README.md | markdown | 4135 | 7c57cd238436 |  |  | WDP,PrimDiff | SUPPORTING_ASSET | H1=Quadrant 1: Substantiated Core Assets & Verified Derivations; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/realizable_observation.md | markdown | 16528 | 4dcddd8483bd |  |  | WDP | SUPPORTING_ASSET | H1=Minimum-cost observation that preserves future operations; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/references.md | markdown | 63496 | ead412249e77 |  |  | WDP,PrimDiff,Terms | SUPPORTING_ASSET | H1=Primary-source registry for *Witnessed Difference*; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/rejection_rule_reuse.md | markdown | 16039 | f0f973bbbea5 |  |  | One | SUPPORTING_ASSET | H1=Reusing a rejection rule across finite representations; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/sharp_certified_progress_theorem.md | markdown | 17778 | 82f9795e9146 |  |  | WDP | SUPPORTING_ASSET | H1=Sharp certified progress for a finite PFP/Woland execution model; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/source_execution_refinement.md | markdown | 9926 | ab3a67d87728 |  |  | GenOngoing | SUPPORTING_ASSET | H1=Raw source execution, pair transport and paid histories; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/source_observer_world_adapter.md | markdown | 3701 | bc618ffd49b4 |  |  | WDP,PrimDiff | SUPPORTING_ASSET | H1=The five components of the source observer-relative world; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/source_operator_observer_adapters.md | markdown | 18213 | 673ec45734a0 |  |  | U0,U1,One,WDP | SUPPORTING_ASSET | H1=Original operator and observer-object semantic adapters; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/source_recovery_report.md | markdown | 9830 | 167015e353e1 |  |  | WDP,PrimDiff | SUPPORTING_ASSET | H1=Exact original source recovery for CH10; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/sparse_chain_transport_lean_build.txt | txt | 11981 | e191041c8710 |  |  |  | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/sparse_chain_transport_verification.md | markdown | 7735 | e0741b54714e |  |  |  | SUPPORTING_ASSET | H1=Sparse chain transport: verification record; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/sparse_guarded_chain_transport.md | markdown | 21703 | c983d54f824d |  |  |  | SUPPORTING_ASSET | H1=Sparse integral transport for guarded schedules; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/sql_normal_form_presentation.md | markdown | 8905 | 809a4a2bc1ad |  |  | U1,WDP | SUPPORTING_ASSET | H1=An executable finite normal-form presentation; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/universal_epistemic_no_go_theorem.md | markdown | 30997 | 9c27ff3436b8 |  |  | WDP | SUPPORTING_ASSET | H1=The epistemic no-go theorem: corrected statement, proof status and code; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/wd2_descriptions.md | markdown | 1354 | 1f1a9fd5679a |  |  |  | SUPPORTING_ASSET | H1=Finite Distinction Carriers and History Escape; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/wd2_finite_distinction_carriers.tex | tex | 23269 | 7c6ba8acd453 |  |  | One | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/wd2_keywords.md | markdown | 167 | a9f0442eafa9 |  |  |  | SUPPORTING_ASSET | H1=Keywords; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/wd2_quick_start.md | markdown | 2838 | 77ce18caa839 |  |  |  | SUPPORTING_ASSET | H1=Reading and rebuilding; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/01_substantiated/wd2_references.md | markdown | 684 | d029316aa00d |  |  |  | SUPPORTING_ASSET | H1=References; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/02_requiring_derivation/affine_thickening_conjecture.md | markdown | 2898 | adc0b85a9c5b |  |  | WDP | SUPPORTING_ASSET | H1=Active Derivation Target: Affine Support Noise Thickening; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/02_requiring_derivation/five_outstanding_derivations.md | markdown | 12488 | 5159b5a0f8cc |  |  | WDP | SUPPORTING_ASSET | H1=Five outstanding derivations after certified progress; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/02_requiring_derivation/README.md | markdown | 4883 | 1695ea5e2648 |  |  |  | SUPPORTING_ASSET | H1=Quadrant 2: Open Derivations, Conjectures & Research Targets; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/02_requiring_derivation/wd2_open_targets.md | markdown | 4124 | d6cbcb411503 |  |  |  | SUPPORTING_ASSET | H1=WD2 Finite Distinction Carriers — General Lean 4 Formalization Targets (Discharged); prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/04_roadmap_and_gaps/genesis_bridge_register.md | markdown | 58711 | e411f9eace9d |  |  | One,WDP,GenOngoing | SUPPORTING_ASSET | H1=Genesis-to-WDP bridge claims and outstanding obligations; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/contents.md | markdown | 13925 | 4cd868223591 |  |  | WDP,Terms | SUPPORTING_ASSET | H1=Witnessed Difference Programme contents; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/genesis_ongoing_fixed_carrier_bridge.md | markdown | 9258 | 491de41d4978 |  |  | WDP,GenOngoing | SUPPORTING_ASSET | H1=Fixed-carrier Genesis Ongoing bridge; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/genesis_qm_realification_bridge.md | markdown | 11466 | 70fa234b9178 |  |  | WDP | SUPPORTING_ASSET | H1=Genesis and the declared quantum realification bridge; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/genesis_to_wdp_derivation_programme.md | markdown | 14702 | 616280b727ab |  |  | One,WDP,GenOngoing | SUPPORTING_ASSET | H1=Genesis, Genesis Ongoing and the Witnessed Difference Programme; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/observation_scope_and_literature.md | markdown | 9307 | 1d4bcac48a60 |  |  | WDP | SUPPORTING_ASSET | H1=Observation scope, finite encodings, and comparison boundaries; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/quadrant_index.md | markdown | 17816 | 7b8fb3f778f4 |  |  | WDP | SUPPORTING_ASSET | H1=QUADRANT INDEX: Epistemic Map of the Witnessed Difference Programme; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/README.md | markdown | 3488 | ce32b44c4f3c |  |  | WDP | SUPPORTING_ASSET | H1=Documentation Navigation Matrix: The Four-Quadrant Architecture; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/source_replay_and_remaining_derivations.md | markdown | 11182 | cea664e71d60 |  |  | One,GenOngoing | SUPPORTING_ASSET | H1=Source replay, context transport and the remaining derivations; prose/spec/evidence doc |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/WDP_DERIVATION_DAG.md | markdown | 43051 | 22eafa96569a |  |  | WDP,PrimDiff | CANONICAL_OWNER | H1=Witnessed Difference Programme (WDP & WD2) Derivation DAG & `omega_codex` Pre-Merge Ledger; spine DAG document |
| atlas/ANA-004-WDP/docs | atlas/ANA-004-WDP/docs/wdp_historical_source_provenance.json | json | 120593 | 448978dddea2 |  |  | PrimDiff | SUPPORTING_ASSET | prose/spec/evidence doc |
| atlas/ANA-004-WDP/lean4/WitnessedDifference | atlas/ANA-004-WDP/lean4/WitnessedDifference/AmplitudeBridge.lean | lean | 16874 | d0090a957196 | Mathlib,WitnessedDifference.ClassicalCorner | Mathlib | WDP | MATHLIB_FENCED | imports Mathlib; keep fenced outside zero-Mathlib fm/lean/Aleph core; stem also present in fm/lean |
| atlas/ANA-004-WDP/lean4/WitnessedDifference | atlas/ANA-004-WDP/lean4/WitnessedDifference/ClassicalCorner.lean | lean | 24195 | 39bd73043983 | Mathlib | Mathlib,axiom_decl | WDP | MATHLIB_FENCED | imports Mathlib; keep fenced outside zero-Mathlib fm/lean/Aleph core; stem also present in fm/lean |
| atlas/ANA-004-WDP/lean4/WitnessedDifference | atlas/ANA-004-WDP/lean4/WitnessedDifference/ClassicalPackage.lean | lean | 13713 | 7c6ea4257290 | Mathlib,WitnessedDifference.ClassicalCorner,WitnessedDifference.EmpiricalModel | Mathlib | WDP | MATHLIB_FENCED | imports Mathlib; keep fenced outside zero-Mathlib fm/lean/Aleph core; stem also present in fm/lean |
| atlas/ANA-004-WDP/lean4/WitnessedDifference | atlas/ANA-004-WDP/lean4/WitnessedDifference/Composition.lean | lean | 11653 | 1c86be3a7d18 | Mathlib,WitnessedDifference.ClassicalPackage,WitnessedDifference.EmpiricalModel | Mathlib | WDP,PrimDiff | MATHLIB_FENCED | imports Mathlib; keep fenced outside zero-Mathlib fm/lean/Aleph core; stem also present in fm/lean |
| atlas/ANA-004-WDP/lean4/WitnessedDifference | atlas/ANA-004-WDP/lean4/WitnessedDifference/DyadicCompactOpen.lean | lean | 5869 | 787e5309ad83 | Mathlib.Analysis.Normed.Group.AddCircle,Mathlib.Analysis.SpecificLimits.Basic,Mathlib.Data.Nat.Factorization.Basic,Mathlib.Topology.Algebra.Group.CompactOpen | Mathlib |  | MATHLIB_FENCED | imports Mathlib; keep fenced outside zero-Mathlib fm/lean/Aleph core; stem also present in fm/lean |
| atlas/ANA-004-WDP/lean4/WitnessedDifference | atlas/ANA-004-WDP/lean4/WitnessedDifference/EmpiricalModel.lean | lean | 38618 | e922d789bf8b | Mathlib.Algebra.BigOperators.Field,Mathlib.Algebra.BigOperators.Ring.Finset,Mathlib.Algebra.Order.BigOperators.Group.Finset,Mathlib.Algebra.Order.BigOperators.Ring.Finset,Mathlib.Data.Fintype.BigOperators,Mathlib.Data.Fintype.Pi,Mathlib.Data.Fintype.Prod,Mathlib.Algebra.Ring.Rat | Mathlib,Classical.choice | One,WDP | MATHLIB_FENCED | imports Mathlib; keep fenced outside zero-Mathlib fm/lean/Aleph core; stem also present in fm/lean |
| atlas/ANA-004-WDP/lean4/WitnessedDifference | atlas/ANA-004-WDP/lean4/WitnessedDifference/InstrumentAdapter.lean | lean | 11511 | fc1b028532ab | Mathlib,WitnessedDifference.AmplitudeBridge,WitnessedDifference.EmpiricalModel | Mathlib | One,WDP | MATHLIB_FENCED | imports Mathlib; keep fenced outside zero-Mathlib fm/lean/Aleph core; stem also present in fm/lean |
| atlas/ANA-004-WDP/lean4/WitnessedDifference | atlas/ANA-004-WDP/lean4/WitnessedDifference/PacketAdapter.lean | lean | 15622 | 741edb9da023 | WitnessedDifference.EmpiricalModel,Aleph.«1.1.0.0.117.Measurement» |  | One,WDP | DUPLICATE_CANDIDATE | zero-Mathlib stem overlap with fm/lean |
| atlas/ANA-004-WDP/lean4/WitnessedDifference | atlas/ANA-004-WDP/lean4/WitnessedDifference/PresentationCompletion.lean | lean | 7568 | cd25f60a533d | Mathlib.Topology.MetricSpace.Completion | Mathlib |  | MATHLIB_FENCED | imports Mathlib; keep fenced outside zero-Mathlib fm/lean/Aleph core; stem also present in fm/lean |
| atlas/ANA-004-WDP/lean4/WitnessedDifference | atlas/ANA-004-WDP/lean4/WitnessedDifference/PresentationDuality.lean | lean | 5015 | b4b98639fc31 | WitnessedDifference.PresentationCompletion,Mathlib.Analysis.Complex.Circle,Mathlib.Analysis.SpecificLimits.Basic,Mathlib.NumberTheory.Real.Irrational,Mathlib.Topology.Algebra.GroupCompletion | Mathlib |  | MATHLIB_FENCED | imports Mathlib; keep fenced outside zero-Mathlib fm/lean/Aleph core; stem also present in fm/lean |
| atlas/ANA-004-WDP/lean4/WitnessedDifference | atlas/ANA-004-WDP/lean4/WitnessedDifference/ProtectedCharacterQuotient.lean | lean | 8089 | 328b2211531a | WitnessedDifference.PresentationDuality,Mathlib.Topology.Algebra.Group.Quotient,Mathlib.Topology.Algebra.ContinuousMonoidHom | Mathlib |  | MATHLIB_FENCED | imports Mathlib; keep fenced outside zero-Mathlib fm/lean/Aleph core; stem also present in fm/lean |
| atlas/ANA-004-WDP/lean4/WitnessedDifference | atlas/ANA-004-WDP/lean4/WitnessedDifference/ToleranceAdapter.lean | lean | 24138 | abe26a047695 | Mathlib,WitnessedDifference.EmpiricalModel | Mathlib,Classical.choice | WDP | MATHLIB_FENCED | imports Mathlib; keep fenced outside zero-Mathlib fm/lean/Aleph core; stem also present in fm/lean |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/0.1.PreGenesisBridge.lean | lean | 28092 | 9ad534a02541 | Init | Classical.choice,axiom_decl | Terms | CANONICAL_OWNER | mentions/uses Classical.choice |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/000_FoundationalEquivalences.lean | lean | 10571 | eb1ba417c9e8 | AlephCore.«1.0.Core»,AlephCore.«1.1.Aleph»,Aleph.«0.0.0.0.3.Obstruction»,Aleph.«0.0.0.0.4.Refinement»,Aleph.«0.0.0.0.5.AuthIncompleteness»,Aleph.«0.0.2.1.1.ZeroEquivalence»,AlephIR.KernelCongruence | sorry | One,AlephIR,Terms | CANONICAL_OWNER | contains sorry/admit token (verify comment vs proof) |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/010_TwoRulesObstructionAlgebra.lean | lean | 14870 | 216b7e7c167f | Init | sorry | Terms | CANONICAL_OWNER | contains sorry/admit token (verify comment vs proof) |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/020_LiftForgetAndOperadBoundaries.lean | lean | 18149 | a95202cbb208 | Init | sorry | Terms | CANONICAL_OWNER | contains sorry/admit token (verify comment vs proof) |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/030_HostCommitmentsAndBoundary.lean | lean | 29467 | 82192d427548 | AlephCore.«1.0.Core»,AlephCore.«1.1.Aleph» | Classical.choice,sorry,axiom_decl | One,Terms | GAP_TO_CLOSE | contains sorry/admit token (verify comment vs proof); pre-existing Fin.val type mismatch line 495 (repair in Phase 3) |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/1.0.Core.lean | lean | 32984 | 587ec6278099 | Init,Std.Data.HashMap | Classical.choice,axiom_decl | One,Terms | DUPLICATE_CANDIDATE | mentions/uses Classical.choice; stem overlap with fm/lean/Aleph (verify parity) |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/1.1.Aleph.lean | lean | 77066 | a9b3c8a3ece3 | Init,Std.Data.HashMap,AlephCore.«1.0.Core» | Classical.choice | Terms | CANONICAL_OWNER | mentions/uses Classical.choice |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/1.2.AlephIR.lean | lean | 10647 | 79f724887b53 | Init,AlephCore.«1.0.Core»,AlephCore.«1.1.Aleph» |  | One,AlephIR,Terms | CANONICAL_OWNER | AlephCore consolidation module |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/1.3.ComponentBoundary.lean | lean | 2088 | 14568c706400 | Init |  | AlephIR | CANONICAL_OWNER | AlephCore consolidation module |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/1.4.Consolidation.lean | lean | 16032 | 9776e7b8a048 | AlephCore.«1.1.Aleph»,AlephCore.«1.3.ComponentBoundary» |  | AlephIR | CANONICAL_OWNER | AlephCore consolidation module |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/1.5.FaithfulNormalization.lean | lean | 117799 | 030e9dba84f6 | AlephCore.«1.0.Core»,AlephCore.«1.2.AlephIR»,AlephCore.«2.0.LocalCuts» | Classical.choice | One,AlephIR | CANONICAL_OWNER | mentions/uses Classical.choice |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/1.6.DemandRelativeElimination.lean | lean | 79569 | 0ea6a075d76c | Init | axiom_decl | Terms | CANONICAL_OWNER | AlephCore consolidation module |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/1.7.ListedRecon.lean | lean | 14331 | 8793f8fdc0e9 | Init,AlephCore.«1.0.Core» |  |  | CANONICAL_OWNER | AlephCore consolidation module |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/1.8.CapacityGenerator.lean | lean | 51134 | c1be7011b0f6 | Init,AlephCore.«1.0.Core»,AlephCore.«1.1.Aleph» |  | One,Terms | CANONICAL_OWNER | AlephCore consolidation module |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/1.9.ErasureLedger.lean | lean | 24245 | 3681cea395fb | Init,AlephCore.«1.8.CapacityGenerator» | sorry |  | CANONICAL_OWNER | contains sorry/admit token (verify comment vs proof) |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/2.0.LocalCuts.lean | lean | 5205 | 98be12b1b6b9 | AlephCore.«1.2.AlephIR» |  | AlephIR | CANONICAL_OWNER | AlephCore consolidation module |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/2.1.ContextualBounds.lean | lean | 9336 | 14d9dbf556e9 | AlephCore.«1.0.Core» |  |  | CANONICAL_OWNER | AlephCore consolidation module |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/2.2.Transport.lean | lean | 4531 | 273cd1e891d3 | AlephCore.«1.1.Aleph» |  |  | DUPLICATE_CANDIDATE | stem overlap with fm/lean/Aleph (verify parity) |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/2.3.DefectCoupling.lean | lean | 4570 | cd6d9fb6fc1a | AlephCore.«2.0.LocalCuts»,AlephCore.«2.1.ContextualBounds»,AlephCore.«2.2.Transport» |  |  | CANONICAL_OWNER | AlephCore consolidation module |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/3.0.RepairBoundaries.lean | lean | 86740 | 383649028cc8 | AlephCore.«1.0.Core»,AlephCore.«1.1.Aleph» |  | One | CANONICAL_OWNER | AlephCore consolidation module |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/3.1.NormalFormCountermodels.lean | lean | 71003 | 3dd96a141345 | AlephCore.«1.0.Core»,AlephCore.«1.1.Aleph»,AlephCore.«3.0.RepairBoundaries» | Classical.choice,axiom_decl | One,Terms | CANONICAL_OWNER | mentions/uses Classical.choice |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/3.2.RegressionControls.lean | lean | 15102 | 8bcc934f96d5 | AlephCore.«1.5.FaithfulNormalization»,AlephCore.«3.0.RepairBoundaries»,AlephCore.«3.1.NormalFormCountermodels» | Classical.choice,sorry | One | CANONICAL_OWNER | contains sorry/admit token (verify comment vs proof); mentions/uses Classical.choice |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/3.3.IrLedgerCore.lean | lean | 26 | b4eb0c9be83e | Aleph.IrLedgerCore |  |  | DUPLICATE_CANDIDATE | stem overlap with fm/lean/Aleph (verify parity) |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/3.4.IrLedgerCounterexamples.lean | lean | 37 | 2bbc50776e9d | Aleph.IrLedgerCounterexamples |  |  | DUPLICATE_CANDIDATE | stem overlap with fm/lean/Aleph (verify parity) |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/4.0.ConstructiveSynthesis.lean | lean | 112063 | 20a3f6bd1f09 | Init | axiom_decl | One | GAP_TO_CLOSE | pre-existing Unknown identifier Idx3 line 1952 (repair/fence in Phase 3) |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/5.4.SnSyntaxDescent.lean | lean | 20514 | 1f4b5172c6e6 | Init,AlephCore.«1.0.Core» | Classical.choice |  | GAP_TO_CLOSE | conservatively retained AlephCore module (12 unmapped decls noted) |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/5.5.CarrierAndMirror.lean | lean | 9108 | 4d745315a7e2 | Init |  |  | CANONICAL_OWNER | AlephCore consolidation module |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/6.0.MssnAlgebraAndQuantum.lean | lean | 16247 | 63dc3f7d3bce | Init |  |  | CANONICAL_OWNER | AlephCore consolidation module |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/6.1.MssnTopologyAndSyntax.lean | lean | 16972 | e88552b061a3 | Init |  |  | CANONICAL_OWNER | AlephCore consolidation module |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/7.0.GenesisGroundAndFibers.lean | lean | 38324 | 6dc20fe916eb | Init | Classical.choice | U0,U1,PrimDiff | CANONICAL_OWNER | mentions/uses Classical.choice |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/7.1.GenesisCapacityAndHorizon.lean | lean | 37227 | 3e560ab08da5 | Init,AlephCore.«1.0.Core»,AlephCore.«1.1.Aleph»,Aleph.«0.1.5.5.0.LiftSchedules»,AlephCore.«7.0.GenesisGroundAndFibers» | Classical.choice | One,WDP | CANONICAL_OWNER | mentions/uses Classical.choice |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/7.2.GenesisGluingAndBell.lean | lean | 35852 | 02b191500f23 | Init,AlephCore.«7.0.GenesisGroundAndFibers» |  |  | CANONICAL_OWNER | AlephCore consolidation module |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/7.3.GenesisAuthAndWdp.lean | lean | 45286 | ce4173b57614 | Init,AlephCore.«7.1.GenesisCapacityAndHorizon»,AlephCore.«7.2.GenesisGluingAndBell» |  | WDP,Terms | CANONICAL_OWNER | AlephCore consolidation module |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/7.4.GenesisPrimitives.lean | lean | 32539 | 3cd9e7d2a47c | Init |  | One,PrimDiff | CANONICAL_OWNER | AlephCore consolidation module |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/8.1.CodaPrimitiveAxiomatics.lean | lean | 24448 | 3006a0a56dfc | Init,Init.Omega | Classical.choice |  | CANONICAL_OWNER | mentions/uses Classical.choice |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/9.0.PhysicsAscent.lean | lean | 27 | 66f99248bc46 | Aleph.PhysicsAscent |  |  | DUPLICATE_CANDIDATE | stem overlap with fm/lean/Aleph (verify parity) |
| atlas/ANA-000-ALEPH/lean4/AlephCore | atlas/ANA-000-ALEPH/lean4/AlephCore/AlephCheckMain.lean | lean | 18190 | dca806383c51 | Lean.Data.Json,AlephCore.«1.0.Core» | sorry |  | CANONICAL_OWNER | contains sorry/admit token (verify comment vs proof) |
| atlas/documentation | atlas/documentation/anomalon_cosmos/ana_education_classification.tsv | tsv | 92321 | 8f30773e2ae9 |  |  | PrimDiff,GenOngoing | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/anomalon_cosmos/canonical_aleph_alignment.md | markdown | 8721 | aef8bc63ce9b |  |  | One,WDP,AlephIR | CANONICAL_OWNER | H1=Canonical Aleph alignment for ANA-000 through ANA-003; consolidation/crosswalk record |
| atlas/documentation | atlas/documentation/anomalon_cosmos/canonical_aleph_claim_crosswalk.tsv | tsv | 52658 | 8e71888c5b93 |  |  | U0,U1,One,WDP | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/anomalon_cosmos/canonical_aleph_verification.md | markdown | 6666 | ec46e7d316a9 |  |  |  | SUPPORTING_ASSET | H1=Verification record for the ANA-000–003 Aleph reconciliation; documentation/crosswalk |
| atlas/documentation | atlas/documentation/anomalon_cosmos/check_canonical_aleph_alignment.py | python | 14286 | 3b658edadd98 | __future__,argparse,hashlib,pathlib,re,subprocess,sys |  |  | CANONICAL_OWNER | consolidation/crosswalk record |
| atlas/documentation | atlas/documentation/anomalon_cosmos/claim_ledger.md | markdown | 47341 | 4dfceaed69f0 |  |  | U0,U1,One,WDP,PrimDiff,Terms | SUPPORTING_ASSET | H1=Anomalon Cosmos Unified Spine Claim Ledger (`<>` → `ANA-004-WDP`); documentation/crosswalk |
| atlas/documentation | atlas/documentation/anomalon_cosmos/classify_ana_education.py | python | 2624 | 6ed0f50f4c73 | __future__,pathlib,sys |  |  | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/anomalon_cosmos/README.md | markdown | 30393 | e104ce1e6380 |  |  | U0,U1,One,WDP,AlephIR,Terms | SUPPORTING_ASSET | H1=Anomalon Cosmos (`atlas/papers/000_anomalon_cosmos/`); documentation/crosswalk |
| atlas/documentation | atlas/documentation/anomalon_cosmos/replay_report_need_obstruction.py | python | 2444 | a092ba0e5d95 | __future__,sys |  |  | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/claims_and_dag/atlas.md | markdown | 1922102 | 911d35e6380f |  |  | U0,U1,One,WDP,PrimDiff,GenOngoing,Terms | SUPPORTING_ASSET | H1=Omega Codex Atlas; documentation/crosswalk |
| atlas/documentation | atlas/documentation/claims_and_dag/atlas_change_log.md | markdown | 327579 | f07f17c25444 |  |  | U0,One,WDP,GenOngoing,Terms | SUPPORTING_ASSET | H1=Atlas change log; documentation/crosswalk |
| atlas/documentation | atlas/documentation/claims_and_dag/atlas_claim_ledger.md | markdown | 10496569 | 42c939d33e16 |  |  |  | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/claims_and_dag/atlas_claim_map.yaml | yaml | 9158480 | dc4c1fc8ab7a |  |  |  | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/claims_and_dag/derivation_files.html | html | 775373 | 6ce1b2f48539 |  |  |  | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/claims_and_dag/derivation_files.tsv | tsv | 3374899 | b45eaa908c6e |  |  |  | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/claims_and_dag/external_lean_sources.md | markdown | 30777 | 43df1718298a |  |  |  | SUPPORTING_ASSET | H1=External Lean 4 and Rust Sources for Omega Codex; documentation/crosswalk |
| atlas/documentation | atlas/documentation/claims_and_dag/PROVENANCE.json | json | 2279421 | 6f9e1e361365 |  |  | PrimDiff,GenOngoing | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/claims_and_dag/README.md | markdown | 16110 | 9cbf515bf6a5 |  |  | U0,GenOngoing | SUPPORTING_ASSET | H1=Omega Codex Atlas; documentation/crosswalk |
| atlas/documentation | atlas/documentation/claims_and_dag/reconstruction_distinction.tsv | tsv | 26317 | 857b6a7df638 |  |  | U0 | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/claims_and_dag/reconstruction_floor.tsv | tsv | 16939 | ab474d730446 |  |  | U0,One | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/claims_and_dag/reconstruction_information.tsv | tsv | 31042 | f621d5669e9f |  |  | One | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/claims_and_dag/reconstruction_information_wall.pdf | pdf | 40733 | 5f22e4ab56ad |  |  |  | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/claims_and_dag/reconstruction_information_wall.svg | svg | 12063 | d27a4c30ca10 |  |  | One | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/claims_and_dag/reconstruction_map.html | html | 6482717 | 391a7c8e3ac7 |  |  |  | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/claims_and_dag/reconstruction_map.svg | svg | 1182509 | ec75869b7061 |  |  | U0,One,WDP,PrimDiff,Terms | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/claims_and_dag/reconstruction_open.tsv | tsv | 1573980 | 6a1bb31dfeaf |  |  | U0,U1,One,WIR,WDP,PrimDiff,GenOngoing,Terms | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/claims_and_dag/reconstruction_steps.tsv | tsv | 2339340 | a6b66fe0f0e1 |  |  | U0,One,WDP,PrimDiff,Terms | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/claims_and_dag/reconstruction_succession.tsv | tsv | 25823 | afae1ed0360b |  |  | U0,One | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/claims_and_dag/reconstruction_succession_wall.pdf | pdf | 47515 | df7ec5853f33 |  |  |  | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/claims_and_dag/reconstruction_succession_wall.svg | svg | 15733 | 45188bad9b22 |  |  | U0 | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/claims_and_dag/reconstruction_tfqm.tsv | tsv | 5311828 | e58f2966084f |  |  |  | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/claims_and_dag/reconstruction_wall.pdf | pdf | 86118 | 2d4092a0dc9d |  |  |  | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/claims_and_dag/reconstruction_wall.svg | svg | 1733254 | f5dfd0c23286 |  |  | U0,U1,One,WDP,PrimDiff,GenOngoing,Terms | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/claims_and_dag/REFERENCE_REPAIR_AUDIT.md | markdown | 12897 | 90f36d6c5d84 |  |  |  | SUPPORTING_ASSET | H1=Reference repair audit — PR #1593 review repair, 2026-12-24; documentation/crosswalk |
| atlas/documentation | atlas/documentation/claims_and_dag/REFERENCE_UPDATE_RECEIPT.md | markdown | 9936 | 51b1dece7f10 |  |  | WDP | HISTORICAL_FROZEN | H1=Reference update receipt — 2026-12-24 (review repair same day); audit receipt/record |
| atlas/documentation | atlas/documentation/claims_and_dag/test_fixture.sh | sh | 3651 | c0db41f2f8d7 |  |  |  | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/claims_and_dag/tfqm_migration.md | markdown | 10429 | 4e5b476ae75a |  |  |  | SUPPORTING_ASSET | H1=TFQM migration; documentation/crosswalk |
| atlas/documentation | atlas/documentation/claims_and_dag/update_references.py | python | 19592 | dac1b1ff8dfb | argparse,collections |  |  | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/claims_pipeline/DAG_SQL_NAMESPACES.md | markdown | 25159 | d9a31cf0303b |  |  | WDP,Terms | SUPPORTING_ASSET | H1=DAG + SQL namespace audit — claims pipeline denominators; documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/claims_pipeline/DESIGN.md | markdown | 33850 | 33bdd7587692 |  |  | One,Terms | SUPPORTING_ASSET | H1=Canonical paper / claim-ledger / DAG mapping — design draft; documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/claims_pipeline/INVENTORY.md | markdown | 26793 | 06cfbd19a9e7 |  |  | One,WDP,PrimDiff,AlephIR,Terms | SUPPORTING_ASSET | H1=atlas/ANA-* inventory — dbccpage/omega_codex @ main; documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/claims_pipeline/README.md | markdown | 3835 | 1274afc11961 |  |  |  | SUPPORTING_ASSET | H1=Claims pipeline — bounded audit + design slice; documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/DECISION_MEMO.md | markdown | 1748 | 0eb43f7b16ac |  |  |  | SUPPORTING_ASSET | H1=Long-horizon v4 pilot — decision memo (M0→M1→M2a→M3); documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m0/anchors.tsv | tsv | 4875 | 3aa662863428 |  |  |  | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m0/broken_historical_refs_scoped.tsv | tsv | 36347 | e24af6227231 |  |  | AlephIR | HISTORICAL_FROZEN | audit receipt/record |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m0/db_catalog_counts.tsv | tsv | 15111 | b8169800968c |  |  |  | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m0/db_inspection_readonly.sql | sql | 3990 | 5143e947e1d7 |  |  |  | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m0/db_inventory.tsv | tsv | 1797 | bda2e8951eee |  |  |  | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m0/DB_LIVE_INSPECTION.md | markdown | 9348 | ebee3e418e3b |  |  | Terms | SUPPORTING_ASSET | H1=Live DB M0 inspection — PR #1590 supplement; documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m0/DB_ROLE_RECOMMENDATION.md | markdown | 11525 | 113c45dd311f |  |  |  | SUPPORTING_ASSET | H1=DB role recommendation — replace `BYPASSRLS` on `arlo_ro` with a narrow audit role; documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m0/db_staging_fixture.sql | sql | 2009 | f485236d66e6 |  |  |  | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m0/drift.tsv | tsv | 1281 | 570a475606a1 |  |  |  | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m0/relocation_relation.tsv | tsv | 32435 | 73ec7fb13c09 |  |  |  | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m0/REPORT_M0_M0R.md | markdown | 7825 | 83fb7cd2f270 |  |  |  | SUPPORTING_ASSET | H1=Long-horizon v4 — M0 + M0-R (scoped staging, no push); documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m0/source_manifest_scoped.tsv | tsv | 26853 | 278caf8ebe4c |  |  | WDP | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m0/tests/check_m0_static.py | python | 4423 | e6f6b09a9107 | csv |  |  | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m0/writers_matrix.tsv | tsv | 4372 | 054b6394fa0e |  |  |  | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m1/01_relational_contract.md | markdown | 12547 | 7a24f02a1f1a |  |  | U1 | SUPPORTING_ASSET | H1=M1 §3 — Relational contract: distinctions, collapsing states, wrong queries; documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m1/02_keys_dependencies_constraints.md | markdown | 12092 | 8c0cd085e08a |  |  | One | SUPPORTING_ASSET | H1=M1 §3 — Keys, dependencies, constraints, enforcement layers; documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m1/03_evidence_trust_compression.md | markdown | 9102 | 2a24e5fbd1af |  |  | AlephIR | SUPPORTING_ASSET | H1=M1 §4 — Evidence, trust, compression; documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m1/04_schema_crosswalk.md | markdown | 4461 | eb443411794c |  |  |  | SUPPORTING_ASSET | H1=M1 — Schema crosswalk (additive only; live state observed 2026-12-24, cells unreconciled); documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m1/05_acceptance_mapping.md | markdown | 5088 | fb2b2c0fb4cb |  |  |  | SUPPORTING_ASSET | H1=M1 §9 — Acceptance mapping Q01–Q16 (design level); documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m1/README.md | markdown | 2926 | 857f504df927 |  |  |  | SUPPORTING_ASSET | H1=Long-horizon v4 — M1 relational contract (staged, not pushed); documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m1/RECEIPT.md | markdown | 7524 | a7b1ff6fc835 |  |  |  | HISTORICAL_FROZEN | H1=M1 receipt — PR1590 SQL P0/P1 repair; audit receipt/record |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m1/sql/001_candidate_additive.sql | sql | 20097 | fe0dc5ebcaa7 |  |  | U1 | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m1/sql/002_queries.sql | sql | 10250 | 7d6f8f7f3728 |  |  |  | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m1/tests/check_m1_finite.py | python | 27507 | 8a587a7a1da0 | itertools,pathlib,re,sqlite3 |  |  | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m2a_m3/assertions.jsonl | jsonl | 352888 | 40fae38791a8 |  |  | One,AlephIR,Terms | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m2a_m3/canonical_hashes_out_a.json | json | 829 | 18017f906b4b |  |  |  | DUPLICATE_CANDIDATE | exact_sha_dup_with=atlas/documentation/long_horizon_v4_pilot/m2a_m3/canonical_hashes_out_b.json |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m2a_m3/canonical_hashes_out_b.json | json | 829 | 18017f906b4b |  |  |  | DUPLICATE_CANDIDATE | exact_sha_dup_with=atlas/documentation/long_horizon_v4_pilot/m2a_m3/canonical_hashes_out_a.json |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m2a_m3/demo.py | python | 43901 | 800a289c24e2 | argparse,collections,pathlib |  | One | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m2a_m3/fixture/manifest.json | json | 1745 | 7357b06d16f2 |  |  |  | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m2a_m3/fixture/raw/atlas/ANA-000-ONE-ALEPH/differential_audit.md | markdown | 240 | 85b025e53f55 |  |  |  | SUPPORTING_ASSET | H1=SYNTHETIC FIXTURE differential audit; documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m2a_m3/fixture/raw/atlas/ANA-000-ONE-ALEPH/paper.md | markdown | 1953 | 0730ce7e0caa |  |  |  | SUPPORTING_ASSET | H1=SYNTHETIC FIXTURE paper — not the real ANA-000 paper; documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m2a_m3/fixture/raw/atlas/ANA-000-ONE-ALEPH/paper_claim_ledger.md | markdown | 1614 | 84d7c05c6e09 |  |  |  | SUPPORTING_ASSET | H1=SYNTHETIC FIXTURE ledger — not the real claim ledger; documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m2a_m3/fixture/raw/atlas/ANA-300-TFQM/docs/ir/review.md | markdown | 360 | c5c3d88bd665 |  |  |  | SUPPORTING_ASSET | H1=SYNTHETIC FIXTURE review — not the real ANA-300 review; documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m2a_m3/fixture/raw/atlas/documentation/anomalon_cosmos/README.md | markdown | 233 | 057c39df716c |  |  |  | SUPPORTING_ASSET | H1=SYNTHETIC FIXTURE anomalon_cosmos README; documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m2a_m3/fixture/raw/atlas/documentation/claims_and_dag/README.md | markdown | 157 | 42389f5bd32d |  |  |  | SUPPORTING_ASSET | H1=SYNTHETIC FIXTURE claims_and_dag README; documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m2a_m3/fixture/raw/dag/README.md | markdown | 119 | 1a92c118bd9c |  |  |  | SUPPORTING_ASSET | H1=SYNTHETIC FIXTURE dag README; documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m2a_m3/fixture/raw/dag/v2/README.md | markdown | 60 | 72aad13fe99c |  |  |  | SUPPORTING_ASSET | H1=SYNTHETIC FIXTURE dag/v2 README; documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m2a_m3/fixture/raw/fm/lean/Aleph/0.2.3.1.9.IndependentComparison.lean | lean | 346 | 8e61133a0272 |  |  |  | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m2a_m3/fixture/README.md | markdown | 942 | bcd73003a5de |  |  |  | SUPPORTING_ASSET | H1=Synthetic fixture (bounded, committed); documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m2a_m3/gates.json | json | 7658 | 2c917944235a |  |  |  | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m2a_m3/M2A_M3_REPORT.md | markdown | 13181 | eee9923a9d55 |  |  | One | SUPPORTING_ASSET | H1=Long-horizon v4 — M2a + M3 bounded staging report; documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m2a_m3/spans.jsonl | jsonl | 143254 | 567e7dd3614c |  |  | One,AlephIR | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/m2a_m3/tests/test_demo.py | python | 11673 | 460512d256fb | hashlib,importlib.util,json,pathlib,shutil,subprocess,sys,tempfile |  |  | SUPPORTING_ASSET | documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/README.md | markdown | 516 | aef7e483845b |  |  |  | SUPPORTING_ASSET | H1=Long-horizon v4 pilot; documentation/crosswalk |
| atlas/documentation | atlas/documentation/long_horizon_v4_pilot/REPAIR_NOTES.md | markdown | 10968 | 533d44db2103 |  |  |  | SUPPORTING_ASSET | H1=Long-horizon v4 pilot — PR #1590 review repair notes; documentation/crosswalk |
| atlas/documentation | atlas/documentation/math_aleph_merge/CENSUS_AND_RECEIPT.md | markdown | 10616 | 2980b589e28c |  |  |  | CANONICAL_OWNER | H1=Math → Aleph consolidation — census and receipt (tranche 1 of N); consolidation/crosswalk record |
| atlas/documentation | atlas/documentation/math_aleph_merge/DELETION_LEDGER.md | markdown | 1818 | ec5cda64e394 |  |  |  | CANONICAL_OWNER | H1=Deletion ledger — tranche 1 (execute at landing, before merge); consolidation/crosswalk record |
| atlas/documentation | atlas/documentation/po_discovery_force/CENSUS_AND_RECEIPT.md | markdown | 4680 | ee5ef428cd84 |  |  |  | HISTORICAL_FROZEN | H1=Census and receipt — ProjectionObstruction force-move, tranche 1; audit receipt/record |
| atlas/documentation | atlas/documentation/po_discovery_force/DELETION_LEDGER.md | markdown | 10632 | a4e6ae4087fc |  |  |  | SUPPORTING_ASSET | H1=Deletion ledger — PO force-move tranche 1 (execute at landing, before merge); documentation/crosswalk |
| atlas/documentation | atlas/documentation/po_discovery_force/OPEN_FENCES.md | markdown | 4716 | 4ca69dba0a10 |  |  |  | SUPPORTING_ASSET | H1=OPEN fences — PO force-move tranche 1; documentation/crosswalk |
