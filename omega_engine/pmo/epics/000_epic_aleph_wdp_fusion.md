# Combine WDP into the Aleph and AlephIR Systems

**AuthorityEffect:** None  
**Status:** Fusion inventory, 9-directory review ledger, and `src/aleph` Lean↔Rust finite binary parity completed; Lean Tranche 1–3 deletions and Rust duplicate retirements staged (no tracked files deleted in this pass).  
**Companion 9-directory audit (772/772 files):** [aleph_wdp_fusion_review_ledger.md](aleph_wdp_fusion_review_ledger.md) · [aleph_wdp_fusion_review_ledger.tsv](aleph_wdp_fusion_review_ledger.tsv)  
**Executable finite core:** [src/aleph](../../../src/aleph) · [AlephCheckMain.lean](../../../atlas/ANA-000-ALEPH/lean4/AlephCore/AlephCheckMain.lean)

---

## Files Listed (Verified Inventory)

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

- `omega_engine\alephir`
- `fm\lean\AlephIR`
- `src\alephir` (`aleph-ir` Rust crate, 39/39 tests passing)

---

### WDP

- **RandomPaper:** `atlas\paper_1_time.md`
- **Research Program:** `atlas\ANA-004-WDP`
- **Research Paper:** `atlas\ANA-004-WDP\paper.md`
- **Paper Claim Ledger:** `atlas\ANA-004-WDP\paper_claim_ledger.md`
- **Paper Change Log:** `atlas\ANA-004-WDP\paper_change_log.md`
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
- **`fm/lean/lakefile.toml:989`:** `EmbeddedLimitsSource` points to a stale `atlas/papers/000_anomalon_cosmos/...` path (imported by `Aleph.«0.3.5.0.2.DecisionMemory»`).
- **`code/rust/Cargo.toml`:** `default-members` lists `code_manipulation`, which is absent from workspace `members`.

---

## Final WDP → Aleph/AlephIR Merge Plan (Ordered Tranches)

1. **Tranche 1 (Lean `OmegaCodex`):** Execute verified `DELETION_LEDGER.md` removal of `fm/lean/Math/OmegaCodex/*` (4/4 byte-identical to `fm/lean/Aleph/OmegaCodex/*`).
2. **Tranche 2 (Lean `Imported` & `WitnessedDifference`):** Run `fm/lean/AlephIR/ExportIR.lean` + `src/alephir` declaration-level duplicate/axiom census over `fm/lean/Math/Imported/` (6 files), `fm/lean/Math/WitnessedDifference/` (297 files), and `atlas/ANA-000-ALEPH/lean4/AlephCore/` (37 files). Migrate only zero-Mathlib, single-owner modules into `fm/lean/Aleph`, keeping Mathlib-dependent `ANA-004-WDP` files fenced.
3. **Tranche 3 (Rust Single-Owner Consolidation):** Reconcile the 62 differing primitive modules and 24 differing `genesis_*.rs` modules across `code/rust/` and `src/omega_engine/wdp/`, and migrate `alpha_engine` / `wdp` finite kernel calls onto `src/aleph` (or one shared crate) with zero copied files.
4. **Tranche 4 (Executable Parity Expansion):** Expand the JSONL differential corpus between `src/aleph` (`aleph-check.exe`) and `atlas/ANA-000-ALEPH/lean4` (`aleph-lean-check.exe`) beyond the current 54 fixtures + 50 seeded random cases as each tranche lands.

---

### Closely Related Research Programs and Likely Next Candidates for Aleph and AlephIR Merge

1. **DDC:** `code\rust\wdp\ddc`, `code\rust\wdp\bin\dda_gate.rs`, `code\rust\wdp\bin\ddc_parse.rs`, `src\omega_engine\wdp\ddc`, `src\omega_engine\type\ddc_op.rs`, `src\omega_engine\wdp\bin\omega_coda_cli.rs`
   - 1a. Paper: `atlas\ANA-080-DDC`
2. **Prime Algos:** `code\rust\wdp\prime_algos`, `src\omega_engine\wdp\prime_algos`
   - Paper: `atlas\ANA-081-PRIME-ALGOS`
3. **CODA:** `code\rust\wdp\coda`, `src\omega_engine\wdp\coda`, `src\omega_engine\state`
   - Papers: `atlas\ANA-100-CODA`, `atlas\ANA-101-CODA-A`, `atlas\ANA-102-CODA-Q`, `atlas\ANA-103-CODA-CS-Q`, `atlas\ANA-104-CODA-CS`, `atlas\ANA-105-CODA-OR`, `atlas\ANA-106-CODA-MUR`, `atlas\ANA-107-CODA-FDA`, `atlas\ANA-108-CODA-FOC`, `atlas\ANA-109-CODA-GTLA`, `atlas\ANA-110-CODA-PRIM-AXIOMATICS`
4. **LGGR:** `fm\lean\Math\LGGR`
