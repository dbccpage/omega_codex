# Aleph Phase II — First 100 Files Refactoring & Verification Receipt

AuthorityEffect: None.

## Metadata

| Field | Value |
|---|---|
| Branch | `antigravity/aleph-first-100` |
| Starting commit SHA (`origin/main`) | `2ff5f71567429b04af9d45fb427965242d2bb6e2` |
| Last refactoring commit SHA | `649bd8ba93` |
| Lean toolchain | `leanprover/lean4:v4.35.0` (Lake 5.0.0) |
| Frozen scope | Files #1–#100 (`0.0.0.0.0.MinusOne.lean` through `0.2.4.0.11.PointedOccurrenceCompat.lean`) |
| Primary new assignment | Files #51–#100 (`0.1.5.2.0.BalanceCompletion.lean` through `0.2.4.0.11.PointedOccurrenceCompat.lean`), with continuity review of #44–#50 and defect repair in #1–#43 |
| Exact continuation point for Phase III | `fm/lean/Aleph/0.2.4.0.12.PrimitiveWitness.lean` (file #101) |
| Machine-readable manifest | `fm/lean/Verifications/aleph_phase2_first100_manifest.json` |

## Commit History on Branch

| Commit | Scope |
|---|---|
| `dd506960b1` | Freeze baseline manifest and repair foundation defects (files 1–43) |
| `6cbcc0befe` | Refactor and consolidate Region A (files 44–58) |
| `347bff229f` | Refactor and consolidate Region B (files 59–75 excl. 72; rename `Paper000Relational`) |
| `b4a1237bc7` | Refactor and consolidate Region C (files 76–88 + relocate `FiberWidth`) |
| `649bd8ba93` | Refactor and consolidate Region D (files 89–100) + `#print axioms ObserverBridge.pick_mem` |

## Before / After Counts

Counts below use the identical Python regex counter (`build_aleph_tree.lean_code`) over `2ff5f71567429b04af9d45fb427965242d2bb6e2` and `649bd8ba93`.

| Metric | Baseline (100 files) | After (91 surviving files) | Delta |
|---|---:|---:|---:|
| Files | 100 | 91 | -9 |
| Lines | 37,251 | 37,641 | +390 |
| Definitions (`def`/`abbrev`/`structure`/`inductive`/`class`) | 1,262 | 1,250 | -12 |
| Theorems / lemmas | 2,554 | 2,509 | -45 |
| `#print axioms` commands | 1,938 | 2,624 | +686 |
| `sorry` / `admit` / custom `axiom` tokens | 0 | 0 | 0 |
| Files with `paper` / `Paper` in name or namespace | 1 | 0 | -1 |

Note on line count: adding 686 `#print axioms` lines accounts for more than the +390 net line change; net non-audit source lines decreased.

## Final File Dispositions (Frozen 100-File Manifest)

| Disposition | Count | Status |
|---|---:|---|
| `RETAINED` | 25 | `CHECKED` |
| `REFACTORED` | 55 | `CHECKED` |
| `CONSOLIDATED` | 10 | `CHECKED` |
| `RELOCATED` | 10 | `CHECKED` |
| `BLOCKED` | 0 | — |
| **Total** | **100** | **91 unique surviving files** |

Net file reduction equals 9 (not 10) because five boundary files (`0.2.0.1.0`–`0.2.0.1.4`) consolidated into one new file (`0.2.0.1.0.ReportTermsBoundaries.lean`, net -4), two Region A control files consolidated into existing modules (net -2), and three Region D compat/broken-bridge files were retired (net -3). `0.2.4.0.8.ObserverPairsCompat.lean` was replaced 1-for-1 by `0.2.4.0.8.LiveStageDescentCountermodel.lean`.

## Consolidation, Rename, and Relocation Mappings

| Original File | Disposition | Canonical Target | Summary of Change |
|---|---|---|---|
| `0.1.5.5.1.StageCapacityControls.lean` | `CONSOLIDATED` | `0.1.5.5.0.LiftSchedules.lean` | Absorbed 7 unique lemmas + `WeakLift`; dropped 3 out-of-scope Layer-3 snippets |
| `0.1.5.6.0.HeronControls.lean` | `CONSOLIDATED` | `0.1.5.4.0.GaussianLocalization.lean` | Absorbed `heron_non_contraction_half` and `heron_non_contraction_one_tenth_nat`; dropped dead `intRat` and bool ledger `ana001OpenFrontier` |
| `0.1.6.0.0.Paper000Relational.lean` | `RELOCATED` | `0.1.6.0.0.FiniteMemoryHorizonBounds.lean` | Renamed file and namespace (`Aleph.FiniteMemoryHorizonBounds`) to remove `Paper`; delegated pigeonhole to `ReportCapacity.fin_pigeonhole` |
| `0.1.6.1.0.SourceMinimumRSI.lean` | `RELOCATED` | `0.1.6.1.0.TapDeleteCostDescent.lean` | Renamed file and namespace (`Aleph.TapDeleteCostDescent`) for mathematical clarity |
| `0.2.0.1.0.EmptyReportBoundary.lean` | `CONSOLIDATED` | `0.2.0.1.0.ReportTermsBoundaries.lean` | Merged into unified boundary module |
| `0.2.0.1.1.RetainBoundary.lean` | `CONSOLIDATED` | `0.2.0.1.0.ReportTermsBoundaries.lean` | Merged into unified boundary module |
| `0.2.0.1.2.StableLabelBoundary.lean` | `CONSOLIDATED` | `0.2.0.1.0.ReportTermsBoundaries.lean` | Merged (renamed `StableLabelBoundary` → `DistinctLabelBoundary`) |
| `0.2.0.1.3.RenewBoundary.lean` | `CONSOLIDATED` | `0.2.0.1.0.ReportTermsBoundaries.lean` | Merged into unified boundary module |
| `0.2.0.1.4.InitialReportBoundary.lean` | `CONSOLIDATED` | `0.2.0.1.0.ReportTermsBoundaries.lean` | Merged into unified boundary module |
| `0.2.1.3.1.FiberWidth.lean` | `RELOCATED` | `0.2.3.1.9.FiberWidth.lean` | Eliminated upward dependency on `0.2.3.1.2`; replaced `InstitutionalReasoning` with `Aleph.Obstruction` |
| `0.2.3.1.8.FiberDescentClassifier.lean` | `RELOCATED` | `0.2.3.1.10.FiberDescentClassifier.lean` | Ordered after `FiberWidth`; moved `mistake_iff_O` into `0.3.0.2.0.WitnessExtraction`; switched `InstitutionalReasoning` → `Aleph.Obstruction` |
| `0.2.3.1.9.IndependentComparison.lean` | `RELOCATED` | `0.8.6.2.0.IndependentComparison.lean` | Relocated to `0.8.6.2.0`; delegated pigeonhole to `ReportCapacity.fin_pigeonhole` |
| `0.2.4.0.1.ClosureContinuation.lean` | `RELOCATED` | `0.4.4.0.150.ClosureContinuation.lean` | Relocated to R5 (`0.4.4.0.*`); imports `0.2.4.0.20`, `0.4.4.0.104`, `0.4.4.0.115` |
| `0.2.4.0.2.FactorDomainsCompat.lean` | `CONSOLIDATED` | `0.2.4.0.6.Observation.lean` | Retired redundant compat wrapper after unifying `Observer := Aleph.ZeroEquivalence.Kernel` |
| `0.2.4.0.3.InterpreterLimits.lean` | `RELOCATED` | `0.4.4.0.151.InterpreterLimits.lean` | Relocated to R5 (`0.4.4.0.*`); added `set_option autoImplicit false` |
| `0.2.4.0.4.NetworkFidelity.lean` | `RELOCATED` | `1.2.0.0.75.NetworkFidelity.lean` | Relocated to tree-1 integration layer; fixed missing `ProjectionObstruction.Factorization.ProjectionFactor` import to `Aleph.Discovery.ProjectionObstruction.ProjectionFactor` |
| `0.2.4.0.5.ObsDescentBridge.lean` | `CONSOLIDATED` | `0.2.3.1.0.QuotientDescent.lean` | Retired broken bridge (baseline type mismatch at line 36, nonexistent `Kernel.δ`, `sorryAx`) |
| `0.2.4.0.7.ObservationCompat.lean` | `CONSOLIDATED` | `0.2.4.0.6.Observation.lean` | Retired redundant compat wrapper; added local `ofFrozen := id` in `0.2.4.0.19` |
| `0.2.4.0.8.ObserverPairsCompat.lean` | `REFACTORED` | `0.2.4.0.8.LiveStageDescentCountermodel.lean` | Dropped six redundant `type_of%` checks; kept pure `DiffInterface` live-stage countermodel |
| `0.2.4.0.9.PassageAttachment.lean` | `RELOCATED` | `0.4.4.0.152.PassageAttachment.lean` | Relocated to R5 (`0.4.4.0.*`); dropped unused `PrimitiveContact`/`ContactKernel`; added `autoImplicit false` |
| `0.2.4.0.11.PointedOccurrenceCompat.lean` | `RELOCATED` | `1.2.0.0.76.PointedOccurrenceCompat.lean` | Relocated to tree-1 integration layer; absorbed 3 upward-importing summary wrappers from `0.2.4.0.10.PointedOccurrence` |

## Key Mathematical & Dependency Changes

- **Canonical foundation repairs (Files 1–43):** Fixed stale `0.0.0.0.1.Relation` imports (`0.0.0.0.7`, `0.0.2.3.0`), removed duplicate definitions (`finite_nested_attains_infCriterion`, `same_trans`, `applyItem_preserves_wf`, `joint_least`), removed dangling `#print axioms`, moved classical matrix verification out of constructive `0.0.2.3.1` into `0.0.2.3.4`, added `Aleph.Apartness.decidableEq_ne_isApart`, added `FiberConstant`/`Recoverable`/`Image`/`compress` in `0.0.0.0.4.FiberObstruction`, and restored `joint_universal` + `added_coordinate_must_separate` in `0.0.0.0.5.Refinement`.
- **Region A (Files 44–58):** Removed dead `1.2.0.0.47` import (`46`), upward `0.2.1.2.0` + live `#eval` (`47`), and upward `0.2.3.0.0` (`50`, now using `Refinement.added_coordinate_must_separate`). Delegated `*_ne_isApart` (`49, 51, 53, 54`) to `Apartness.decidableEq_ne_isApart`. Exposed `ring_neg_mul`/`ring_mul_neg` (`53`) and `rationalToGaussianFraction` descent (`55`).
- **Region B (Files 59–75):** Renamed `Paper000Relational` and `SourceMinimumRSI`; resolved merge conflict in `0.1.6.2.0.GenerativeReconstruction` keeping both `LF` and `BicyclicLF` models; consolidated five report-boundary files; dropped forward imports from `71` and `73`; delegated pigeonhole lemmas (`59`, `61`, `74`) to `ReportCapacity.fin_pigeonhole`.
- **Region C (Files 76–88 + `FiberWidth`):** Eliminated duplicate `Observer` / `ObsQuotient` / `InstitutionalReasoning` paths by routing directly to `0.0.0.0.4.FiberObstruction`, `0.0.0.0.5.Refinement`, and `0.0.2.1.1.ZeroEquivalence`; added `#print axioms ObserverBridge.pick_mem`; fixed `0.8.1.0.8.PartitionAppendObstruction:89,92`.
- **Region D (Files 89–100):** Unified `0.2.4.0.6.Observation.Observer := Aleph.ZeroEquivalence.Kernel` (keeping all four `Math/InformationTheory/*` callers compiling), retired three redundant/broken compat files, purified `0.2.4.0.8` and `0.2.4.0.10`, and relocated five upward-importing modules (`150`, `151`, `152`, `75`, and `76`). Fixed 1-line `PrimDiff.oriented_rigid` → `oriented_rigid_of_preserves` in `1.2.0.0.9.PrimitiveCats.lean:388`.

## Compilation, Axiom Audit, and Boundary Results

| Check | Result | Status |
|---|---|---|
| Phase 1 `lake build` (files 1–43) | Exit 0, 48 jobs | `CHECKED` |
| Phase 2 `lake build` (13 Region A surviving + 5 downstream) | Exit 0, 48 jobs; zero `sorryAx`, zero `Classical.choice` in Region A | `CHECKED` |
| Phase 3 `lake build` (12 Region B surviving + 5/6 downstream) | Exit 0; zero `sorryAx` | `CHECKED` |
| Phase 4 `lake build` (13 Region C surviving/relocated + 5 buildable downstream) | Exit 0; zero `sorryAx` | `CHECKED` |
| Phase 5 `lake build` (`0.2.4.0.0`, `0.2.4.0.6`, `0.2.4.0.8`, `0.2.4.0.10`, `0.2.4.0.19`, `1.2.0.0.76` + 4 `InformationTheory.*` callers + 10 `0.4.4.0.*` deps) | Exit 0; zero `sorryAx` | `CHECKED` |
| Phase 5 relocated `lake build` (`0.4.4.0.150`, `0.4.4.0.151`, `0.4.4.0.152`, `1.2.0.0.75`) | Exit 0 (`150/151/152` on 67-job run; `75` on 47-job run after fixing `ProjectionFactor` import); axioms `{propext, Quot.sound}` only | `CHECKED` |
| `0.2.3.0.0.ObserverBridge` rebuild after adding `#print axioms ObserverBridge.pick_mem` | Exit 0, 12 jobs; `ObserverBridge.pick_mem` depends on `[propext, Quot.sound]` | `CHECKED` |
| `python fm/lean/Aleph/build_aleph_tree.py` | Exit 0 (`address_files=817 non_address=2646 total_files=3478`) | `CHECKED` |
| Strict hygiene scan across all 91 surviving files | 0 `paper`/`Paper` hits, 0 `sorry`/`admit`/custom `axiom`, 0 missing `AuthorityEffect:`, 0 missing `set_option autoImplicit false`, 0 missing `#print axioms` | `CHECKED` |
| Full-tree Lean build (`lake build` across all 3,478 files) | Not run (scoped incremental checks only per repository policy) | `OPEN` |

Axiom scope: all elaborated declarations checked in the 91 surviving files depend only on standard Lean 4 foundational axioms (`propext`, `Quot.sound`, and `Classical.choice` only where explicitly classical), with zero `sorryAx` and zero custom `axiom` declarations. `PROVED` applies only to individual Lean-elaborated theorem statements within their explicit hypotheses.

## Remaining Boundary Caveats & Pre-existing Out-of-Scope Failures

| Item | Status | Detail |
|---|---|---|
| Duplicate address `(0, 0, 0, 0, 5)` | `OPEN` | Pre-existing between `0.0.0.0.5.Refinement.lean` and `0.0.0.0.5.TeachingInterface.lean` (files 1–43; untouched per scope) |
| Duplicate stem `Observation` | `OPEN` | Pre-existing between `0.2.4.0.6.Observation.lean` and out-of-scope `0.4.4.0.81.Observation.lean` |
| Tree-1 imports of `0.4.4.0.*` | `OPEN` | `1.2.0.0.75.NetworkFidelity` and `1.2.0.0.76.PointedOccurrenceCompat` import tree-0 `0.4.4.0.*`; `check_import_boundary.py` compares `RUNG["2"]=R4 < RUNG["4"]=R5` without distinguishing tree 1 from tree 0 |
| `fm/lean/Verifications/check_aleph_preservation.py` | `UNCOMPILED` | Pre-existing failure on `origin/main` (`ModuleNotFoundError: No module named 'build_aleph_dag'`) |
| `fm/lean/Aleph/0.8.2.3.0.TaskBoundReplay.lean:78` | `UNCOMPILED` | Pre-existing out-of-scope failure (`mem_active original`, `sorryAx`) |
| `AlephIR.Pilot.{Bridge,Checked}` | `UNCOMPILED` | Pre-existing out-of-scope `srcDir` mismatch when invoked from `fm/lean` |
| `0.5.0.0.0.QubitReadout` / `0.5.1.0.0.TorusReadoutCost` | `UNCOMPILED` | Pre-existing out-of-scope missing `Aleph.Sciences.Quantum.*` |

## Claim-Disciplined Summary

1. **What this supports:** Within the frozen first 100 files of `fm/lean/Aleph` on `leanprover/lean4:v4.35.0`, 91 unique surviving modules elaborate under Lake without `sorry`, `admit`, or custom axioms; 10 files were consolidated into canonical modules (net -9 files), 10 were renamed/relocated, `paper`/`Paper` names were removed from filenames and namespaces in scope, and checked `#print axioms` commands cover all public theorems in the 91 surviving files.
2. **What this does not support:** This does not establish that all 3,478 files under `fm/lean/Aleph` compile together, does not resolve pre-existing out-of-scope failures (`TaskBoundReplay`, `QubitReadout`, `TorusReadoutCost`, `AlephIR.Pilot.*`, `check_aleph_preservation.py`), does not eliminate the pre-existing `(0,0,0,0,5)` duplicate address or `Observation` stem collision with `0.4.4.0.81`, and does not make empirical claims about AlephIR or external systems.
3. **Narrowest defensible claim:** Scoped refactoring of `fm/lean/Aleph` files #1–#100 (through `0.2.4.0.11.PointedOccurrenceCompat.lean`) reduced 100 files to 91 surviving modules, eliminated the `Paper` filename/namespace in scope, repaired baseline elaboration defects, consolidated duplicate/compat structures onto existing canonical definitions, and passed targeted `lake build` and axiom/hygiene checks under `{propext, Quot.sound, Classical.choice}`.
4. **Next test needed:** Phase III starting at `fm/lean/Aleph/0.2.4.0.12.PrimitiveWitness.lean`, plus a separate PR to fix `check_import_boundary.py` tree-1-vs-tree-0 rung comparison and the pre-existing out-of-scope build failures listed above.
