# Aleph Foundations — Early Math Alignment Receipt (`0.0.*`)

AuthorityEffect: None.

## Metadata

| Field | Value |
| --- | --- |
| Branch | `antigravity/aleph-early-math-alignment` |
| Starting commit SHA (`origin/wdp-lean`) | `0eed00cf8faf91327c80e361c35dc4fe2cf6fab4` |
| Lean toolchain | `leanprover/lean4:v4.35.0` (Lake 5.0.0) |
| External dependencies | None (`Init` only; zero Mathlib imports) |
| Scope | `fm/lean/Aleph/0.0.0.0.0.MinusOne.lean` through `0.0.2.1.1.ZeroEquivalence.lean` (17 modules built; 11 modified/created + `Aleph.lean`) |
| New module | `fm/lean/Aleph/0.0.0.0.9.DiscreteDescent.lean` (filed at `0.0.0.0.9` to avoid colliding with pre-existing `(0,0,0,0,5)` shared by `Refinement` and `TeachingInterface`) |

## Correspondences Formalized

Classification labels distinguish exact equivalences, specializations, generalizations, and structural correspondences.

| Module | Established Mathematical Structure | Relationship | Key Declarations | Axiom Ceiling |
| --- | --- | --- | --- | --- |
| `0.0.0.0.1.Mark.lean` | Covariant Yoneda lemma `Nat(Hom(S, -), F) ≃ F(S)` on `Type 0`, `F = Id` specialization, contravariant full faithfulness `Nat(Hom(S, -), Hom(T, -)) ≃ (T → S)`, initial object (`Empty`), terminal object (`Unit`) | `EXACT EQUIVALENCE` (`yonedaEquiv`, `natReader_is_yoneda_id`), `SPECIALIZATION` (`yonedaReaderEquivSlot`, `yonedaEmbedding_full_faithful`), `EXACT EQUIVALENCE` (`EmptyCarrier.isInitial`, `Mark.isTerminal`) | `EndoFunctor`, `idFunctor`, `homFunctor`, `YonedaNat`, `yonedaEquiv`, `natReader_is_yoneda_id`, `yonedaEmbedding_full_faithful`, `EmptyCarrier.isInitial`, `Mark.isTerminal` | `{}` pointwise; `{Quot.sound}` via `funext` for structural equality |
| `0.0.0.0.2.Relation.lean` | Direct-image / pullback Galois connection `Push ⊣ Pull`, kernel-pair exact-label characterization, bottom/top of refinement lattice | `EXACT EQUIVALENCE` (`push_le_iff_le_pull`, `exactLabel_iff_pull_eq`), `STRUCTURAL CORRESPONDENCE` (`botCriterion`, `topCriterion` with `infCriterion`/`supCriterion`) | `Pull`, `push_le_iff_le_pull`, `preserves_iff_push_le`, `preserves_iff_le_pull`, `reflects_iff_pull_le`, `le_pull_push`, `push_pull_le`, `ExactLabel`, `exactLabel_implies_equivalence`, `botCriterion`, `topCriterion` | `{}` (removed duplicate classical `finite_nested_attains_infCriterion`) |
| `0.0.0.0.4.FiberObstruction.lean` | Kernel-pair coequalizer universal property and canonical epi–mono image factorization of `pi : X → R` | `EXACT EQUIVALENCE` (`realizedReportFiber_isCoequalizer`, `recoverable_iff_fiberConstant`), `SPECIALIZATION` (`realized_epi_mono_factorization`) | `FiberConstant`, `Recoverable`, `KernelPair`, `realized_fiber_decode_unique`, `realizedReportFiber_isCoequalizer`, `realizedProjection`, `realizedInclusion`, `realized_epi_mono_factorization` | `{Quot.sound}` |
| `0.0.0.0.5.Refinement.lean` | Report preorder, categorical product universal property of `Joint`, partition-lattice meet of kernels | `EXACT EQUIVALENCE` (`joint_mediating_unique`, `joint_kernel_iff_inter`) | `joint_universal`, `added_coordinate_must_separate`, `factors_refl`, `factors_trans`, `joint_mediating_unique`, `joint_kernel_iff_inter` | `{}` / `{Quot.sound}` |
| `0.0.0.0.6.CriterionRetention.lean` | Split monomorphism / section–retraction algebra and positive semiconjugacy → compression bridge | `SPECIALIZATION` (split mono properties), `STRUCTURAL CORRESPONDENCE` (contrasted with `exactRecovery_does_not_force_commutation`) | `exactRecovery_injective`, `exactRecovery_surjective`, `exactRecovery_idempotent`, `exactRecovery_comp`, `semiconjugacy_implies_recoveredDynamics` | `{}` |
| `0.0.0.0.7.ClassicalCriterionInfimum.lean` | Classical finite-intersection-property (FIP) compactness on a fixed finite list | `SPECIALIZATION` (repaired import `0.0.0.0.1` → `0.0.0.0.2`, added `set_option autoImplicit false`) | `finite_nested_attains_infCriterion` | `{propext, Classical.choice, Quot.sound}` |
| `0.0.0.0.8.MagmoidalLawvere.lean` | Cartesian `Type u` instantiation of `PointedMagmoidalDiag`, deriving functional Lawvere and represented-confrontation diagonal refusal | `SPECIALIZATION` (`typeMagmoidalDiag` specializes `PointedMagmoidalDiag`; non-total `confrontation_lawvere_missing_image` remains strictly more general) | `typeMagmoidalDiag`, `functionalLawvere_from_magmoidal`, `functionalLawvere_from_magmoidal_poly`, `confrontation_lawvere_from_magmoidal`, `confrontation_no_total_surjection_from_magmoidal` | `{}` |
| `0.0.0.0.9.DiscreteDescent.lean` | Discrete 2-complex chains/cochains, `∂₁`/`∂₂`, `d⁰`/`d¹`, `d¹ ∘ d⁰ = 0`, Stokes duality (`stokes1`/`stokes2`), `Cokernel`, `H¹ = ker d¹ / im d⁰`, `Residual`, Čech nerve `kernelComplex` bridge to `Obstruction.O`, Čech vanishing with section, `MinusOne.g3Verdict` → `g3Loop` residual / `g3Filled` curvature | `EXACT EQUIVALENCE` (`obstructionO_iff_d0_nonzero`, `d0_kernelComplex_zero_iff_realized_decode`, `residual_iff_nonzero_H1`), `SPECIALIZATION` (`kernelComplex_cocycle_exact_of_section`, `g3Loop_has_residual`, `g3Filled_defect_not_cocycle`) | `AbGroup`, `AbGroup.Z2`, `Complex2`, `d0`, `d1`, `d1_comp_d0`, `stokes1`, `stokes2`, `boundary_sq_zero_paired`, `Cokernel`, `H1`, `Residual`, `kernelComplex`, `kernelComplex_cocycle_exact_of_section`, `g3Verdict_matches_g3Defect`, `g3Loop_H1_nonzero`, `g3Filled_defect_not_cocycle` | 27 theorems `{}`; 5 theorems `{propext, Quot.sound}`; zero `Classical.choice` |
| `0.0.1.2.0.Apartness.lean` | Bishop–Heyting tightness, pullback of apartness along a function, strong extensionality | `GENERALIZATION` (`decidableEq_ne_isApart`), `SPECIALIZATION` (`IsApart.pullback`, `pullback_ne_indist_iff_eq`, `stronglyExtensional_preserves_indist`) | `decidableEq_ne_isApart`, `IsTight`, `decidableEq_ne_tight`, `IsApart.pullback`, `StronglyExtensional`, `pullback_ne_indist_iff_eq`, `stronglyExtensional_preserves_indist` | `{}` |
| `0.0.2.0.0.PointedInitiality.lean` | Category laws on `PtdRel`, uniqueness of initial objects up to unique isomorphism, terminality of `loop` | `EXACT EQUIVALENCE` (`initials_unique_iso`, `loop_terminal`) | `comp_idH`, `idH_comp`, `comp_assoc`, `Iso`, `initials_unique_iso`, `Terminal`, `loop_terminal` | `{}` / `{Quot.sound}` |
| `0.0.2.1.1.ZeroEquivalence.lean` | Quotient coequalizer bijection, exact match with `Obstruction.ReportKernel`, contravariant functoriality of `relabel` | `EXACT EQUIVALENCE` (`quotient_universal_equiv`, `realizedReportFiber_eq_residualQuotient`) | `realizedReportFiber_eq_residualQuotient`, `QuotientUniversalEquiv`, `quotient_universal_equiv`, `relabel_id`, `relabel_comp`, `relabelQuotientMap_id`, `relabelQuotientMap_comp` | `{}` / `{Quot.sound}` |

Also repaired pre-existing elaboration issues in scope:

- `0.0.1.1.0.BooleanDifference.lean:126`: fixed dangling `#print axioms counterpart_unique_from_S2` → `counterpart_unique`.
- `0.0.1.2.0.Apartness.lean`: added missing `#print axioms` for `triEdge3_irrefl`, `triEdge3_not_isApart`, `triEdge3_symm`.
- `0.0.2.0.0.PointedInitiality.lean`: removed dangling `#print axioms oriented_rigid`.
- `0.0.2.1.1.ZeroEquivalence.lean`: fixed `pair_descent_partial_obstruction` → `pair_of_reads_does_not_descend`.
- `fm/lean/Aleph.lean`: fixed `0.0.0.0.7.CriterionRetention` → `0.0.0.0.6.CriterionRetention`, `0.0.0.0.6.TeachingInterface` → `0.0.0.0.5.TeachingInterface`, and registered `0.0.0.0.0.MinusOne`, `0.0.0.0.7.ClassicalCriterionInfimum`, `0.0.0.0.8.MagmoidalLawvere`, `0.0.0.0.9.DiscreteDescent`.

## Verification Results

| Check | Result | Status |
| --- | --- | --- |
| `lake build` across all 17 early Aleph modules | Exit 0, 18 jobs, 0 errors, 0 `sorryAx`, 0 custom axioms | `CHECKED` |
| Axiom audit across build log (500 `#print axioms` lines) | `Classical.choice` only in the 3 explicit `MinusOne.classical_*` theorems and `0.0.0.0.7.ClassicalCriterionInfimum.finite_nested_attains_infCriterion`; all other 15 modules use only `{}` / `{propext}` / `{Quot.sound}` | `CHECKED` |
| `0.0.1.2.0.Apartness.lean` rebuild after 3 added `#print axioms` | Exit 0, 4 jobs; `triEdge3_irrefl`, `triEdge3_not_isApart`, `triEdge3_symm` depend on `[propext]` | `CHECKED` |
| Boundary & hygiene script over all 17 modules | 0 `sorry`/`admit`/custom `axiom`, 0 missing `AuthorityEffect:`, 0 missing `set_option autoImplicit false`, 0 forbidden/upward/forward imports, 0 missing `#print axioms` after `Apartness` fix | `CHECKED` |
| `python fm/lean/Aleph/build_aleph_tree.py` | Regenerated `_aleph_tree.json` and `_aleph_tree.yaml` | `CHECKED` |

## Claim-Disciplined Summary

1. **What this supports:** On `leanprover/lean4:v4.35.0` using only Lean core `Init`, all 17 early `0.0.*` Aleph modules elaborate cleanly with zero `sorry`, `admit`, or custom axioms, explicitly realizing the covariant Yoneda lemma on `Type 0` (and its `F = Id` and `F = Hom(T, -)` instances), the `Push ⊣ Pull` Galois connection, kernel-pair coequalizer and epi–mono image factorization, categorical product universality of `Joint`, split-monomorphism algebra, the `typeMagmoidalDiag` instantiation of `PointedMagmoidalDiag`, Init-only discrete 2-complex cohomology (`d¹ ∘ d⁰ = 0`, Stokes duality, `H¹`, Čech section vanishing, and the `MinusOne.g3Verdict` → `g3Loop`/`g3Filled` bridge), Bishop–Heyting apartness pullback/tightness, `PtdRel` category laws, and `ZeroEquivalence` quotient universality.
2. **What this does not support:** This does not cover modules beyond `0.0.2.1.1.ZeroEquivalence.lean`, does not replace non-total `MinusOne.Confrontation` diagonal theorems with total-function Lawvere theorems (non-total confrontations remain strictly more general), does not construct a full `Mathlib`-level category theory or simplicial homology library, and does not resolve the pre-existing `(0,0,0,0,5)` duplicate address between `Refinement` and `TeachingInterface`.
3. **Narrowest defensible claim:** Scoped reconstruction of 11 early `fm/lean/Aleph/0.0.*` modules (plus creation of `0.0.0.0.9.DiscreteDescent.lean`) makes those standard mathematical structures explicit in Lean core `Init` and passes `lake build` across the 17 early targets with `Classical.choice` confined to the 4 explicitly classical theorems.
4. **Next test needed:** Reconcile this branch with PR #1821 (`antigravity/aleph-first-100`) if both are merged, and connect higher cohomology/gauge modules (`0.4.1.*`) to `Aleph.DiscreteDescent` where exact correspondences exist.
