import Gln.Results.Clauses.LFunctions.Growth.ExponentsAndPoles
import Gln.Results.Clauses.AutomorphicForms.Transfer.FinitePlaces

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Growth
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob dualI)

variable {k : Fld} [NumberField k] {A A' B B' Y Y' : Isob k}

theorem IsProduct.twist (h : IsProduct A B Y) (x y : ℝ) : IsProduct (A.map (normTwist x)) (B.map (normTwist y)) (Y.map (normTwist (x + y : ℝ))) := by
  refine ⟨fun v => ?_, fun w => ?_, fun w => ?_⟩
  · rw [(Grand.shift_twist Y _).1, h.1, tensorParameterFinite, tensorParameterFinite, (Grand.shift_twist A _).1, (Grand.shift_twist B _).1, tensorParameter_shift, shift_tensorParameter, shift_shift]
  · rw [(Grand.shift_twist Y _).2.1, h.2.1, tensorParameterReal, tensorParameterReal, (Grand.shift_twist A _).2.1, (Grand.shift_twist B _).2.1]
    exact ((tensorParameter_shift (l := locR) y _ _).trans ((congrArg _ (shift_tensorParameter (l := locR) x _ _)).trans (shift_shift (l := locR) ..))).symm
  · rw [(Grand.shift_twist Y _).2.2, h.2.2, tensorParameterComplex, tensorParameterComplex, (Grand.shift_twist A _).2.2, (Grand.shift_twist B _).2.2]
    simp only [tensorComplexParameters, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def, ofReal_add, add_add_add_comm]

theorem IsProduct.bind (F : CF k × CF k → Isob k) (h : ∀ p, IsProduct {p.1} {p.2} (F p)) (A B : Isob k) : IsProduct A B ((A ×ˢ B).bind F) := by
  refine ⟨fun v => ?_, fun w => ?_, fun w => ?_⟩
  · rw [Pairs.tensorParameterFinite_eq_bind]
    exact Multiset.bind_assoc.trans (Multiset.bind_congr fun p _ => (h p).1 v)
  · refine (Multiset.bind_assoc.trans (Multiset.bind_congr fun p _ => (h p).2.1 w)).trans ?_
    show (A.bind fun a => B.map (Prod.mk a)).bind _ = _
    simp only [tensorParameterReal, realParameter, tenP, Multiset.bind_assoc, Multiset.bind_map, Multiset.singleton_bind]
    exact Multiset.bind_congr fun π _ => Multiset.bind_bind _ _
  · refine (Multiset.bind_assoc.trans (Multiset.bind_congr fun p _ => (h p).2.2 w)).trans ?_
    show (A.bind fun a => B.map (Prod.mk a)).bind _ = _
    simp only [tensorParameterComplex, complexParameter, tensorComplexParameters, Multiset.bind_assoc, Multiset.bind_map, Multiset.singleton_bind, Multiset.map_bind]
    exact Multiset.bind_congr fun π _ => Multiset.bind_bind _ _

theorem exists_pair (π π' : CF k) : ∃ Y, IsProduct {π} {π'} Y ∧ ∀ z, (allPoles Y).count z = if normTwist z π' = contragredient π then 1 else 0 := by
  obtain ⟨π, x, u, rfl⟩ := exists_twist π
  obtain ⟨π', y, u', rfl⟩ := exists_twist π'
  obtain ⟨Y, uY, -, hF, hR, hC, n, -⟩ := grand_riemann_hypothesis_holds.2.2.2.2.2.1 k _ _ (Pairs.unit u) (Pairs.unit u')
  refine ⟨_, IsProduct.twist ⟨fun v => (hF v).1, fun w => (hR w).1, fun w => (hC w).1⟩ x y, fun z => ?_⟩
  have iff : normTwist z (normTwist y π') = contragredient (normTwist x π) ↔ normTwist (z + (x + y : ℝ)) π' = contragredient π := by
    rw [dual_twist, LFunctionPoles.twist_eq_iff, LFunctionPoles.twist_twist, LFunctionPoles.twist_twist, show y + (z + - -(x : ℂ)) = z + (x + y : ℝ) by push_cast; ring]
  rw [count_twist, if_congr iff rfl rfl]
  generalize z + (x + y : ℝ) = c
  by_cases h : ∃ t : ℝ, c = t * I
  · obtain ⟨t, rfl⟩ := h
    rw [← LFunctionPoles.count_poles, n, Multiset.product_singleton, ← Multiset.cons_zero, Multiset.countP_cons, Multiset.countP_zero, zero_add]
    exact if_congr ((BaseChangeAndInduction.UnitarityOfLifts.cf_dual_eq_iff π (normTwist (t * I) π')).symm.trans eq_comm) rfl rfl
  · rw [count_zero uY (not_exists.1 h), if_neg fun e => h (imaginary u' ?_)]
    rw [e]
    exact (grand_riemann_hypothesis_holds.2.2.2.1 k _ (Pairs.unit u)).2.1 _ (Multiset.mem_singleton_self _)

theorem eq_of_recF (h : ∀ᶠ v in cofinite, finiteParameter (ptV k v) A = finiteParameter (ptV k v) B) : A = B := AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds compatibilityPrerequisites_holds.inn k A B (by
  filter_upwards [h, Transfer.Finite.unr_ae A, Transfer.Finite.unr_ae B] with v e a b
  rw [← a.2, ← b.2, e])

theorem allPairs : AllPairs := fun k _ A B => by
  choose F h n using fun p : CF k × CF k => exists_pair p.1 p.2
  have P := IsProduct.bind F h A B
  have P' := IsProduct.bind F h (dualI A) (dualI B)
  obtain ⟨v⟩ := place k
  refine ⟨_, P, ?_, fun Y' e => eq_of_recF (e.mono fun v e => e.trans (P.1 v).symm), ?_, Set.ext fun x => ?_, fun z => ?_⟩
  · refine (eq_of_recF (.of_forall fun v => ?_) : _ = dualI ((A ×ˢ B).bind F)) ▸ P'
    rw [(Grand.dual_par _).1, P.1, P'.1, tensorParameterFinite, tensorParameterFinite, (Grand.dual_par A).1, (Grand.dual_par B).1]
    exact ((LocalCoefficients.wlf.laws _).dual_tensorParameter _ _).symm
  · rw [← Grand.dim _ v, ← Grand.dim A v, ← Grand.dim B v, P.1]
    exact (LocalCoefficients.wlf.laws _).dim_tensorParameter _ _
  · rw [exponents_eq _ v, exponents_eq A v, exponents_eq B v, P.1]
    refine ⟨fun ⟨c, m, e⟩ => ?_, fun ⟨_, ⟨a, m, rfl⟩, _, ⟨b, m', rfl⟩, e⟩ => ?_⟩
    · obtain ⟨a, m, b, m', -, e'⟩ := mem_tensorParameter.1 m
      exact ⟨_, ⟨a, m, rfl⟩, _, ⟨b, m', rfl⟩, e'.symm.trans e⟩
    · have L := LocalCoefficients.wlf.laws (ptV k v)
      obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero (s := (locOf (ptV k v)).ten a.1 b.1) fun e => by
        have := L.dimTensor a.1 b.1
        rw [e] at this
        exact (mul_pos (L.dim_pos _) (L.dim_pos _)).ne this
      exact ⟨(c, x), mem_tensorParameter.2 ⟨a, m, b, m', hc, e.symm⟩, rfl⟩
  · generalize A ×ˢ B = M
    induction M using Multiset.induction_on with
    | empty => rfl
    | cons p M ih => rw [Multiset.cons_bind, allPoles_add, Multiset.count_add, ih, n, Multiset.countP_cons, add_comm]

end MainClauses.ArithmeticGeometry.Growth
