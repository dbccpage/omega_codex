import Gln.Reciprocity.RegularWeight.Families.DeRhamComplex.SplitJacobian
section

noncomputable section
namespace PhiModuleTheory.O.FormKernelRepresentation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D PhiModuleTheory.O PhiModuleTheory.O.OffsetWeightedBounds

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ}
  {S D : Finset L.Emb} {A : Type} [CommRing A] {ϖ : A} {𝔪 : Ideal A} {B : Type} [CommRing B]
  [Algebra A B] [Algebra O B] {β : Type} [Fintype β] [DecidableEq β] {R : L.IntegralMatrix₂ → Matrix β β B}
  {g : L.IntegralMatrix₂ → Cos L s → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)}
  {ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))}
  [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)]

theorem partialFormKernel_represents (h : PartialFormHypotheses L s S D ϖ 𝔪 R g ch) (k : ℕ) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid)
    (p : Pt L s S) (j : CosetMonomialIndex L s S) (b b' : β × VariableSubsetsOfCard L S D k) :
    IsLimSum (Ideal.span {algebraMap A B ϖ})
      (fun l => partialFormKernel L s S D ϖ R g ch k γ (j, b) (l, b') * cosetMonomialValue L s S B l p)
      (evP L s S ϖ (g γ p.1) p * R γ b'.1 b.1 *
        finsetMinor (fun v w => evP L s S ϖ (jac (Ideal.span {algebraMap A B ϖ}) (ch γ p.1).2 v w) p)
          b.2.1 b'.2.1 * cosetMonomialValue L s S B j (ptAct γ p)) := by
  classical
  have hc := h.base.chart γ hγ p.1 p rfl
  refine isLimSum_fiber p.1 (fun a m ha => ?_) ?_
  · show _ * cosetMonomialValue L s S B (a, m) p = 0
    unfold cosetMonomialValue
    rw [if_neg (fun e => ha e.symm), mul_zero]
  by_cases hcj : (ch γ p.1).1 = j.1
  · set G := g γ p.1 * pbR (Ideal.span {algebraMap A B ϖ}) (ch γ p.1).2 (bForm L S ϖ j.2 b.2.1) b'.2.1
      with hG
    have hs := (isLimSum_nsum (IsRes.isNull_terms G.2 (pointCoordsInAlgebra p))).mul_left (R γ b'.1 b.1)
    have key : R γ b'.1 b.1 * evF (Ideal.span {algebraMap A B ϖ}) (G : MvPowerSeries (PositiveRootVariables L S) B) (pointCoordsInAlgebra p) =
        evP L s S ϖ (g γ p.1) p * R γ b'.1 b.1 *
        finsetMinor (fun v w => evP L s S ϖ (jac (Ideal.span {algebraMap A B ϖ}) (ch γ p.1).2 v w) p)
          b.2.1 b'.2.1 * cosetMonomialValue L s S B j (ptAct γ p) := by
      rw [hG, MulMemClass.coe_mul, restricted_eval_mul (g γ p.1).2 (pbR _ _ _ _).2,
        pullback_single₂ _ _ b.2.1 (bForm_ne j.2 b.2.1) b'.2.1, bForm_self, MulMemClass.coe_mul,
        restricted_eval_mul (substA (Ideal.span {algebraMap A B ϖ}) (ch γ p.1).2 (restrictedMonomial₂ j.2)).2
          (finsetMinor (jac (Ideal.span {algebraMap A B ϖ}) (ch γ p.1).2) b.2.1 b'.2.1).2, evF_finsetMinor, eval_subst_monomial]
      unfold evP cosetMonomialValue
      rw [if_pos (hc.1.trans hcj)]
      simp only [hc.2]
      unfold pointCoordsInAlgebra
      ring
    have hs2 : IsLimSum (Ideal.span {algebraMap A B ϖ})
        (fun m => R γ b'.1 b.1 * (MvPowerSeries.coeff m (G : MvPowerSeries (PositiveRootVariables L S) B) * monomialValue₄ (pointCoordsInAlgebra p) m))
        (evP L s S ϖ (g γ p.1) p * R γ b'.1 b.1 *
        finsetMinor (fun v w => evP L s S ϖ (jac (Ideal.span {algebraMap A B ϖ}) (ch γ p.1).2 v w) p)
          b.2.1 b'.2.1 * cosetMonomialValue L s S B j (ptAct γ p)) := by
      rw [← key]; exact hs
    refine IsLimSum.of_eq hs2 fun m => ?_
    unfold partialFormKernel cosetMonomialValue
    dsimp only
    rw [if_pos hcj, if_pos rfl, hG]
    unfold monomialValue₄ pointCoordsInAlgebra
    ring
  · have e0 : cosetMonomialValue L s S B j (ptAct γ p) = 0 := by
      unfold cosetMonomialValue; rw [if_neg (by rw [hc.1]; exact hcj)]
    rw [e0, mul_zero]
    refine IsLimSum.of_eq (isLimSum_of_support (I := Ideal.span {algebraMap A B ϖ})
      (g := fun _ : PositiveRootVariables L S →₀ ℕ => (0 : B)) ∅ fun _ _ => rfl) fun m => ?_
    unfold partialFormKernel
    dsimp only
    rw [if_neg hcj, zero_mul]
end

end PhiModuleTheory.O.FormKernelRepresentation
end
end
section

namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

theorem formKerD : FormKerD := by
  intro F _ O _ L s S D _ _ A _ ϖ 𝔪 B _ _ _ _ β _ _ R g ch h k
  exact {
    lev := FormKernelRepresentation.finite_partialFormDegree_le h k
    cpl := h.base.cpl
    mem := h.base.mem
    fin := h.base.fin
    wt := fun δ j l => FormKernelRepresentation.partialFormKernel_mem_span_pow h k δ.2 j l
    one := fun j l => by
      show (j = l → partialFormKernel L s S D ϖ R g ch k 1 j l = 1) ∧ (j ≠ l → partialFormKernel L s S D ϖ R g ch k 1 j l = 0)
      rw [FormKernelRepresentation.partialFormKernel_one h k j l]
      exact ⟨fun hjl => if_pos hjl, fun hjl => if_neg hjl⟩
    mul := fun δ δ' j l => FormKernelRepresentation.partialFormKernel_mul h k δ.2 δ'.2 j l }

theorem reprD : PartialFormKernelRepresents := by
  intro F _ O _ L s S D _ _ A _ ϖ 𝔪 B _ _ _ _ β _ _ R g ch h k γ p j b b'
  exact FormKernelRepresentation.partialFormKernel_represents h k γ.2 p j b b'

end PhiModuleTheory.O
end
