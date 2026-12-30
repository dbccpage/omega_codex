import Gln.GaussianModel.Ramanujan.Variety.Smooth.Frobenius.Localisation

noncomputable section
namespace RamanujanBound
open Finset MvPolynomial
variable {p : ℕ} [hp : Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem isPBasis_X (k : Type*) [CommRing k] [CharDvd k p] [h : PerfectRing k p] : IsPBasis p (X : ι → MvPolynomial ι k) := by
  have := CharDvd.map p (C : k →+* MvPolynomial ι k)
  let σ : (ι →₀ ℕ) × (ι → Fin p) ≃ (ι →₀ ℕ) := (Finsupp.equivFunOnFinite.prodCongr (.refl _)).trans <|
    (Equiv.arrowProdEquivProdArrow ..).symm.trans <| (Equiv.piCongrRight fun _ => (Nat.divModEquiv p).symm).trans Finsupp.equivFunOnFinite.symm
  have mon (m : ι →₀ ℕ) (α : ι → Fin p) (a : k) : monomial m a ^ p * smallMonomial X α = monomial (σ (m, α)) (a ^ p) := by
    simp [monomial_eq, smallMonomial, σ, pow_add, pow_mul, prod_mul_distrib, mul_pow, prod_pow, mul_assoc]
  have co (m : ι →₀ ℕ) (α β : ι → Fin p) (c : MvPolynomial ι k) :
      (c ^ p * smallMonomial X β).coeff (σ (m, α)) = if β = α then c.coeff m ^ p else 0 := by
    induction c using MvPolynomial.induction_on' with
    | monomial n a => rw [mon]; by_cases β = α <;> simp [coeff_monomial, hp.out.ne_zero, *]
    | add a b ha hb => simp only [AddPow.add, add_mul]; split_ifs at * <;> simp [ha, hb, AddPow.add]
  refine isFrobBasis_iff.2 ⟨fun c z => ?_, fun a => ?_⟩
  · ext α m
    exact h.bijective_frobenius.1 (by simpa [coeff_sum, co, hp.out.ne_zero] using congrArg (·.coeff (σ (m, α))) z)
  · change ∃ c, frobComb p _ c = a
    induction a using MvPolynomial.induction_on' with
    | monomial n a =>
      obtain ⟨⟨m, α⟩, rfl⟩ := σ.surjective n
      obtain ⟨a, rfl⟩ := h.bijective_frobenius.2 a
      exact ⟨Pi.single α (monomial m a), by simp [Pi.single_apply, hp.out.ne_zero, ← mon]⟩
    | add a b ha hb =>
      obtain ⟨⟨c, rfl⟩, d, rfl⟩ := And.intro ha hb
      exact ⟨c + d, map_add ..⟩

theorem IsPBasis.trdeg_eq (k : Type) {K : Type} [Field k] [PerfectField k] [CharP k p] [Field K] [Algebra k K] [Algebra.EssFiniteType k K]
    {v : ι → K} (h : IsPBasis p v) : Algebra.trdeg k K = Fintype.card ι := by
  classical
  obtain ⟨s, hs, _⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  let F := IntermediateField.adjoin k (Set.range ((↑) : s → K))
  have := hs.isAlgebraic_field
  have := Algebra.EssFiniteType.of_comp k F K
  have : Module.Finite F K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have := CharDvd.map p (algebraMap k K)
  have := (((isPBasis_X (p := p) (ι := s) k).localization (S := FractionRing _) (nonZeroDivisors _)).map
    hs.1.aevalEquivField.toRingEquiv).card_eq_of_finite h
  rw [← hs.cardinalMk_eq_trdeg]
  simpa [Nat.pow_right_inj hp.out.one_lt] using this

end RamanujanBound
