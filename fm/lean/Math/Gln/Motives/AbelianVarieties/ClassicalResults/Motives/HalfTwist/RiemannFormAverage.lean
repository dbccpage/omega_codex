import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.Projections

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open Matrix Complex NumberField Module
open MainClauses.AbelianCuspForms (part)
open MainClauses.AbelianCuspForms.TraceFormEigenspaces
open NumberField.ComplexEmbedding (conjugate)
open scoped Classical ComplexConjugate
open RiemannFormAverage

namespace RiemannFormAverage
variable {N : ℕ}

lemma re_form (H : SquareMatrix₁₄ N ℝ) (v : Fin N → ℂ) : (star v ⬝ᵥ cplx H *ᵥ v).re =
    (fun i => (v i).re) ⬝ᵥ H *ᵥ (fun i => (v i).re) + (fun i => (v i).im) ⬝ᵥ H *ᵥ (fun i => (v i).im) := by
  simp [dotProduct, mulVec, re_sum, im_sum, cplx_apply, Finset.sum_add_distrib]

lemma re_form_pos (H : SquareMatrix₁₄ N ℝ) (hH : ∀ a, a ≠ 0 → 0 < a ⬝ᵥ H *ᵥ a) (v : Fin N → ℂ) (hv : v ≠ 0) : 0 < (star v ⬝ᵥ cplx H *ᵥ v).re := by
  have h0 (a : Fin N → ℝ) : 0 ≤ a ⬝ᵥ H *ᵥ a := by
    by_cases ha : a = 0
    · simp [ha]
    · exact (hH a ha).le
  rw [re_form]
  by_cases h1 : (fun i => (v i).re) = 0
  · refine add_pos_of_nonneg_of_pos (h0 _) (hH _ fun h2 => hv (funext fun i => Complex.ext (congrFun h1 i) (congrFun h2 i)))
  · exact add_pos_of_pos_of_nonneg (hH _ h1) (h0 _)

lemma average {F : Type} [Field F] [NumberField F] [IsCMField F] {ι : Type} [Fintype ι] (b : Basis ι ℚ F) (z : F →ₐ[ℚ] SquareMatrix₁₄ N ℚ) (ψ : SquareMatrix₁₄ N ℚ) :
    ∃ ψ₁ : SquareMatrix₁₄ N ℚ, cplx (rat ℝ ψ₁) = ∑ φ : F →+* ℂ, (proj b z (conjugate φ))ᵀ * cplx (rat ℝ ψ) * proj b z φ := by
  refine ⟨∑ i, (z (IsCMField.complexConj F (b i)))ᵀ * ψ * z (b.traceDual i), ?_⟩
  have e (f : ι → SquareMatrix₁₄ N ℚ) : rat ℝ (∑ i, f i) = ∑ i, rat ℝ (f i) := map_sum (Rat.castHom ℝ).mapMatrix _ _
  rw [e, map_sum]
  simp only [← proj_conj, transpose_sum, transpose_smul, Finset.sum_mul, Matrix.smul_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rat_mul, rat_mul, map_mul, map_mul, rat_transpose, cplx_transpose, cplx_z, cplx_z, Z_eq b z (b.traceDual i), fn, Finset.mul_sum]
  simp only [Matrix.mul_smul]

end RiemannFormAverage

theorem stAverage : StAverage := by
  intro F _ _ _ N z ψ j h
  let b := finBasis ℚ F
  obtain ⟨ψ₁, e⟩ := average b z ψ
  have hc := commute_proj b z h.comm
  refine ⟨ψ₁, ⟨⟨h.pol.sq, cplx_inj ?_, cplx_inj ?_, fun a ha => ?_⟩, h.comm⟩, fun a => rat_inj (cplx_inj ?_)⟩
  · rw [cplx_transpose, map_neg, e, transpose_sum, ← Finset.sum_neg_distrib, ← sum_conj]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [RiemannFormAverage.conj_conj, transpose_mul, transpose_mul, transpose_transpose, ← cplx_transpose, h.pol.alt, map_neg, neg_mul, mul_neg, mul_assoc]
  · have hi := congrArg cplx h.pol.inv
    rw [map_mul, map_mul, cplx_transpose] at hi ⊢
    rw [e, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun φ _ => ?_
    conv_rhs => rw [← hi]
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, ← (hc _).eq, transpose_mul, mul_assoc _ (proj b z φ), ← (hc _).eq]
    simp only [mul_assoc]
  · let x : Fin N → ℂ := fun i => a i
    have e1 : a ⬝ᵥ rat ℝ ψ₁ *ᵥ j *ᵥ a = (x ⬝ᵥ cplx (rat ℝ ψ₁ * j) *ᵥ x).re := by
      rw [mulVec_mulVec]
      generalize rat ℝ ψ₁ * j = H
      simp [x, dotProduct, mulVec, re_sum, cplx_apply]
    have e2 (φ : F →+* ℂ) : proj b z (conjugate φ) *ᵥ x = star (proj b z φ *ᵥ x) := by
      ext i
      simp [← bar_proj, mulVec, dotProduct, bar_apply, x]
    have e3 (φ : F →+* ℂ) : x ⬝ᵥ ((proj b z (conjugate φ))ᵀ * cplx (rat ℝ ψ) * proj b z φ * cplx j) *ᵥ x =
        star (proj b z φ *ᵥ x) ⬝ᵥ cplx (rat ℝ ψ * j) *ᵥ proj b z φ *ᵥ x := by
      rw [mul_assoc, ← (hc _).eq, mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, e2, ← mul_assoc, map_mul, mulVec_mulVec]
    have hp := re_form_pos (rat ℝ ψ * j) fun a ha => by rw [← mulVec_mulVec]; exact h.pol.pos a ha
    rw [e1, map_mul, e, Finset.sum_mul, sum_mulVec, dotProduct_sum, re_sum]
    simp only [e3]
    refine Finset.sum_pos' (fun φ _ => ?_) ?_
    · by_cases hv : proj b z φ *ᵥ x = 0
      · simp [hv]
      · exact (hp _ hv).le
    · by_contra hn
      have h0 (φ : F →+* ℂ) : proj b z φ *ᵥ x = 0 := by
        by_contra hv
        exact hn ⟨φ, Finset.mem_univ _, hp _ hv⟩
      have hx : x = 0 := by
        rw [← one_mulVec x, ← sum_proj b z, sum_mulVec]
        exact Finset.sum_eq_zero fun φ _ => h0 φ
      exact ha (funext fun i => ofReal_injective (congrFun hx i))
  · rw [rat_mul, rat_mul, map_mul, map_mul, rat_transpose, cplx_transpose, cplx_z, cplx_z, e, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, proj_Z, mul_assoc _ (proj b z φ), proj_Z, transpose_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, IsCMField.complexEmbedding_complexConj, ComplexEmbedding.conjugate_coe_eq]

end AbelianMotives.ClassicalResults₂.HalfTwist₂
