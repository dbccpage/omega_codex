import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NormalGeneration.ClassicalTheta

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open ShtukaTheory.Abelian Complex KClassical MvPolynomial

theorem kNormal_of (hB : LevelThreeProductsGenerateLevelSix) (hS : TranslateProductsGenerateLevelSum) (hD : CanonicalToClassicalTheta) : KNormal := by
  intro g Ω ι _ θ hΩ hθ k φ hk hφ
  obtain ⟨τ, L, q, hτ, -, -, h, -⟩ := hD g Ω hΩ
  have h0 : ∀ x y : ℂ, exp x * (exp (-x) * y) = y := fun x y => by
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have one : ∀ f ∈ space (6 * 1) τ 0, ∃ F : MvPolynomial ι ℂ, F.IsHomogeneous 1 ∧
      ∀ z, f z = exp (6 * (1 : ℕ) * q z) * eval (θ · (L z)) F := by
    intro f hf
    obtain ⟨c, hc⟩ := hθ.2 (fun v => exp (-(6 * (1 : ℕ) * q (L.symm v))) * f (L.symm v)) (by
      rw [h]
      simp only [ContinuousLinearEquiv.symm_apply_apply, h0]
      exact hf)
    refine ⟨∑ i, C (c i) * X i, IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _, fun z => ?_⟩
    have h1 := hc (L z)
    simp only [ContinuousLinearEquiv.symm_apply_apply] at h1
    simp only [map_sum, map_mul, eval_C, eval_X, ← h1, h0]
  have all : ∀ n : ℕ, 1 ≤ n → ∀ f ∈ space (6 * n) τ 0, ∃ F : MvPolynomial ι ℂ, F.IsHomogeneous n ∧
      ∀ z, f z = exp (6 * n * q z) * eval (θ · (L z)) F := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact one
    | succ n hn ih =>
      intro f hf
      refine Submodule.mul_induction_on (six_le hB hS hτ hn hf) ?_ ?_
      · intro a ha b hb
        obtain ⟨A, hA, ea⟩ := one a ha
        obtain ⟨B, hB, eb⟩ := ih b hb
        refine ⟨B * A, hB.mul hA, fun z => ?_⟩
        rw [Pi.mul_apply, ea, eb, map_mul, mul_mul_mul_comm, ← Complex.exp_add, mul_comm (eval _ A)]
        congr 2
        push_cast
        ring
      · rintro a b ⟨A, hA, ea⟩ ⟨B, hB, eb⟩
        exact ⟨A + B, hA.add hB, fun z => by rw [Pi.add_apply, ea, eb, map_add, mul_add]⟩
  obtain ⟨F, hF, e⟩ := all k hk _ ((h k φ).1 hφ)
  refine ⟨F, hF, fun v => ?_⟩
  obtain ⟨z, rfl⟩ := L.surjective v
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) (e z)

end AbelianMotives.ClassicalResults₂.Cv
