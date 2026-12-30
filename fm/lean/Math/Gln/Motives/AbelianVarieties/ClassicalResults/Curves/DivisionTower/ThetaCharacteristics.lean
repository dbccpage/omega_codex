import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Curves
open ShtukaTheory.Abelian Matrix Polynomial Filter Topology Real

variable (g : ℕ)

theorem lTranslate : LTranslate g := by
  intro period ψ hψ N b θ θ' hN hθ hθ' u φ
  have N0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have N1 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have shift {η} (h : IsTheta period 1 1 η) (a : HomologyBasisIndex g → ℤ) (z) : η (z + period fun i => a i) =
      Complex.exp (6 * π * inner ℂ (period fun i => a i) z + 3 * π * ‖period fun i => a i‖ ^ 2) * η z := by
    simpa only [Nat.cast_one, one_mul] using h.shift a z
  have im (a : HomologyBasisIndex g → ℤ) : (inner ℂ (period fun i => a i) u).im = (a ⬝ᵥ ψ *ᵥ b : ℤ) / (6 * N) := by
    rw [hψ]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div,
      mul_div_assoc]
  have key (a : HomologyBasisIndex g → ℤ) (z) : φ (z + period fun i => a i) =
      Complex.exp (2 * π * Complex.I * (a ⬝ᵥ ψ *ᵥ b : ℤ) / N) *
      (Complex.exp (6 * π * inner ℂ (period fun i => a i) z + 3 * π * ‖period fun i => a i‖ ^ 2) * φ z) := by
    have sub := Complex.sub_conj (inner ℂ (period fun i => a i) u)
    rw [inner_conj_symm, im, sub_eq_iff_eq_add] at sub
    simp only [φ]
    rw [add_right_comm, shift hθ, inner_add_right, inner_add_right, sub]
    simp only [← mul_assoc, ← Complex.exp_add]
    congr 2
    generalize a ⬝ᵥ ψ *ᵥ b = m
    push_cast
    field_simp
    ring
  refine ⟨⟨?_, fun a z => ?_⟩, fun a z => ?_⟩
  · exact ((innerSL ℂ u).differentiable.const_mul (6 * π : ℂ)).neg.cexp.mul
      (hθ.differentiable.comp (differentiable_id.add_const u))
  · have one : Complex.exp (2 * π * Complex.I * (((N : ℤ) • a) ⬝ᵥ ψ *ᵥ b : ℤ) / N) = 1 := by
      rw [smul_dotProduct, smul_eq_mul, ← Complex.exp_int_mul_two_pi_mul_I (a ⬝ᵥ ψ *ᵥ b)]
      congr 1
      generalize a ⬝ᵥ ψ *ᵥ b = m
      push_cast
      field_simp
    have := key ((N : ℤ) • a) z
    rw [one] at this
    simpa only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, Nat.cast_one, one_mul] using this
  · rw [key, shift hθ', mul_div_assoc, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

end AbelianMotives.ClassicalResults₂.Curves
