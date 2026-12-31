import Gln.GaussianModel.RankTwo.Square.Kernels.TriangleRule

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ)

theorem exists_E_strip_log : ∃ C > 0, ∀ (ξ : Posn) ℓ h, 0 < ℓ → ℓ ≤ 1 → 0 ≤ h → Q.E (strip ξ ℓ h) ≤ C * Real.exp ξ.1 * h ^ 2 * ℓ * Real.log (2 / ℓ) := by
  obtain ⟨C, c, k⟩ := Q.exists_E_strip_sharp
  refine ⟨2 * C, by positivity, fun ξ ℓ h p l n => (k ξ p l n).trans ?_⟩
  have : 1 - Real.log ℓ ≤ 2 * Real.log (2 / ℓ) := by linarith [Real.log_div two_ne_zero p.ne', Real.log_nonpos p.le l, Real.log_two_gt_d9]
  grw [this]; exact le_of_eq (by ring)

end RankTwoForms.Square
