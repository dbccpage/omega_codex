import Gln.GaussianModel.TensorProducts.Zeros.Defs

noncomputable section
namespace GaussianTensorProducts.Zeros
open Filter Real

variable {q : ℕ} {a : ℕ → ℂ}

theorem Datum.Small.mono {D : Datum q} {M M' t y θ θ'} (h : D.Small a M t y θ θ') (l : M ≤ M') : D.Small a M' t y θ θ' :=
  h.imp fun _ h => ⟨fun m => (h.1 m).trans (mul_le_mul_of_nonneg_right l ArithmeticFunction.vonMangoldt_nonneg), h.2.1, h.2.2.trans l⟩

theorem Datum.sharp (D : Datum q) (C : ℕ)
    (h : ∃ᶠ A : ℕ in atTop, ∀ᶠ R : ℝ in atTop, ∀ y θ θ', |y| ≤ R ^ A → D.Small a (R ^ C) (A * log R) y θ θ') : Sharp a q := by
  refine ⟨D, fun ε pos => ?_⟩
  obtain ⟨A, h, z, l⟩ := (h.and_eventually ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.const_mul_atTop pos).eventually_ge_atTop (C : ℝ)))).exists
  filter_upwards [(tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (Nat.cast_pos.2 z))).eventually h, eventually_ge_atTop 0] with t h tp y θ θ' le
  simp only [Function.comp, id, ← exp_nat_mul, log_exp, mul_div_cancel₀ t (Nat.cast_ne_zero.2 z.ne')] at h
  exact (h y θ θ' le).mono (by grw [l, mul_assoc, mul_div_cancel₀ t (by positivity)])

end GaussianTensorProducts.Zeros
