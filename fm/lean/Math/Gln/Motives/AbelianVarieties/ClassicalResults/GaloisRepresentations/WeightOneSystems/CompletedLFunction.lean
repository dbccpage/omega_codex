import Gln.Motives.AbelianVarieties.ClassicalResults.GaloisRepresentations.WeightOneSystems.GaloisStatements

set_option autoImplicit false

noncomputable section

open Complex

namespace AbelianMotives.ClassicalResults₂.WeightOneSystems

theorem l_analytic : LAnalytic := by
  intro k _ D m C η Λ₀ gamma h eq
  obtain ⟨μ, g, -, pos, -, d, -, p⟩ := h.completes
  simp only [Int.cast_one, ofReal_natCast] at g d p
  have C0 : (C : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.cast_ne_zero.1 pos.ne')
  have c0 (s : ℂ) : (C : ℂ) ^ s ≠ 0 := fun e => C0 ((cpow_eq_zero_iff _ _).1 e).1
  have d' : Differentiable ℂ Λ₀ := by
    simpa only [Function.comp_def, id, sub_add_cancel] using d.comp (differentiable_id.sub_const (1 / 2 : ℂ))
  refine ⟨fun s => Λ₀ s / (C : ℂ) ^ ((s - 1 / 2) / 2) / Gammaℂ s ^ m, fun s => Λ₀ s / (C : ℂ) ^ ((s - 1 / 2) / 2), fun s hs => ⟨?_, ?_⟩,
    d'.div (((differentiable_id.sub_const _).div_const _).const_cpow (.inl C0)) fun s => c0 _, fun s => ?_, fun s hs => ?_⟩
  · have a := p (s - 1 / 2) (by simp; linarith)
    simp only [sub_add_cancel, Multiset.prod_map_inv, g, gamma, Multiset.map_zero, Multiset.prod_zero, mul_one] at a
    rwa [← div_eq_mul_inv, div_right_comm] at a
  · have ne : Gammaℂ s ≠ 0 := by
      rw [← Gammaℝ_mul_Gammaℝ_add_one]
      exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos (by linarith)) (Gammaℝ_ne_zero_of_re_pos (by simp; linarith))
    exact (mul_div_cancel₀ _ (pow_ne_zero m ne)).symm
  · show Λ₀ s / _ = _ * (Λ₀ (2 - s) / _)
    rw [show (2 - s - 1 / 2) / 2 = (1 - s) + (s - 1 / 2) / 2 by ring, cpow_add _ _ C0, eq s, mul_assoc, ← mul_div_assoc,
      mul_div_mul_left _ _ (c0 _), mul_div_assoc]
  · have := h.zeros s ((div_eq_zero_iff.1 hs).resolve_right (c0 _))
    simpa using this

end AbelianMotives.ClassicalResults₂.WeightOneSystems
