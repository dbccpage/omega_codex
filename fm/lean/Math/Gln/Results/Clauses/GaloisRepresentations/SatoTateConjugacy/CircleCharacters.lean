import Mathlib

set_option autoImplicit false

open MeasureTheory AddCircle

namespace MainClauses.ArithmeticGeometry.Name

theorem Types.power (f : Circle →* Circle) (c : Continuous f) : ∃ h : ℤ, ∀ z, f z = z ^ h := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let g : C(AddCircle (1 : ℝ), ℂ) := ⟨fun x => f (toCircle x), continuous_subtype_val.comp (c.comp continuous_toCircle)⟩
  obtain ⟨n, hn⟩ : ∃ n, fourierCoeff g n ≠ 0 := by
    by_contra! z
    have s := has_pointwise_sum_fourier_series_of_summable (f := g) (by rw [funext z]; exact summable_zero) 0
    simp only [z, zero_smul] at s
    exact Circle.coe_ne_zero _ (s.unique hasSum_zero)
  refine ⟨n, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := (homeomorphCircle (T := 1) one_ne_zero).surjective z
  rw [homeomorphCircle_apply]
  have e : fourierCoeff g n = (fourier (-n) x * g x) * fourierCoeff g n := by
    rw [fourierCoeff, ← integral_const_mul, ← integral_add_left_eq_self _ x]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [g, fourier_apply, smul_add, toCircle_add, map_mul, Circle.coe_mul, ContinuousMap.coe_mk, smul_eq_mul]
    ring
  have e : ((toCircle (-n • x) * f (toCircle x) : Circle) : ℂ) = (1 : Circle) := (mul_right_cancel₀ hn ((one_mul _).trans e)).symm
  rw [Circle.coe_inj, toCircle_zsmul, zpow_neg, inv_mul_eq_one] at e
  exact e.symm

theorem Types.exists_type (f : ℂˣ →* Circle) (c : Continuous f) (p : ∀ t : ℂˣ, (t : ℂ) = ‖(t : ℂ)‖ → f t = 1) : ∃ h : ℤ, ∀ t : ℂˣ, (f t : ℂ) = ((t : ℂ) / ‖(t : ℂ)‖) ^ h := by
  obtain ⟨h, e⟩ := Types.power (f.comp Circle.toUnits) (c.comp (Units.continuous_iff.2 ⟨continuous_subtype_val, continuous_subtype_val.inv₀ Circle.coe_ne_zero⟩))
  refine ⟨h, fun t => ?_⟩
  have o : ((‖(t : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by simp
  let z : Circle := ⟨(t : ℂ) / ‖(t : ℂ)‖, by simp [Submonoid.unitSphere]⟩
  have d : t = Circle.toUnits z * Units.mk0 _ o := Units.ext (div_mul_cancel₀ _ o).symm
  have : f t = z ^ h := by rw [← e, congrArg f d, map_mul, p (Units.mk0 _ o) (by simp), mul_one]; rfl
  rw [this]
  exact (congrArg Units.val (map_zpow Circle.toUnits z h)).trans (Units.val_zpow_eq_zpow_val _ _)

theorem Types.even {a b : ℤ} (e : ((((-1 : ℂˣ) : ℂ)) / ‖((-1 : ℂˣ) : ℂ)‖) ^ a = ((((-1 : ℂˣ) : ℂ)) / ‖((-1 : ℂˣ) : ℂ)‖) ^ b) : Even (a - b) := by
  by_contra o
  have m := (Int.not_even_iff_odd.1 o).neg_one_zpow (α := ℂ)
  have e : (-1 : ℂ) ^ a = (-1) ^ b := by simpa using e
  rw [zpow_sub₀ (by norm_num), e, div_self (zpow_ne_zero _ (by norm_num))] at m
  norm_num at m

end MainClauses.ArithmeticGeometry.Name
