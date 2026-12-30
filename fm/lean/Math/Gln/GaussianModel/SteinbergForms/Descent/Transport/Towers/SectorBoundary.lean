import Mathlib.Analysis.Real.Pi.Bounds
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.StabilityConditions.CutAdditivity

noncomputable section

namespace SteinbergForms.Descent.Transport
open SteinbergRankThree.Picard.Slices Triangles Real Set Filter MeasureTheory

variable {C : Type*} [Triangles C] (σ : Angles C) (ψ : ℝ) (E : C) {r : ℝ}

theorem exists_gap.{u} {η : ℝ} (p : 0 < η) :
    ∃ K > 0, ∀ {C : Type u} [Triangles C] (σ : Angles C) (θ E), σ.mass E ≤ K * (σ.above θ E + σ.below (θ + η) E) := by
  wlog l : η ≤ 1 generalizing η
  · obtain ⟨K, k, H⟩ := this one_pos le_rfl
    exact ⟨K, k, fun σ θ E => by grw [H σ θ E]; gcongr; exact σ.below_mono E (by linarith)⟩
  have three := pi_gt_three
  have m : η / 3 ∈ Icc 0 (π / 2) := ⟨by positivity, by linarith⟩
  have s : 0 < 2 * sin (η / 3) := lt_of_lt_of_le (by positivity) (Angles.le_two_mul_sin ⟨by positivity, by linarith⟩)
  refine ⟨1 + |tan ((π - η / 3) / 2)| / (2 * sin (η / 3)), by positivity, fun σ θ E => ?_⟩
  have a := σ.above_add_below (θ + 2 * η / 3 - π) E
  have b := σ.above_le_tan E (θ := θ + 2 * η / 3 - π) (t := θ + η / 3) (by linarith) (by linarith)
  have c := (le_div_iff₀' s).2 (σ.h_le_above E m (θ := θ) le_rfl)
  have d := (le_div_iff₀' s).2 (σ.h_le_below E m (θ := θ + η) (t := θ + 2 * η / 3 - π) (by linarith))
  rw [show θ + η / 3 - (θ + 2 * η / 3 - π) = π - η / 3 by ring] at b
  have e := mul_le_mul (le_abs_self (tan ((π - η / 3) / 2))) (add_le_add d c) (add_nonneg (σ.h_nonneg ..) (σ.h_nonneg ..)) (abs_nonneg _)
  have f : σ.above _ E ≤ σ.above _ E := σ.above_anti E (show θ ≤ θ + η / 3 by linarith)
  have g : σ.below _ E ≤ σ.below _ E := σ.below_mono E (show θ + 2 * η / 3 - π + π ≤ θ + η by linarith)
  linear_combination -a + b + e + f + g + σ.mass_nonneg E

theorem exists_sector.{u} {w : ℝ} (l : w < π) : ∃ c > 0, ∃ K > 0, ∀ {C : Type u} [Triangles C] (σ : Angles C) (ψ E),
    σ.mass E ≤ c * σ.lin (ψ + w / 2 + π / 2) E + K * (σ.above (ψ + w) E + σ.below ψ E) := by
  obtain ⟨c, p, M, q, H⟩ := Angles.exists_mass_le_lin.{u} (w := w / 2) (by linarith)
  refine ⟨c⁻¹, by positivity, M / c, by positivity, fun σ ψ E => ?_⟩
  have := (le_div_iff₀' p).2 (H σ (ψ + w / 2) E)
  rw [add_sub_cancel_right, add_assoc ψ _ (w / 2), add_halves] at this
  linear_combination this

theorem below_le_lin (m : r ∈ Ioc 0 1) : σ.below ψ E ≤ σ.lin ψ E + 8 * r * σ.mass E + σ.above ψ E / r + 4 * σ.below (ψ - 1) E := by
  have three := pi_gt_three
  have a := σ.above_add_below (ψ - π) E
  have b := σ.above_add_below (ψ - π - π / 2) E
  have c := σ.above_le_tan E (θ := ψ - π - π / 2) (t := ψ - π) (by linarith) (by linarith)
  rw [show (ψ - π - (ψ - π - π / 2)) / 2 = π / 4 by ring, tan_pi_div_four] at c
  have d := σ.h_le_below E (η := 1 / 2) (θ := ψ - 1) (t := ψ - π - π / 2) ⟨by positivity, by linarith⟩ (by linarith)
  have e := σ.abs_χ_le_below E (η := 1) (θ := ψ - 1) (t := ψ - π) ⟨by positivity, by linarith⟩ (by linarith)
  have n := σ.h_nonneg (ψ - π - π / 2) E
  grw [← Angles.le_two_mul_sin (by norm_num)] at d e
  have f : σ.h (ψ - π) E = σ.χ (ψ - π) E + σ.χ ψ E := by simp [Angles.h]
  have g : σ.below _ E ≤ σ.below _ E := σ.below_mono E (show ψ - π - π / 2 + π ≤ ψ - 1 by linarith)
  rw [sub_add_cancel] at a
  linarith [le_abs_self (σ.χ (ψ - π) E), le_of_abs_le (σ.abs_χ_sub_le_add E m (θ := ψ) (t := ψ) (by linarith [m.1]))]

theorem lin_le_wide (m : r ∈ Ioc 0 1) : σ.lin ψ E ≤ 12 * r * σ.mass E + σ.above ψ E / r + σ.below ψ E / r := by
  linarith [neg_le_of_abs_le (σ.abs_χ_sub_le_add E m (θ := ψ) (t := ψ) (by linarith [m.1])),
    le_of_abs_le (σ.abs_χ_le_add E m (θ := ψ) (t := ψ) (by linarith [m.1]))]

def Scaled {C' : Type*} [Triangles C'] (τ : Angles C') (E' : C') (r : ℝ) (σ : Angles C) (E : C) : Prop := ∀ θ, τ.χ θ E' = r * σ.χ θ E

namespace Scaled
variable {σ E} {C' : Type*} [Triangles C'] {τ : Angles C'} {E' : C'} (s : Scaled τ E' r σ E) (θ : ℝ)
include s

theorem h : τ.h θ E' = r * σ.h θ E := by simp only [Angles.h, s _, mul_add]
theorem above : τ.above θ E' = r * σ.above θ E := by simp only [Angles.above, s.h, integral_const_mul]
theorem below : τ.below θ E' = r * σ.below θ E := by simp only [Angles.below, s.h, integral_const_mul]
theorem mass : τ.mass E' = r * σ.mass E := by simp only [Angles.mass, s.h, integral_const_mul, mul_div_assoc]

theorem lin : τ.lin θ E' = r * σ.lin θ E := by
  refine Angles.induction_down (p := fun θ => τ.lin θ E' = r * σ.lin θ E) ?_ (fun t => by simp [Angles.lin_add_pi]) θ
  filter_upwards [σ.χ_atTop E, τ.χ_atTop E'] with t a b
  simpa only [a, b, Angles.lin] using s t

end Scaled
end SteinbergForms.Descent.Transport
