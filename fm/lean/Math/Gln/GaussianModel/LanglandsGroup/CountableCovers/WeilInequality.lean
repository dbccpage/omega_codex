import Gln.GaussianModel.Foundations.Zeros.CrossingMeasure

namespace LanglandsGroupTheory.Countable
open GaussianFoundations GaussianFoundations.Zeros MeasureTheory Set

variable {Z : Flow} {𝓔 : Energy Z} {κ : Measure Z} {α ψ : Z → ℝ} {u : Z} {t : ℝ}

theorem integral_correlation_le₂ (k : 𝓔.Crosses κ) (a : 𝓔.Tame α) (b : 𝓔.Tame ψ) (d : Disjoint (tsupport α) (tsupport (shift u ψ))) (p : 0 < t) :
    ∫ z, corr α (shift u ψ) z ∂κ ≤ Z.exp u * mass α * comass ψ + comass α * mass ψ + (𝓔.E α / t + t * Z.exp u * 𝓔.E ψ) := by
  have c := (b.shift u).smul p.le
  have e := k.len .zero a c (d.mono_right (tsupport_smul_subset_right (fun _ => t) _))
  have n := 𝓔.nonneg (a.add c).1
  have h : ∫ z, (∫ σ, Z.exp σ * α σ * (t • shift u ψ) (σ * z)) ∂κ = t * ∫ z, corr α (shift u ψ) z ∂κ := by
    simp only [corr, ← integral_const_mul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ t]
  simp only [Energy.len, zero_add, 𝓔.energy_zero, mass_smul, comass_smul, mass_shift, comass_shift, (𝓔.smul (b.shift u).1 p.le).2,
    (𝓔.shift u b.1).2, h] at e
  refine le_of_mul_le_mul_left ?_ p
  have := mul_div_cancel₀ (𝓔.E α) p.ne'
  linarith

theorem weil (k : 𝓔.Crosses κ) (a : 𝓔.Tame α) (b : 𝓔.Tame ψ) (d : Disjoint (tsupport α) (tsupport (shift u ψ))) (p : 0 < t) {T : Set Z}
    (h : ∀ θ ∈ T, ∀ σ, α σ ≠ 0 → 1 ≤ ψ (σ * θ * u⁻¹)) :
    comass α * κ.real T ≤ Z.exp u * mass α * comass ψ + comass α * mass ψ + (𝓔.E α / t + t * Z.exp u * 𝓔.E ψ) := by
  have w := a.self.within_compl_one_corr_of_disjoint (b.shift u).self d
  have i := k.radon.integrable w
  refine le_trans ?_ (integral_correlation_le₂ k a b d p)
  obtain z | q := (comass_nonneg a.nonneg).eq_or_lt
  · rw [← z, zero_mul]; exact integral_nonneg w.nonneg
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono (fun θ m => ?_) (i.measure_ge_lt_top q).ne) q.le)
    (mul_meas_ge_le_integral_of_nonneg (.of_forall w.nonneg) i _)
  have := a.2; have := (b.shift u).2
  refine integral_mono a.integrable_exp (Continuous.integrable_of_hasCompactSupport (by fun_prop) a.compact.mul_left.mul_right) fun σ => ?_
  by_cases z : α σ = 0
  · simp [z]
  · exact le_mul_of_one_le_right (mul_nonneg (Z.exp_pos σ).le (a.nonneg σ)) (h θ m σ z)

end LanglandsGroupTheory.Countable
