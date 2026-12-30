import Gln.GaussianModel.Foundations.Motives.Conductors.FunctionalEquationRigidity

noncomputable section
namespace QuaternionForms.Cone
open Complex Set MeasureTheory GaussianFoundations Zeros LFun Statement
variable {a b : ℝ → ℂ} {f g : ℂ → ℂ} {κ : ℂ}

structure Arch (a : ℝ → ℂ) (f : ℂ → ℂ) : Prop where
  measurable : Measurable a
  bound : ∃ d, ∀ ξ, ‖a ξ‖ ≤ d
  eq : ∃ B A, ∀ s, 0 < s.re → f s = exp (arch k0 a s + (B * s + A))

namespace Arch

theorem one : Arch 0 1 := ⟨measurable_const, ⟨0, by simp⟩, 0, 0, by simp [arch]⟩

theorem mul : Arch a f → Arch b g → Arch (a + b) (f * g) := fun ⟨m, ⟨d, l⟩, B, A, e⟩ ⟨m', ⟨d', l'⟩, B', A', e'⟩ =>
  ⟨m.add m', ⟨d + d', fun ξ => norm_add_le_of_le (l ξ) (l' ξ)⟩, B + B', A + A', fun s p => by
    simp only [Pi.mul_apply, e s p, e' s p, ← exp_add, arch, Pi.add_apply, add_mul,
      integral_add (dom_k0.integrable_mul m l p) (dom_k0.integrable_mul m' l' p)]; ring_nf⟩

theorem inv : Arch a f → Arch (-a) f⁻¹ := fun ⟨m, ⟨d, l⟩, B, A, e⟩ =>
  ⟨m.neg, ⟨d, by simpa⟩, -B, -A, fun s p => by simp [e s p, ← exp_neg, arch, integral_neg]; ring_nf⟩

theorem gammaℝ (h : 0 ≤ κ.re) : Arch (decay κ) fun s => Gammaℝ (s + κ) := by
  obtain ⟨B, e⟩ := factorAtInfinity_exp h
  have n := Gamma_ne_zero_of_re_pos (s := (1 + κ) / 2) (by simp; linarith)
  refine ⟨measurable_decay, ⟨1, norm_decay h⟩, -B - log Real.pi / 2, B - log Real.pi * κ / 2 + log (Gamma ((1 + κ) / 2)), fun s p => ?_⟩
  rw [show arch k0 (decay κ) s = arch k0 (fun ξ => exp (-κ * ξ)) s from setIntegral_congr_fun measurableSet_Ioi fun ξ h => by simp [decay, abs_of_pos h.out]]
  rw [Gammaℝ_def, cpow_def_of_ne_zero (by simp), show log Real.pi * (-(s + κ) / 2) = (s - 1) * B + (-B - log Real.pi / 2) * s + (B - log Real.pi * κ / 2) by ring]
  simp only [exp_add, ← factorAtInfinity_eq, e s p, exp_log n]; field_simp

theorem gammaℂ (h : 0 ≤ κ.re) : Arch (decay κ + decay (κ + 1)) fun s => Gammaℂ (s + κ) := by
  simpa [Pi.mul_def, ← add_assoc, Gammaℝ_mul_Gammaℝ_add_one] using (gammaℝ h).mul (gammaℝ (κ := κ + 1) (by simp; linarith))

theorem ne_zero (h : Arch a f) {s} (p : 0 < s.re) : f s ≠ 0 := by obtain ⟨B, A, e⟩ := h.eq; simp [e s p]

theorem differentiableOn (h : Arch a f) : DifferentiableOn ℂ f {s | 0 < s.re} := by
  obtain ⟨m, ⟨d, l⟩, B, A, e⟩ := h
  have : DifferentiableOn ℂ (arch k0 a) {s | 0 < s.re} := fun s p => (hasDerivAt_archimedean_k0 m l p).differentiableAt.differentiableWithinAt
  exact .congr (by fun_prop) e

end Arch
end QuaternionForms.Cone
