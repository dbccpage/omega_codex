import Gln.GaussianModel.RankTwo.Automorphic.AdjointSquare.Continuation
import Gln.GaussianModel.RankTwo.Automorphic.AdjointSquare.ConvexityBound
import Gln.GaussianModel.Foundations.RiemannHypothesisAndCodes

noncomputable section
namespace Automorphic.Adjoint
open NumberField Set Filter MeasureTheory Complex

namespace Continuation
variable {F : Type} [Field F] [NumberField F] {a : Ideal (𝓞 F) → ℂ} {j : ℕ} (C : Continuation a j) {ψ : Hecke F} {s : ℂ} {ε : ℝ}

open Classical in
def Λ (ψ : Hecke F) (s : ℂ) : ℂ := if h : Known.IsPrimitive ψ then (s - drift ψ * I) ^ (j + 1) * C.M ⟨ψ, h⟩ s else 0

theorem Λ_def (h : Known.IsPrimitive ψ) : C.Λ ψ = fun s => (s - drift ψ * I) ^ (j + 1) * C.M ⟨ψ, h⟩ s := by ext; simp [Λ, h]

theorem Λ_eq (h : Known.IsPrimitive ψ) (l : 1 < s.re) : C.Λ ψ s = (s - drift ψ * I - 1) * (s - drift ψ * I - 1 / 2) ^ j * twisted a ψ s := by
  have n : s - drift ψ * I ≠ 0 := ne_zero_of_one_lt_re (by simpa)
  simp only [C.Λ_def h, C.eq _ l, damping, div_pow]
  generalize s - drift ψ * I = u at n
  field_simp; ring

theorem Λ_le (p : 0 < ε) : ∃ K, ∀ ψ, Known.IsPrimitive ψ → ∀ s : ℂ, s.re ∈ Icc ε 2 →
    ‖C.Λ ψ s‖ ≤ K * (1 + |s.im - drift ψ|) ^ (j + 1) * (ψ.𝔪.absNorm * archSize ψ s.im) ^ (3 / 2 * max (1 - s.re) 0 + ε) := by
  obtain ⟨K, _, le⟩ := C.convexity p
  refine ⟨2 ^ (j + 1) * K, fun ψ h s m => ?_⟩
  have : ‖s - drift ψ * I‖ ≤ 2 * (1 + |s.im - drift ψ|) := (norm_le_abs_re_add_abs_im _).trans <| by
    simp [abs_of_pos (p.trans_le m.1)]; linarith [m.2, abs_nonneg (s.im - drift ψ)]
  grw [C.Λ_def h, norm_mul, norm_pow, this, le _ s m.1, conductor_rpow, mul_pow]
  exact le_of_eq (by ring)

theorem Λ_second (p : 0 < ε) : ∃ (K : ℝ) (N : ℕ), ∀ ψ, Known.IsPrimitive ψ → ∀ Z ≥ (ψ.𝔪.absNorm : ℝ) ^ (3 / 2 + ε),
    ∫ t : ℝ in -1..1, ‖C.Λ ψ (1 / 2 + t * I)‖ ^ 2 ≤ K * archSize ψ 0 ^ N *
      (1 + ∫ t : ℝ, ‖∑ 𝔫 ∈ ideals F Z, a 𝔫 * ψ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ (1 / 2 + t * I)‖ ^ 2 * Real.exp (-t ^ 2)) := by
  obtain ⟨K, N, le⟩ := C.second p
  refine ⟨K, (j + 1) * 2 + N, fun ψ h Z l => ?_⟩
  have c := continuous_line (C.slow ⟨ψ, h⟩ one_half_pos).1 le_rfl
  push_cast at c
  refine (intervalIntegral.integral_mono_on (g := fun t => (archSize ψ 0 ^ (j + 1)) ^ 2 * ‖C.M ⟨ψ, h⟩ (1 / 2 + t * I)‖ ^ 2) (by simp) ?_
    (((c.norm.pow 2).const_mul _).intervalIntegrable ..) fun t m => ?_).trans ?_
  · rw [C.Λ_def h]; exact ((Continuous.fun_mul (by fun_prop) c).norm.fun_pow 2).intervalIntegrable ..
  · have : ‖1 / 2 + t * I - drift ψ * I‖ ≤ archSize ψ 0 := by grw [norm_sub_le, norm_add_le, ← drift_le]; simp; linarith [abs_le.2 m]
    grw [C.Λ_def h, norm_mul, norm_pow, this, mul_pow]
  · grw [intervalIntegral.integral_const_mul, le ⟨ψ, h⟩ Z l]; exact le_of_eq (by ring)

end Continuation

instance [HasUnitarity] [HasSaving] [HasQuartic] [HasNoPoles] : HasCubic where
  out f := by
    filter_upwards [HasNoPoles.out f, eventually_outside (eventually_not_dvd f.level_ne_bot)] with S none h
    obtain ⟨Q⟩ := HasQuartic.out f h
    obtain ⟨C, pole⟩ := exists_continuation (j := 2) Q h GaussianFoundations.Main.hecke none
    exact ⟨{
      Λ := C.Λ
      holomorphic h := C.Λ_def h ▸ .fun_mul (by fun_prop) (C.holomorphic _)
      eq h l := C.Λ_eq h l
      quadratic h n := Q.quadratic _ (pole ⟨_, h⟩ _ (by simp) fun z => n (by simp [C.Λ_def h, z]))
      convexity _ := C.Λ_le
      second _ := C.Λ_second }⟩

end Automorphic.Adjoint
