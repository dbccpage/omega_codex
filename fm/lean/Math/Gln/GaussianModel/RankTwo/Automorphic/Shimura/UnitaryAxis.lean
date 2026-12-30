import Gln.GaussianModel.RankTwo.Automorphic.Shimura.CuspBound
import Gln.GaussianModel.RankTwo.Automorphic.Shimura.CuspShells

noncomputable section
namespace Automorphic.Shimura
open NumberField Topology GaussianFoundations.Ideles RankTwoForms.Statement Tate ComplexConjugate
open MeasureTheory hiding integral
open mixedEmbedding (mixedSpace)
open scoped Classical ContDiff Matrix
variable {F : Type} [Field F] [NumberField F] {v : Place F} {X : Tensor F}

theorem Fit.order (h : Fit v X) {a : Class F → ℂ} (ma : Measurable a) (ea : ∀ t : Idele F, X.const t = a t) (z : ∃ T, ∀ c, pos c < T → a c = 0)
    (χ : Class F →ₜ* Circle) {D : ℂ → ℂ} (m : MeromorphicOn D {s | 1 / 2 ≤ s.re}) {σ : ℝ}
    (i : ∀ s : ℂ, σ < s.re → Integrable fun c => a c * χ c * Complex.exp ((1 - s) * pos c))
    (e : ∀ s : ℂ, σ < s.re → D s = ∫ c, a c * χ c * Complex.exp ((1 - s) * pos c)) {s : ℂ} (r : s.re = 1 / 2) :
    (-1 : ℤ) ≤ meromorphicOrderAt D s ∧ ((χ (primeClass v) : ℂ) ^ 2 ≠ (pnorm v : ℂ) ^ (2 * s - 1) → 0 ≤ meromorphicOrderAt D s) := by
  obtain ⟨T, z⟩ := z
  obtain ⟨G, w, l⟩ := h.exists_lintegral_profile_le_quad ea (1 - T)
  obtain ⟨θ, x⟩ := Circle.exp_surjective (χ (primeClass v))
  have p : 0 < Real.log (pnorm v) := Real.log_pos (one_lt_pnorm' v)
  have q := pos_primeClass v
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.2 (one_lt_pnorm v).ne_bot), ← Complex.natCast_log]
  generalize Real.log (pnorm v) = L at p q ⊢
  have n := Complex.ofReal_ne_zero.2 p.ne'
  let g (w : ℂ) := 1 / 2 + (w + θ * .I) / L
  have re (w) : (g w).re = 1 / 2 + w.re / L := by simp [g]
  let κ := BoundedContinuousFunction.ofNormedAddCommGroup (fun y : Class F => ((χ y⁻¹ * .exp (θ * (pos y / L)) : Circle) : ℂ))
    (continuous_subtype_val.comp (by fun_prop)) 1 fun _ => (Circle.norm_coe _).le
  have k (w : ℂ) (y) : profile a y * (κ y * Complex.exp (w * (pos y / L : ℝ))) = a y⁻¹ * χ y⁻¹ * Complex.exp ((1 - g w) * pos y⁻¹) := by
    rw [show (1 - g w) * pos y⁻¹ = -pos y / 2 + θ * (pos y / L) * .I + w * (pos y / L) by simp [g]; ring]
    simp [profile, κ, Complex.exp_add]; ring
  have := w.order (pnorm_pos v) (q ▸ p) (b := profile a) (by unfold profile; fun_prop) (fun y l => by rw [profile, z _ (by simp; linarith), mul_zero]) l κ
    (fun y j => congrArg ((↑) : Circle → ℂ) (by
      rw [pos_mul, pos_pow, q, add_div, mul_div_cancel_right₀ _ p.ne', mul_add, Circle.exp_add, mul_comm θ j, Circle.exp_natCast_mul, x, mul_inv, map_mul,
        mul_mul_mul_comm]; simp; rfl))
    (D := D ∘ g) (σ := (σ - 1 / 2) * L) (fun w l => (m _ (by simpa [re] using div_nonneg l.out p.le)).comp_analyticAt (by fun_prop))
    (fun w l => by
      have : σ < (g w).re := by linarith [re w, (lt_div_iff₀ p).2 l]
      simp only [q, k]
      exact ⟨(i _ this).comp_inv, (e _ this).trans (integral_inv_eq_self ..).symm⟩) (z := L * (s - 1 / 2) - θ * .I) (by simp [r])
  rw [meromorphicOrderAt_comp_of_deriv_ne_zero (by fun_prop) (by simp [g, n]), show g (L * (s - 1 / 2) - θ * .I) = s by simp [g, n]] at this
  refine this.imp_right fun o n => o (mt (fun z => ?_) n)
  obtain ⟨j, z⟩ := Real.sin_eq_zero_iff.1 z
  rw [← x, Circle.coe_exp, ← Complex.exp_nat_mul, eq_comm, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨j, by simp [Complex.ext_iff, r] at z ⊢; linarith⟩

end Automorphic.Shimura
