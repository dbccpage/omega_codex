import Gln.GaussianModel.Foundations.Hecke.LFunctions.VerticalIntegrals

noncomputable section
namespace Automorphic.Twists
open Complex Set MeasureTheory GaussianFoundations.HeckeCharacters₂
open scoped Real ContDiff

variable {f G : ℂ → ℂ} {σ : ℝ} {φ : ℝ → ℂ}

theorem hasSum_line {ι} [Countable ι] {c : ι → ℂ} {l : ι → ℝ} (h : ∀ w : ℂ, w.re = σ → HasSum (fun n => c n * exp (-w * l n)) (G w))
    (i : Integrable fun t : ℝ => f (σ + t * I)) (y) : HasSum (fun n => c n * vert f σ (y - l n)) (vert (fun s => G s * f s) σ y) := by
  have e (n) (s : ℂ) : c n * (exp (s * (y - l n : ℝ)) * f s) = c n * exp (-s * l n) * (exp (s * y) * f s) := by
    rw [ofReal_sub, mul_sub, exp_sub, neg_mul, exp_neg]; ring
  have := hasSum_integral_of_summable_integral_norm (fun n => (integrable_vert i (y - l n)).const_mul (c n))
    (((h σ rfl).summable.norm.mul_right (∫ t : ℝ, ‖exp ((σ + t * I) * y) * f (σ + t * I)‖)).congr fun n => by
      simp only [e, ← integral_const_mul]; simp [norm_exp])
  simp only [integral_const_mul] at this
  simpa only [vert, mul_div_assoc, e, tsum_mul_right, fun t : ℝ => (h (σ + t * I) (by simp)).tsum_eq, mul_left_comm (exp _)] using this.div_const (2 * π)

theorem vert_le {g : ℝ → ℝ} {C} (i : Integrable g) (h : ∀ t : ℝ, ‖f (σ + t * I)‖ ≤ C * g t) (y) : ‖vert f σ y‖ ≤ rexp (σ * y) * (C * ∫ t, g t) := by
  rw [vert, norm_div, ← integral_const_mul, ← integral_const_mul]
  refine (div_le_self (norm_nonneg _) (by simp [abs_of_pos Real.pi_pos]; linarith [Real.two_le_pi])).trans
    (norm_integral_le_of_norm_le ((i.const_mul _).const_mul _) (.of_forall fun t => norm_mul_le_of_le (by simp [norm_exp]) (h t)))

theorem fast (c : Continuous φ) (k : HasCompactSupport φ) : Fast φ := ⟨c, fun A => by
  obtain ⟨C, h⟩ := (k.norm.mul_right (f' := fun x => rexp (A * ‖x‖))).exists_bound_of_continuous (by fun_prop)
  exact ⟨C, fun x => by simpa [Real.exp_neg, le_mul_inv_iff₀, Real.exp_pos] using h x⟩⟩

theorem differentiable_lap (h : Fast φ) : Differentiable ℂ (lap φ) := fun s => by
  have := (h.hasDerivAt (μ := volume) ofRealCLM.toLinearMap univ s).differentiableAt
  rwa [Measure.restrict_univ] at this

theorem lap_le (d : ContDiff ℝ ∞ φ) (c : HasCompactSupport φ) (k : ℕ) : ∃ C ≥ 0, ∀ s : ℂ, |s.re| ≤ 1 → ‖lap φ s‖ ≤ C / (1 + |s.im|) ^ k := by
  induction k generalizing φ with
  | zero =>
    refine ⟨∫ y, ‖rexp |y| * φ y‖, by positivity, fun s l => ?_⟩
    rw [pow_zero, div_one]
    refine norm_integral_le_of_norm_le ((fast d.continuous c).mul (B := 1) (D := 1) (by fun_prop) (by simp)).integrable.norm (.of_forall fun y => ?_)
    have : s.re * y ≤ |y| := by grw [le_abs_self (_ * _), abs_mul, l, one_mul]
    simp [norm_exp]; gcongr
  | succ k ih =>
    obtain ⟨d₀, d₁⟩ := contDiff_infty_iff_deriv.1 d
    obtain ⟨A, _, a⟩ := ih d c
    obtain ⟨B, _, b⟩ := ih d₁ c.deriv
    refine ⟨A + B, by positivity, fun s l => ?_⟩
    have i := ((fast d.continuous c).exp_mul' s).integrable (μ := volume)
    have j := ((fast d₁.continuous c.deriv).exp_mul' s).integrable (μ := volume)
    have e := integral_eq_zero_of_hasDerivAt_of_integrable (fun y => (((hasDerivAt_id' y).ofReal_comp.const_mul s).cexp.fun_mul
      (d₀ y).hasDerivAt).congr_deriv (by simp; ring)) (j.add (i.const_mul s)) i
    rw [integral_add' j (i.const_mul s), integral_const_mul, add_eq_zero_iff_eq_neg] at e
    have := b s l
    grw [show lap (deriv φ) s = -(s * lap φ s) from e, norm_neg, norm_mul, ← abs_im_le_norm s] at this
    rw [pow_succ, ← div_div, le_div_iff₀ (by positivity)]
    linear_combination this + a s l

def riesz (s : ℂ) : ℂ := ((s - 0) * (s - -1))⁻¹

theorem integrable_riesz : Integrable fun t : ℝ => riesz ((1 : ℝ) + t * I) := (thin_poles (by simp) (by simp)).integrable (left_mem_Icc.2 le_rfl)

theorem vert_riesz (y) : vert riesz 1 y = (1 - rexp (-max y 0) : ℝ) := by
  unfold riesz
  simpa using vert_poles (u := 0) (v := -1) (σ := 1) (by simp) (by simp) y

theorem riesz_residue : ∃ C ≥ 0, ∀ (G : ℂ → ℂ) (M y : ℝ), DifferentiableOn ℂ G (re ⁻¹' Icc (-(1 / 16)) 1) →
    (∀ s : ℂ, s.re ∈ Icc (-(1 / 16)) 1 → ‖G s‖ ≤ M * √(1 + |s.im|)) →
    ‖vert (fun s => G s * riesz s) 1 y - G 0 * vert riesz 1 y‖ ≤ C * (M * rexp (-(1 / 16) * y)) := by
  refine ⟨2 * 17 ^ 2 * ∫ t : ℝ, (1 + ‖t‖) ^ (-(3 / 2) : ℝ), by positivity, fun G M y d h => ?_⟩
  let F (s) := dslope G 0 s / (s + 1)
  have o : ‖G 0‖ ≤ M := by simpa using h 0
  have p := (norm_nonneg _).trans o
  have ne {s : ℂ} (m : -(1 / 16) ≤ s.re) : s + 1 ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
  have e {s : ℂ} (m : -(1 / 16) ≤ s.re) : F s * ((s - 0) * (s - -1)) = G s - G 0 := by
    rw [← sub_smul_dslope, sub_neg_eq_add, mul_left_comm, div_mul_cancel₀ _ (ne m)]; rfl
  have le (s : ℂ) (m : s.re ∈ Icc (-(1 / 16)) 1) : ‖F s * ((s - 0) * (s - -1))‖ ≤ 2 * M * √(1 + |s.im|) := by
    grw [e m.1, norm_sub_le, h s m, o]
    nlinarith [show 1 ≤ √(1 + |s.im|) by simp]
  have T : Thin F (-(1 / 16)) 1 := .of_sq (((differentiableOn_dslope (continuous_re.tendsto 0 (Icc_mem_nhds (by simp) (by simp)))).2 d).div
    (by fun_prop) fun s m => ne m.1) _ _ le
  rw [vert_congr (g := fun s => F s + G 0 * riesz s) fun s r => ?_, vert_add (T.integrable (by norm_num)) (integrable_riesz.const_mul _), vert_mul,
    add_sub_cancel_right, ← T.shift (by norm_num)]
  · refine (vert_le (C := 2 * 17 ^ 2 * M) (integrable_one_add_norm (r := 3 / 2) (by norm_num)) (fun t => ?_) y).trans_eq (by ring)
    have low (z : ℂ) (r : 1 / 16 ≤ |z.re|) (i : z.im = t) : (1 + |t|) / 17 ≤ ‖z‖ := by linarith [abs_re_le_norm z, i ▸ abs_im_le_norm z]
    have := le ((-(1 / 16) : ℝ) + t * I) (by norm_num)
    grw [norm_mul, norm_mul, ← low (_ - 0) (by simp) (by simp), ← low (_ - -1) (by norm_num) (by simp)] at this
    rw [show (-(3 / 2) : ℝ) = 1 / 2 - 2 by norm_num, Real.rpow_sub (by positivity), ← Real.sqrt_eq_rpow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    simp at this ⊢
    linarith
  · have m : -(1 / 16) ≤ s.re := by linarith
    rw [← sub_eq_iff_eq_add, ← sub_mul, ← e m, riesz, mul_inv_cancel_right₀]
    simpa using ⟨ne_zero_of_re_pos (by linarith), ne m⟩

end Automorphic.Twists
