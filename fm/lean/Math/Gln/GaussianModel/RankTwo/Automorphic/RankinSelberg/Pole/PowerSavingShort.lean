import Gln.GaussianModel.RankTwo.Automorphic.Twists.RieszMeans

noncomputable section
namespace Automorphic.Pole
open Complex Set MeasureTheory GaussianFoundations.HeckeCharacters₂ Twists
open scoped Real Nat
variable {ι : Type}

theorem hasSum_tuples {𝕜 : Type} [RCLike 𝕜] {u : ι → 𝕜} {z} (h : HasSum u z) : ∀ n, HasSum (fun g : Fin n → ι => ∏ j, u (g j)) (z ^ n)
  | 0 => by simp
  | n + 1 => by
    have k := hasSum_tuples h n
    have s := summable_mul_of_summable_norm (f := u) (g := fun g : Fin n → ι => ∏ j, u (g j)) h.summable.norm k.summable.norm
    have m := h.mul k s
    rw [← (Fin.consEquiv fun _ => ι).hasSum_iff, pow_succ']
    exact m.congr_fun fun _ => by simp [Fin.prod_univ_succ]

theorem hasSum_exp {u : ι → ℂ} {z} (h : HasSum u z) : HasSum (fun g : Σ n, Fin n → ι => (∏ j, u (g.2 j)) / g.1 !) (exp z) := by
  refine .sigma_of_hasSum (exp_eq_exp_ℂ ▸ NormedSpace.expSeries_div_hasSum_exp z) (fun n => ?_) (.of_norm ?_)
  · dsimp only; exact ((hasSum_tuples h n).div_const (n ! : ℂ) :)
  have k (n) := (hasSum_tuples h.summable.norm.hasSum n).div_const (n ! : ℝ)
  rw [summable_sigma_of_nonneg fun _ => norm_nonneg _]
  simp only [norm_div, norm_prod, norm_natCast, (k _).tsum_eq]
  exact ⟨fun n => (k n).summable, Real.summable_pow_div_factorial _⟩

theorem vert_scale {T : ℝ} (p : 0 < T) (f : ℂ → ℂ) (y) : vert f 1 y = T * vert (fun s => f (T * s)) T⁻¹ (T * y) := by
  have n : (T : ℂ) ≠ 0 := mod_cast p.ne'
  rw [vert, vert, ← mul_div_assoc, ← real_smul, ← abs_of_pos p, ← Measure.integral_comp_inv_mul_left, abs_of_pos p]
  congr! 5 <;> push_cast <;> field_simp

theorem exists_saving [Countable ι] {a x : ι → ℝ} {H : ℂ → ℂ} (p : ∀ i, 0 ≤ a i) (slow : Slow H (-(1 / 16)) 1)
    (h : ∀ w : ℂ, w.re = 1 → HasSum (fun i => a i * exp (-w * x i)) (H w * riesz w)) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∃ C, ∀ i, 0 ≤ x i → rexp (δ * x i) * a i ≤ C := by
  obtain ⟨d, M, _, k, b⟩ := slow
  obtain ⟨A, _, e⟩ := lap_le bump_smooth bump_compact k
  obtain ⟨C, _, c⟩ := riesz_residue
  have D := differentiable_lap (fast bump_smooth.continuous bump_compact)
  refine ⟨(16 * k + 1)⁻¹, ⟨by positivity, inv_le_one_of_one_le₀ (by simp)⟩, (‖H 0 * lap (bump ·) 0‖ + C * (M * A)) / bump 0, fun i z => ?_⟩
  set T := rexp ((16 * k + 1 : ℝ)⁻¹ * x i)
  have one : 1 ≤ T := Real.one_le_exp (by positivity)
  have small : T ^ k * rexp (-(1 / 16) * x i) ≤ 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_one_iff]; field_simp; linarith
  clear_value T
  have pos := one_pos.trans_le one
  specialize c (fun s => H s * lap (bump ·) (s / T)) (M * A * T ^ k) (x i) (by fun_prop) fun s m => by
    have : (1 + |s.im|) / T ≤ 1 + |(s / T).im| := by grw [div_ofReal_im, abs_div, abs_of_pos pos, add_div, div_le_one_of_le₀ one pos.le]
    grw [norm_mul, b s m, e _ (by rw [div_ofReal_re, abs_div, abs_of_pos pos, div_le_one pos]; exact abs_le.2 ⟨by linarith [m.1], m.2.trans one⟩), ← this, ← show 1 ≤ √(1 + |s.im|) by simp, div_pow]
    field_simp; rfl
  have s := hasSum_smear (σ := T⁻¹) (f := fun w => H (T * w) * riesz (T * w)) (c := (a ·)) (x := (T * x ·)) (by linarith [inv_pos.2 pos])
    (inv_le_one_of_one_le₀ one) (fun w r => (h (T * w) (by simp [r, pos.ne'])).congr_fun fun _ => by push_cast; ring_nf) (T * x i)
  have low := (le_hasSum (hasSum_re s) i fun j _ => by rw [re_mul_ofReal]; exact mul_nonneg (p j) (expNegInvGlue.nonneg _)).trans (re_le_norm _)
  rw [sub_self, re_mul_ofReal, ofReal_re] at low
  have r : ‖vert riesz 1 (x i)‖ ≤ 1 := by rw [vert_riesz, Complex.norm_of_nonneg (by simp)]; simp [Real.exp_nonneg]
  grw [← norm_sub_norm_le, norm_mul, r, mul_assoc (M * A), small, vert_scale pos, norm_mul, Complex.norm_of_nonneg pos.le] at c
  simp only [zero_div, mul_one, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 pos.ne'), mul_right_comm _ (lap _ _)] at c
  grw [le_div_iff₀ (c := bump 0) (expNegInvGlue.pos_of_pos (by simp)), mul_assoc, low]
  exact sub_le_iff_le_add'.1 c

theorem exists_saving_exp [Countable ι] {a x : ι → ℝ} {H : ℂ → ℂ} (p : ∀ i, 0 ≤ a i) (slow : Slow H (-(1 / 16)) 1)
    (h : ∀ w : ℂ, w.re = 1 → ∃ z, HasSum (fun i => a i * exp (-w * x i)) z ∧ exp z = H w * riesz w) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∃ C, ∀ i, 0 ≤ x i → rexp (δ * x i) * a i ≤ C := by
  obtain ⟨δ, m, C, k⟩ := exists_saving (ι := Σ n, Fin n → ι) (a := fun g => (∏ j, a (g.2 j)) / g.1 !) (x := fun g => ∑ j, x (g.2 j))
    (fun _ => div_nonneg (Finset.prod_nonneg fun _ _ => p _) (by positivity)) slow fun w r => have ⟨z, s, e⟩ := h w r
      e ▸ (hasSum_exp s).congr_fun fun g => by push_cast; rw [Finset.mul_sum, exp_sum, Finset.prod_mul_distrib]; ring
  exact ⟨δ, m, C, fun i => by simpa using k ⟨1, fun _ => i⟩⟩

end Automorphic.Pole
