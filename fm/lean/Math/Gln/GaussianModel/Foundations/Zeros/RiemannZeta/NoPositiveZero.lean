import Mathlib

noncomputable section
namespace GaussianFoundations.Zeros.Zeta
open Filter Topology Set
variable {F F' : ℂ → ℂ} {σ₀ σ₁ : ℝ}

theorem eqOn_of_real (hF : AnalyticOnNhd ℂ F {s | σ₀ < s.re}) (hF' : AnalyticOnNhd ℂ F' {s | σ₀ < s.re})
    (h : ∀ σ : ℝ, σ₁ < σ → F σ = F' σ) : EqOn F F' {s | σ₀ < s.re} := by
  obtain ⟨x, hx⟩ := exists_gt (max σ₀ σ₁)
  rw [max_lt_iff] at hx
  refine hF.eqOn_of_preconnected_of_frequently_eq hF' (convex_halfSpace_re_gt σ₀).isPreconnected
    (z₀ := (x : ℂ)) hx.1 ?_
  have : Tendsto Complex.ofReal (𝓝[>] x) (𝓝[≠] x) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun y hy => by simpa using ne_of_gt hy
  refine this.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with y hy using h y (hx.2.trans hy)

theorem norm_cpow_sub_le {s : ℂ} {a : ℝ} (hs : 0 < s.re) (ha : 0 < a) :
    ‖(a : ℂ) ^ (-s) - (↑(a + 1) : ℂ) ^ (-s)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
  have s0 : -s ≠ 0 := neg_ne_zero.2 (Complex.ne_zero_of_re_pos hs)
  rw [norm_sub_rev]
  refine (norm_image_sub_le_of_norm_deriv_le_segment' (f := fun x : ℝ => (x : ℂ) ^ (-s)) (a := a) (b := a + 1)
    (C := ‖s‖ * a ^ (-s.re - 1))
    (fun x hx => (hasDerivAt_ofReal_cpow_const (ha.trans_le hx.1).ne' s0).hasDerivWithinAt) (fun x hx => ?_)
    (a + 1) (by simp)).trans (by simp)
  rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (ha.trans_le hx.1)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hx.1 (by simp; linarith)) (norm_nonneg _)

def etaTerm (n : ℕ) (s : ℂ) : ℂ := (↑(2 * n + 1 : ℝ) : ℂ) ^ (-s) - (↑(2 * n + 1 + 1 : ℝ) : ℂ) ^ (-s)

theorem exists_eta_bound {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ s ∈ {s : ℂ | δ < s.re ∧ ‖s‖ < R}, ‖etaTerm n s‖ ≤ u n := by
  refine ⟨fun n => R * (↑(n + 1) : ℝ) ^ (-δ - 1),
    ((summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith))).mul_left R, fun n s ⟨h, h'⟩ => ?_⟩
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  refine (norm_cpow_sub_le (hδ.trans h) (by positivity)).trans
    (mul_le_mul h'.le ?_ (by positivity) ((norm_nonneg _).trans h'.le))
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith))

theorem hasSum_eta {s : ℂ} (hs : 1 < s.re) : HasSum (etaTerm · s) ((1 - 2 * 2 ^ (-s)) * riemannZeta s) := by
  let f (n : ℕ) : ℂ := (n + 1) ^ (-s)
  have hf : Summable f := by
    simpa [f, Complex.cpow_neg] using (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 hs)
  have hz : HasSum f (riemannZeta s) := by
    simpa [zeta_eq_tsum_one_div_nat_add_one_cpow hs, f, Complex.cpow_neg] using hf.hasSum
  have ho : HasSum (fun n => f (2 * n + 1)) (2 ^ (-s) * riemannZeta s) := (hz.mul_left _).congr_fun fun n => by
    have := Complex.natCast_mul_natCast_cpow 2 (n + 1) (-s)
    push_cast at this
    simp only [f, ← this]; congr 1; push_cast; ring
  obtain ⟨e, he⟩ : Summable fun n => f (2 * n) := hf.comp_injective (mul_right_injective₀ two_ne_zero)
  rw [show (1 - 2 * 2 ^ (-s)) * riemannZeta s = e - 2 ^ (-s) * riemannZeta s by
    linear_combination hz.unique (he.even_add_odd ho)]
  exact (he.sub ho).congr_fun fun n => by simp [f, etaTerm]

theorem zeta₁_ne_zero {σ : ℝ} (hσ : 0 < σ) : riemannZeta₁ σ ≠ 0 := by
  have ha : AnalyticOnNhd ℂ (fun s => ∑' n, etaTerm n s) {s | 0 < s.re} := fun s hs => by
    obtain ⟨u, hu, h⟩ := exists_eta_bound (half_pos hs) (‖s‖ + 1)
    have ho : IsOpen {z : ℂ | s.re / 2 < z.re ∧ ‖z‖ < ‖s‖ + 1} :=
      (isOpen_lt continuous_const Complex.continuous_re).and (isOpen_lt continuous_norm continuous_const)
    have d {a : ℝ} (h : 0 < a) : Differentiable ℂ fun s : ℂ => (a : ℂ) ^ (-s) :=
      differentiable_neg.const_cpow (.inl (by simpa using h.ne'))
    exact (Complex.differentiableOn_tsum_of_summable_norm (F := etaTerm) hu
      (fun n => ((d (by positivity)).sub (d (by positivity))).differentiableOn) ho h).analyticAt
      (ho.mem_nhds ⟨half_lt_self hs, lt_add_one _⟩)
  have hd : Differentiable ℂ fun s : ℂ => (1 - 2 * 2 ^ (-s)) * riemannZeta₁ s :=
    (((differentiable_neg.const_cpow (.inl two_ne_zero)).const_mul 2).const_sub 1).mul differentiable_riemannZeta₁
  have e := eqOn_of_real (F := fun s => (s - 1) * ∑' n, etaTerm n s) (σ₁ := 1)
    (fun s hs => (analyticAt_id.sub analyticAt_const).mul (ha s hs)) (fun s _ => hd.analyticAt s) (fun x hx => by
      have x1 : (x : ℂ) ≠ 1 := by simpa using hx.ne'
      have := sub_ne_zero.2 x1
      rw [(hasSum_eta (s := x) hx).tsum_eq, riemannZeta_eq_inv_sub_mul x1]; field_simp) (x := σ) hσ
  intro h0
  simp only [h0, mul_zero, mul_eq_zero, sub_eq_zero] at e
  obtain e | e := e
  · simp [e] at h0
  obtain ⟨u, hu, h⟩ := exists_eta_bound (half_pos hσ) (‖(σ : ℂ)‖ + 1)
  have hs := Complex.hasSum_re (hu.of_norm_bounded fun n => h n σ ⟨half_lt_self hσ, lt_add_one _⟩).hasSum
  have pos (n) : 0 < (etaTerm n σ).re := by
    rw [etaTerm, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_cpow (by positivity)]
    exact sub_pos.2 (Real.rpow_lt_rpow_of_neg (by positivity) (lt_add_one _) (neg_lt_zero.2 hσ))
  exact (pos 0).not_ge (by simpa [e] using le_hasSum hs 0 fun n _ => (pos n).le)

theorem zeta_ne_zero {σ : ℝ} (hσ : 0 < σ) : riemannZeta σ ≠ 0 := by
  by_cases h : (σ : ℂ) = 1
  · exact h ▸ riemannZeta_one_ne_zero
  · rw [riemannZeta_eq_inv_sub_mul h]; exact mul_ne_zero (inv_ne_zero (sub_ne_zero.2 h)) (zeta₁_ne_zero hσ)

end GaussianFoundations.Zeros.Zeta
