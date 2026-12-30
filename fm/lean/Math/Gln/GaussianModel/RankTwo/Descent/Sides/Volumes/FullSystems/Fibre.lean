import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.SlopeBounds

namespace RankTwoForms.Descent.Full
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X V : ∀ n, Sys (Ω n)} {i j : Fin 2} {b c w δ D : ℝ}

theorem stable_yomdin (x : 𝓕.Rational X) (c0 : 0 < c) (full : c * b ≤ 𝓕.hull X (c * b)) (d : 𝓕.deg X j < b) (v : 𝓕.Box V (Pi.single j D)) (D0 : 0 < D) (w0 : 0 ≤ w) :
    (1 + w - w ^ 2) * (D * c) ≤ w * 𝓕.hullOver .univ (X * V) (D * c) + 𝓕.hullOver .univ (X * V) (D * (2 * c)) := by
  have b0 := (deg_nonneg X j).trans_lt d
  have o := x.over.mul v.even.over
  refine ge_of_tendsto (((tendsto_hullOver _ o (by positivity)).const_mul w).add (tendsto_hullOver _ o (by positivity))) ?_
  filter_upwards [eventually_width_le_of_mem _ (sub_pos.2 d)] with T thin
  have p := T.rational.mul x
  have axes : Yomdin.Axes 𝓕 {j} (fun n _ => V n) fun _ _ => D := ⟨fun _ _ _ => D0, fun ε e => by
    filter_upwards [v.even.over, v.even.even j ε e] with n o h
    simpa [o] using h⟩
  have := axes.yomdin (b := fun _ => b) p.over T.κ_pos (mul_pos c0 b0)
    (hullIn_of_le p.over T.κ_pos (full.trans (T.isPad.hull_le x.over (by positivity))) (by positivity) le_rfl) (fun _ _ => b0) (fun i m Λ => by
      grw [p.tilt_le, deg_mul T.rational x, T.even.deg_eq, Finset.mem_singleton.1 m, thin j (by simp), sub_add_cancel]) w0
  simp only [Finset.prod_singleton, Finset.card_singleton] at this
  change _ ≤ _ * 𝓕.hullIn (T.sys * X * V) _ _ + 𝓕.hullIn (T.sys * X * V) _ _ at this
  rw [mul_assoc T.sys, hullIn_unit (T.over.mul o) T.κ_pos (by positivity) (by positivity), hullIn_unit (T.over.mul o) T.κ_pos (by positivity) (by positivity),
    ← mul_div_assoc, ← add_div, le_div_iff₀ (by positivity)] at this
  rw [T.unit_univ]
  convert this using 1
  · field_simp
  · congr 2 <;> [congr 1; skip] <;> field_simp; norm_num

theorem le_fibre {a : Fin 2 → ℝ} (x : 𝓕.Rational X) (a0 : ∀ i, 0 < a i) (deg : ∀ i, 𝓕.deg X i ≤ a i) (full : ∏ i, a i ≤ 𝓕.hull X (∏ i, a i)) (i) :
    a i ≤ 𝓕.hullOver {i} X (a i) := by
  have p := a0 i
  have key {w} (w0 : 0 < w) : (1 + w - w ^ 2) * a i ≤ w * 𝓕.hullOver {i} X (a i) + a i := by
    refine le_of_tendsto (x := 𝓝[<] a i) ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul _) ?_
    filter_upwards [Ioo_mem_nhdsLT p] with c ⟨c0, l⟩
    refine Degree.le_of_small (fun ε => w * (𝓕.hullOver {i} X (a i) + ε) + (a i + ε)) fun ε e => ?_
    have near {Λ} (l : 0 ≤ Λ) := eventually_hullOver_le (Finset.mem_univ (i + 1)) x.over l e
    obtain ⟨D, D0, h, k⟩ := ((eventually_gt_atTop 0).and ((near c0.le).and (near (Λ := 2 * c) (by positivity)))).exists
    obtain ⟨V, v⟩ := 𝓕.exists_axis (i + 1) D0.le
    have := stable_yomdin (b := (∏ i, a i) / c) x c0 (by rwa [mul_div_cancel₀ _ c0.ne']) (by
      rw [lt_div_iff₀ c0, show ∏ i, a i = a (i + 1) * a i by fin_cases i <;> simp [mul_comm]]
      exact mul_lt_mul' (deg _) l c0.le (a0 _)) v D0 w0.le
    grw [h V v, k V v, show Finset.univ.erase (i + 1) = {i} by fin_cases i <;> rfl, x.hullOver_le_deg (Λ := 2 * c) i (by positivity), deg, hullOver_mono x.over c0.le l.le] at this
    exact le_of_mul_le_mul_left (by rw [id]; linarith) D0
  exact Degree.le_of_small (fun w => 𝓕.hullOver {i} X (a i) + w * a i) fun w w0 => le_of_mul_le_mul_left (by linarith [key w0]) w0

theorem exists_upperLe (x : 𝓕.Rational X) (full : ∀ i, 𝓕.deg X i ≤ 𝓕.hullOver {i} X (𝓕.deg X i)) : ∃ b, 𝓕.UpperLe X b := by
  have decay (i) {u} (u0 : 0 < u) : 𝓕.upper X i u ≤ (𝓕.deg X i + 8 * 𝓕.deg X i ^ 3) * (1 + u ^ 2)⁻¹ := by
    have d := deg_nonneg (𝓕 := 𝓕) X i
    have top {u} (p : 0 ≤ u) : 𝓕.upper X i u ≤ 𝓕.deg X i := by simpa using x.upper_anti i le_rfl p
    have half {u} (p : 0 < u) : 𝓕.upper X i u ≤ 𝓕.deg X i * (𝓕.upper X i (u / 2) / (u / 2)) := by
      have := x.hullOver_le_upper i (half_pos p) d
      rw [mul_div_cancel₀ _ two_ne_zero] at this
      linarith [full i]
    have : 𝓕.upper X i u * u ^ 2 ≤ 8 * 𝓕.deg X i ^ 3 := by
      grw [half u0, half (half_pos u0), top (by positivity)]
      exact le_of_eq (by field_simp; ring)
    rw [le_mul_inv_iff₀ (by positivity)]
    linarith [top u0.le]
  have p : 0 ≤ ∑ i, (𝓕.deg X i + 8 * 𝓕.deg X i ^ 3) := Finset.sum_nonneg fun i _ => by have := deg_nonneg (𝓕 := 𝓕) X i; positivity
  refine ⟨√((∑ i, (𝓕.deg X i + 8 * 𝓕.deg X i ^ 3)) * Real.pi), x, by positivity, fun R r => ?_⟩
  have int : IntervalIntegrable (fun u => ∑ i, 𝓕.upper X i u) MeasureTheory.volume 0 R := by simpa using ((x.isTail true 0).add (x.isTail true 1)).integrable le_rfl r
  grw [intervalIntegral.integral_mono_on_of_le_Ioo r int (intervalIntegral.intervalIntegrable_inv_one_add_sq.const_mul _)
    fun u m => (Finset.sum_le_sum fun i _ => decay i m.1).trans_eq (Finset.sum_mul ..).symm,
    intervalIntegral.integral_const_mul, integral_inv_one_add_sq, Real.arctan_zero, (Real.arctan_lt_pi_div_two R).le, Real.sq_sqrt (by positivity)]
  linarith

theorem exists_axis_pad (x : 𝓕.UpperLe X b) (i) (e : 0 < δ) : ∃ (D : ℝ) (F : _) (T : 𝓕.Pad), 0 < D ∧ 𝓕.Box F (Pi.single i D) ∧ T.width i ≤ δ ∧
    ∀ Λ, 0 ≤ Λ → 𝓕.hullIn (T.sys * X * F) (T.unit {i}) Λ ≤ (1 + δ) * D := by
  obtain ⟨D, D1, big⟩ := ((eventually_ge_atTop 1).and ((tendsto_id.const_mul_atTop e).eventually_ge_atTop (𝓕.deg X 0 + 𝓕.deg X 1 + (b ^ 2 / 2 + 1)))).exists
  have D0 := one_pos.trans_le D1
  have other : ({i}ᶜ : Finset (Fin 2)) = {i + 1} ∧ i ≠ i + 1 := by revert i; decide
  obtain ⟨F, f⟩ := 𝓕.exists_axis i D0.le
  obtain ⟨W, w⟩ := 𝓕.exists_axis (i + 1) D0.le
  have v : 𝓕.Box (W * F) fun _ => D := by convert w.mul f with j; fin_cases i <;> fin_cases j <;> simp
  obtain ⟨T, few, ab, thin⟩ := (((v.even.normLe.upperLe.mul x).late one_pos).and ((eventually_absorbed_sys_mul _ w.even.over).and (eventually_width_le_of_mem _ e))).exists
  refine ⟨D, F, T.mul w ab, D0, f, by simpa [Pi.single_eq_of_ne other.2] using thin i, fun Λ l => ?_⟩
  have p := T.width_pos (i + 1)
  rw [Stable.hullIn_pad _ _ (((Pad.over _).mul x.1.over).mul f.even.over) l, other.1, Finset.prod_singleton, Pad.mul]
  dsimp only
  rw [Pi.add_apply, Pi.single_eq_same, show T.sys * W * X * F = T.sys * (W * F * X) by ac_rfl, div_le_iff₀ (by positivity)]
  grw [few _ (by positivity), x.dim_box_le v, ← p.le]
  rw [id] at big
  linarith [mul_le_mul_of_nonneg_left big D0.le, mul_le_mul_of_nonneg_left D1 (sq_nonneg b)]

end RankTwoForms.Descent.Full
