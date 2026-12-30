import Gln.GaussianModel.SteinbergRankThree.Surface.Variety.PolarisationClass
noncomputable section
namespace SteinbergRankThree.Surface.Var.Stage
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology Hodge Hodge.Variety

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  {s : v.Stage} {T : Frame Ω G P} {ψ : Profile G} {t : ℝ}

theorem Fits.le_volume (f : s.Fits T ψ) (l : S.bound * ψ.peak < t) {a} (e : s.variety.cls (v.pad T ψ) + t • s.H = a) :
    t + T.width - 14 * (S.bound * ψ.peak) ≤ √(a ⬝ a) := by
  have p := (mul_nonneg S.bound_pos.le ψ.peak_nonneg).trans_lt l
  have pos := add_pos p T.width_pos
  generalize hw : t + T.width = w at *
  refine le_of_mul_le_mul_left (ge_of_tendsto (f := fun ε : ℝ => w * √(a ⬝ a) + 2 * ε) (x := 𝓝[>] 0)
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) ?_) pos
  filter_upwards [Ioo_mem_nhdsGT one_pos, tendsto_inv_nhdsGT_zero.eventually_ge_atTop (w ^ 2)] with ε ⟨q, one⟩ price
  obtain ⟨m, hi, n⟩ := ((eventually_hull_le f.finite p q).and (eventually_gt_atTop 0)).exists
  obtain ⟨T', mem, width⟩ := v.exists_frame (w := t * m) (by positivity)
  have star : v.StarAt s.level T' (fun _ : Fin m => T) fun _ => ψ := ⟨s.small, mem, fun _ => f.mem, fun _ => f.fits, fun _ => f.fixes,
    fun _ => f.ne_zero, by simpa [width, mul_comm (m : ℝ), ← mul_assoc, n]⟩
  refine ge_of_tendsto ((Continuous.tendsto' (f := fun b => w * √(b ⬝ b) / m + 2 * ε) (by fun_prop) _ _ ?_).comp
    ((s.tendsto_pad mem).add_const ((m : ℝ) • s.variety.cls (v.pad T ψ)))) ?_
  · rw [show T'.width • s.H + (m : ℝ) • s.variety.cls (v.pad T ψ) = (m : ℝ) • a by rw [← e, width]; module, smul_dot, dot_smul, ← mul_assoc,
      Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]
    field_simp
  filter_upwards [s.thin_fits mem, s.eventually_pads.1 hi T' mem width,
    star.le_hull (w := m * w) (ε := m ^ 2 * ε) (by simp [width, ← hw]; ring) (by positivity)] with β b hi lo
  have area := area_pos.2 b.ne_zero
  replace hi := hi _ (.refl (b.over.mul (f.over.pow m)).source) (mul_le_of_le_one_left (Sys.rank_nonneg _) one.le) _ ⟨sq_nonneg w, price⟩
  replace lo := lo _ (sq_nonneg (m * w))
  rw [cls_mul b.finite (f.finite.pow m), cls_pow f.finite, Real.sqrt_mul (sq_nonneg w), Real.sqrt_sq pos.le, mul_assoc, mul_assoc,
    one_div_mul_eq_div, one_div_mul_eq_div, le_div_iff₀' area, variety_const] at hi
  simp only [min_self, mul_pow, Finset.sum_const, Finset.prod_const, Finset.card_fin, nsmul_eq_mul] at lo
  exact le_of_mul_le_mul_left (by simp only [Function.comp_apply]; linarith) (by positivity : (0 : ℝ) < m ^ 2)

theorem Fits.le_dot_self (f : s.Fits T ψ) : T.width * (T.width - 32 * S.bound * ψ.peak) ≤ s.variety.cls (v.pad T ψ) ⬝ s.variety.cls (v.pad T ψ) := by
  have p := mul_pos S.bound_pos (peak_pos.2 f.ne_zero)
  have h := f.le_volume (lt_two_mul_self p) rfl
  obtain l | l := le_or_gt T.width (32 * S.bound * ψ.peak)
  · exact (mul_nonpos_of_nonneg_of_nonpos T.width_pos.le (by linarith)).trans (cls_dot_nonneg ..)
  rw [Real.le_sqrt' (by linarith)] at h
  simp only [add_dot, dot_add, smul_dot, dot_smul, H_dot_H, dot_comm _ s.H] at h
  linarith [mul_le_mul_of_nonneg_left (s.degree_le f.width) p.le, mul_pos p p, mul_pos T.width_pos p]

theorem Fits.le_degree (f : s.Fits T ψ) : T.width - 32 * S.bound * ψ.peak ≤ s.H ⬝ s.variety.cls (v.pad T ψ) := by
  have p := mul_nonneg S.bound_pos.le ψ.peak_nonneg
  have n := s.nef_H.nonneg (v.pad T ψ)
  have h := s.timelike_H.index (s.variety.cls (v.pad T ψ))
  rw [zero_dot] at n; rw [H_dot_H] at h
  by_contra! l
  linarith [f.le_dot_self, mul_lt_mul'' l (l.trans_le (by linarith : _ ≤ T.width)) n n]

variable (s)

theorem cls_pad : ∃ C > 0, ∀ T ψ, s.Fits T ψ → |s.H ⬝ s.variety.cls (v.pad T ψ) - T.width| ≤ C * ψ.peak ∧
    ‖s.variety.cls (v.pad T ψ) - T.width • s.H‖ ^ 2 ≤ C * T.width * ψ.peak := by
  obtain ⟨C, c, h⟩ := s.timelike_H.exists_norm_le
  have := S.bound_pos
  refine ⟨(32 + 2084 * C) * S.bound, by positivity, fun T ψ f => ?_⟩
  have p := mul_nonneg this.le ψ.peak_nonneg
  have hi := s.degree_le f.width
  have d : |s.H ⬝ s.variety.cls (v.pad T ψ) - T.width| ≤ 32 * S.bound * ψ.peak := abs_le.2 ⟨by linarith [f.le_degree], by linarith⟩
  refine ⟨by linarith [mul_nonneg c.le p], (h _).trans ((mul_le_mul_of_nonneg_left (c := 2084 * S.bound * T.width * ψ.peak) ?_ c.le).trans
    (by linarith [mul_nonneg T.width_pos.le p]))⟩
  simp only [sub_dot, dot_sub, smul_dot, dot_smul, H_dot_H, dot_comm _ s.H]
  linarith [sq_le_sq' (abs_le.1 d).1 (abs_le.1 d).2, f.le_dot_self, mul_le_mul_of_nonneg_left hi T.width_pos.le,
    mul_le_mul_of_nonneg_left f.fits.wide p]

theorem tendsto_pad_of_peak {I : Type*} {l : Filter I} {ψ : I → Profile G} (f : ∀ᶠ i in l, s.Fits T (ψ i))
    (t : Tendsto (fun i => (ψ i).peak) l (𝓝 0)) : Tendsto (fun i => s.variety.cls (v.pad T (ψ i))) l (𝓝 (T.width • s.H)) := by
  obtain ⟨C, -, h⟩ := s.cls_pad
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (by simp) (f.mono fun _ f => Real.le_sqrt_of_sq_le (h _ _ f).2)
    (by simpa only [mul_zero, Real.sqrt_zero] using (t.const_mul _).sqrt))

end SteinbergRankThree.Surface.Var.Stage
