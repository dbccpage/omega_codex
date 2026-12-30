import Gln.GaussianModel.RankTwo.Descent.Sides.Volumes.FullSystems.Fibre

namespace RankTwoForms.Descent.Full
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X F G : ∀ n, Sys (Ω n)} {i : Fin 2} {j : I → ℕ} {a b δ ρ τ D : ℝ}

theorem cut_le (g : 𝓕.IsCut F j ρ G X) (time : 𝓕.Timed F j τ) (f : 𝓕.Even F (Pi.single i D)) (x : 𝓕.Rational X) (a0 : 0 ≤ a) (full : a ≤ 𝓕.hullOver {i} X a) :
    ρ * (𝓕.hullOver {i} G a + τ * D - a) ≤ 𝓕.deg X i - a := by
  obtain rfl | r0 := g.nonneg.eq_or_lt
  · linarith [x.hullOver_le_deg i a0]
  refine le_of_forall_pos_le_add fun δ d => ?_
  have w0 : 0 < τ * D + δ := add_pos_of_nonneg_of_pos (mul_nonneg time.nonneg (by simpa using f.nonneg i)) d
  obtain ⟨W, w⟩ := 𝓕.exists_axis i (D := τ * D) (mul_nonneg time.nonneg (by simpa using f.nonneg i))
  obtain ⟨T, width, ab⟩ := exists_pad (fun r : ℕ => w.even.over.mul (f.pow r).over) fun _ => d
  have v := T.isPad_mul w (by simpa using ab 0)
  obtain ⟨C, c⟩ := (v.hasCut_exact time f (fun r => mul_assoc T.sys W _ ▸ ab r) (by simpa [width])).exact time
  have o := v.box.even
  have g' := g.mul_right o.over
  have c' := c.mul_right x.over
  rw [mul_comm _ X, mul_comm _ X] at c'
  obtain ⟨s, R, r, -, le, sub⟩ := g'.sup c'
  obtain rfl := le.antisymm (r.share_le time)
  have e := Real.exp_pos (-τ)
  have y := r.rational e (x.mul o.rational)
  have share {σ K} (k : 𝓕.IsCut F j σ K (X * (T.sys * W))) : Tendsto (fun n => (K n).rank / (R n).rank) 𝓕.𝒰 (𝓝 (σ / Real.exp (-τ))) :=
    (k.share.div r.share e.ne').congr' (k.over.mono fun n o => div_div_div_cancel_right₀ o.pos.ne' ..)
  have deg := degree_mono i (r.cls_le time (x.mul o.rational) f.rational)
  simp only [map_add, map_smul, degree_cls y, degree_cls f.rational, degree_cls (x.mul o.rational), deg_mul x o.rational, f.deg_eq, o.deg_eq, width, Pi.add_apply,
    Pi.single_eq_same, smul_eq_mul] at deg
  have p : 0 ≤ τ * D := by simpa using w.even.nonneg i
  have low := hullOver_tail (s := {i}) y.over (sub.mono fun _ h => h.2) (share c') le_rfl a0
  rw [hullOver_zero y.over, hullOver_zero (c'.over_left e), div_self e.ne'] at low
  have high := hullOver_tail (s := {i}) y.over (sub.mono fun _ h => h.1) (share g') a0 (le_add_of_nonneg_right p)
  have new := newton (Finset.mem_singleton_self i) (g.over_left r0) w a0 zero_le_one
  rw [Finset.erase_singleton, hullOver_empty (g.rational r0 x) zero_le_one, min_self, mul_one] at new
  grw [hullOver_le_mul ((g.over_left r0).mul w.even.over) T.over (by positivity), mul_assoc G, mul_comm W] at new
  refine le_trans (mul_le_mul_of_nonneg (le_div_self r0.le e (by simpa using time.nonneg)) (sub_le_sub new (price_hullOver_le_of_nonneg (g'.over_left r0) a0)) r0.le
    (sub_nonneg.2 (hullOver_mono (g'.over_left r0) a0 (by linarith)))) (high.trans ?_)
  linarith [y.hullOver_le_deg i (add_nonneg a0 p), hullOver_le_mul (s := {i}) x.over (c.over_left e) a0]

theorem upper_nonpos (x : 𝓕.UpperLe X b) (a0 : 0 < a) (deg : 𝓕.deg X i ≤ a) (full : a ≤ 𝓕.hullOver {i} X a) : 𝓕.upper X i a ≤ 0 := by
  refine ge_of_tendsto (x := 𝓝[>] 0) ((Continuous.tendsto' (f := fun θ => a + θ ^ 2 - (a - 2 * θ) * (1 - (2 * a + 1) * θ)) (by fun_prop) 0 0 (by simp)).mono_left
    nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos a0)] with θ ⟨θ0, small⟩
  have b0 : 0 < a - 2 * θ := by linarith
  obtain ⟨D, F, T, D0, f, thin, few⟩ := exists_axis_pad x i (pow_pos θ0 2)
  obtain ⟨j, time⟩ := exists_timed (τ := (a - θ) / D) f.even.over (f.even.thin (by simp [D0.ne'])) (div_nonneg (by linarith) D0.le)
  have w := div_mul_cancel₀ (a - θ) D0.ne'
  have p := T.rational.mul x.1
  have top : 𝓕.deg (T.sys * X) i ≤ a + θ ^ 2 := by rw [deg_mul T.rational x.1, T.even.deg_eq]; linarith
  have incl : 𝓕.Incl X (T.sys * X) := mul_comm X T.sys ▸ incl_mul x.1.over T.over
  obtain ⟨ρ, G, g, cost⟩ := time.exists_cut_of_le p.over (T.unit_pos _) few
  have many := T.hullOver_le_sub x.1.over a0.le (g.isSub.and (cost (a - θ + 2 * a * θ ^ 2) (by rw [mul_left_comm, w]; nlinarith [pow_pos θ0 2]))) g.share
  have low := cut_le g time f.even p a0.le (full.trans ((incl.covers x.1.over p.over).hullOver_le p.over x.1.over a0.le))
  rw [w] at low
  have share : 1 - (2 * a + 1) * θ ≤ ρ := le_of_mul_le_mul_left (by linarith) θ0
  have slopes : ρ ≤ (𝓕.upper (T.sys * X) i 0 - 𝓕.upper (T.sys * X) i (a - 2 * θ)) / (a - 2 * θ - 0) := le_of_forall_gt_imp_ge_of_dense fun c l => by
    have lt : a - 2 * θ < (a - θ) / D * D := by linarith
    obtain ⟨η, e, h⟩ := exists_pos_mul_lt (mul_pos (sub_pos.2 lt) (sub_pos.2 l)) ((a - θ) / D * D + D)
    refine le_of_tendsto g.share ?_
    filter_upwards [Sheaf.eventually_rank_cut p f.even (by simp) time D0.le le_rfl b0 lt h, g.cut η e, p.over] with n h c o using (div_le_iff₀ o.pos).2 (h _ c)
  rw [upper_zero, sub_zero, le_div_iff₀' b0] at slopes
  grw [share, x.1.upper_anti i b0.le (by linarith : _ ≤ a), incl.upper_le x.1.over p i b0.le]
  linarith

end RankTwoForms.Descent.Full
