import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.FrameIndependence

namespace RankTwoForms.Descent.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties RankTwoForms.Change Filter Topology

private theorem le_of_flags {H h : ℝ → ℝ} {v Λ : ℝ} (p : 0 < Λ) (c : ContinuousAt (H - h) Λ) (le : ∀ Λ > 0, h Λ ≤ H Λ) (v0 : 0 < v) (full : ∀ Λ > 0, Λ ≤ v → Λ ≤ h Λ)
    (tight : ∀ ε > 0, ∃ᶠ L in atTop, h L ≤ ε * L) (flags : ∀ ε > 0, ∃ φ : ℝ → ℝ, ∀ θ > 0, φ θ ∈ Set.Icc 0 (1 + ε) ∧ ∃ σ d, (∀ s > 0, φ s ≤ φ θ + (s - θ) * d) ∧
      H θ⁻¹ ≤ d + θ⁻¹ * σ ∧ ∀ μ > 0, μ ≤ θ⁻¹ → σ * (θ⁻¹ - μ) ≤ h θ⁻¹ - h μ + ε * θ⁻¹) : H Λ ≤ h Λ := by
  by_contra! lt
  obtain ⟨γ, g0, g⟩ := exists_between (sub_pos.2 lt)
  obtain ⟨r, r0, near⟩ := Metric.eventually_nhds_iff.1 ((c.tendsto.comp (by simpa using tendsto_inv₀ (inv_ne_zero p.ne') :
    Tendsto (·⁻¹) (𝓝 Λ⁻¹) (𝓝 Λ))).eventually_const_le g)
  obtain ⟨L, small, L0, big, big'⟩ := ((tight (γ * r / 2) (by positivity)).and_eventually ((eventually_gt_atTop 0).and
    ((tendsto_inv_atTop_zero.eventually_le_const (inv_pos.2 p)).and (tendsto_inv_atTop_zero.eventually_le_const r0)))).exists
  obtain ⟨δ, d0, rfl⟩ : ∃ δ > 0, L = (2 * δ)⁻¹ := ⟨L⁻¹ / 2, by positivity, by field_simp⟩
  rw [inv_inv] at big big'
  obtain ⟨m, hm⟩ := exists_nat_gt (max v⁻¹ (Λ⁻¹ + r) / δ)
  rw [div_lt_iff₀ d0, max_lt_iff] at hm
  obtain ⟨ε, e0, e⟩ := exists_pos_mul_lt (show 0 < γ * r / 2 by positivity) (2 * m + 1)
  obtain ⟨φ, f⟩ := flags ε e0
  let F t := γ * max Λ⁻¹ (min t (Λ⁻¹ + r)) + t * h t⁻¹ - φ (t - δ)
  have step t (l : δ < t) : F (t + δ) ≤ F t + 2 * ε := by
    have t0 := d0.trans l
    obtain ⟨-, σ, d, a, b, c⟩ := f t t0
    replace a := a (t - δ) (sub_pos.2 l)
    replace c := mul_le_mul_of_nonneg_left (c (t + δ)⁻¹ (by positivity) (by gcongr; linarith)) (add_pos t0 d0).le
    rw [show (t + δ) * (σ * (t⁻¹ - (t + δ)⁻¹)) = δ * (t⁻¹ * σ) by field_simp; ring] at c
    have x : (t + δ) * t⁻¹ ≤ 2 := (div_le_iff₀ t0).2 (by linarith)
    have y : γ * (max Λ⁻¹ (min (t + δ) (Λ⁻¹ + r)) - max Λ⁻¹ (min t (Λ⁻¹ + r))) ≤ (H t⁻¹ - h t⁻¹) * δ := by
      generalize Λ⁻¹ = s at near
      by_cases n : dist t s < r
      · exact (mul_le_mul_of_nonneg_left (show _ ≤ δ by clear * - d0; grind) g0.le).trans (mul_le_mul_of_nonneg_right (near n) d0.le)
      · exact (mul_nonpos_of_nonneg_of_nonpos g0.le (by rw [Real.dist_eq] at n; clear * - d0 n big'; grind)).trans (mul_nonneg (sub_nonneg.2 (le _ (inv_pos.2 t0))) d0.le)
    simp only [F, add_sub_cancel_right]
    linarith [mul_le_mul_of_nonneg_left b d0.le, mul_le_mul_of_nonneg_left x e0.le]
  have sum (m : ℕ) : F ((m + 2) * δ) ≤ F (2 * δ) + 2 * m * ε := by
    induction m with
    | zero => simp
    | succ m ih =>
      have := step ((m + 2) * δ) (by nlinarith [m.cast_nonneg (α := ℝ)])
      rw [show ((m + 1 : ℕ) + 2) * δ = (m + 2) * δ + δ by push_cast; ring]; push_cast; linarith
  have a := full ((m + 2) * δ)⁻¹ (by positivity) (inv_le_of_inv_le₀ v0 (by linarith [hm.1]))
  rw [inv_le_iff_one_le_mul₀ (by positivity)] at a
  rw [le_mul_inv_iff₀ (by positivity)] at small
  have b := sum m
  simp only [F] at b
  rw [min_eq_right (by linarith [hm.2]), max_eq_right (by linarith), max_eq_left (min_le_of_left_le big)] at b
  linarith [(f (2 * δ - δ) (by linarith)).1.1, (f ((m + 2) * δ - δ) (by nlinarith [m.cast_nonneg (α := ℝ)])).1.2]

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {B T X : ∀ n, Sys (Ω n)} {κ : I → ℝ} {a : Fin 2 → ℝ} {Λ : ℝ}

theorem hullIn_le_hull (t : 𝓕.IsPad T κ a) (b : 𝓕.Box B 1) (f : 𝓕.Fits B (T * X) κ) (x : 𝓕.Over X)
    (le : ∀ {Λ}, 0 ≤ Λ → 𝓕.hull (T * X) Λ ≤ 𝓕.hullIn (T * X) κ Λ) (l : 0 ≤ Λ) : 𝓕.hullIn (T * X) κ Λ ≤ 𝓕.hull (T * X) Λ := by
  have ot := t.box.even.over
  have ob := b.even.over
  have o := ot.mul x
  have p := t.unit_pos
  obtain rfl | l := l.eq_or_lt
  · simpa using hull_nonneg o le_rfl
  refine le_of_flags l (((continuousOn_hullIn o p).sub ((continuousOn_hullOver o).congr fun _ l => (hullOver_univ o l).symm)).continuousAt (Ici_mem_nhds l))
    (fun _ l => le l.le) (Finset.prod_pos (s := .univ) fun i _ => t.pos i) (fun Λ l h => ?_) (fun ε e => ?_) fun ε e => ?_
  · exact (le_min h le_rfl).trans (t.box.hull_eq l.le ▸ (covers_mul ot x).hull_le o ot l.le)
  all_goals obtain ⟨δ, d0, small⟩ := Degree.exists_small (fun δ => δ * (1 + δ)) (b := ε) (by simpa)
  · refine (((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).atTop_div_const d0).frequently ((f δ d0).frequently.mono fun m h => ?_)
    have z : 0 ≤ m ^ 2 / δ := by positivity
    exact (le z).trans ((hullIn_le_mul o (ob.pow m) p z).trans (h.trans ((mul_le_mul_of_nonneg_right small.le z).trans_eq' (by field_simp))))
  obtain ⟨m, few, m0⟩ := ((f δ d0).and (eventually_gt_atTop 0)).exists
  have u0 : (0 : ℝ) < m ^ 2 := by positivity
  obtain ⟨σ, d, ρ, h⟩ := exists_isFlags o (ob.pow m) p (fun _ => u0) (inv_pos.2 d0)
  rw [hullIn_unit (o.mul (ob.pow m)) p u0 (by positivity), inv_mul_eq_div, div_inv_eq_mul] at h
  rw [← div_le_iff₀ u0] at few
  generalize 𝓕.hullIn (T * X * B ^ m) κ _ / _ = u at few h
  refine ⟨fun θ => ρ θ + θ * d θ, fun θ z => ?_⟩
  have k := h θ z
  refine ⟨⟨add_nonneg k.nonneg (mul_nonneg z.le k.corank), by nlinarith [k.total]⟩, σ θ, d θ, fun s q => by linarith [(h s q).min z], k.hull (by positivity), fun μ q w => ?_⟩
  refine ge_of_tendsto' (((tendsto_hullIn_hull o (inv_pos.2 z).le).sub (tendsto_hullIn_hull o q.le)).add_const _) fun S => le_of_mul_le_mul_left ?_ z
  have := k.lower S.over S.κ_pos q.le w
  rw [mul_inv_cancel₀ z.ne', hullIn_unit (S.over.mul (ob.pow m)) S.κ_pos u0 zero_le_one, one_mul, S.isPad.hullIn_box_pow b, div_self u0.ne', mul_comm _ S.sys] at this
  exact (this.trans_eq' (by field_simp)).trans (by gcongr θ * (_ + ?_ * _); nlinarith)

theorem fits_of_rational (x : 𝓕.Rational X) (t : 𝓕.IsPad T κ a) (b : 𝓕.Box B 1) (h : ∀ m : ℕ, 𝓕.Absorbed (T * (X * B ^ m)) κ) : 𝓕.Fits B (T * X) κ := fun ε e => by
  have r := t.box.even.rational
  have o := r.over.mul x.over
  have p := t.unit_pos
  suffices ∀ᶠ m : ℕ in atTop, ∀ᶠ n in 𝓕.𝒰, (T n * X n * B n ^ m).hull (𝓕.const n) (m ^ 2 / ε * κ n) ≤ (1 + ε) * m ^ 2 * κ n from
    this.mono fun m h => le_of_tendsto (tendsto_hullIn (o.mul (b.even.over.pow m)) p (by positivity)) (h.mono fun n => (div_le_iff₀ (p n)).2)
  refine eventually_of_slow ?_
  filter_upwards [slow_pos, slow_tendsto, b.slow, Stable.absorbed_diag h fun _ => p] with k z l v ab
  have few := Absorbed.hullIn_le_one (X := T * X) (by simpa only [← mul_assoc] using! ab) p z
    (by simpa using (r.over.even_of_tilt z l r.exists_tilt_lt).mul (x.over.even_of_tilt z l x.exists_tilt_lt)) v (inv_pos.2 e).le
  refine (Stable.eventually_hull_le (o.mul v.even.over) (fun n => by have := p n; have := z n; positivity) (inv_pos.2 e).le (few.trans_lt (lt_add_of_pos_right _ e))).mono fun n h => ?_
  rw [show k n ^ 2 / ε * κ n = ε⁻¹ * (κ n * k n ^ 2) by ring]
  exact h.trans_eq (by ring)

end RankTwoForms.Descent.Frames
