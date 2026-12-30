import Gln.GaussianModel.RankTwo.TameSystems.Norm.CutSlopes
import Gln.GaussianModel.RankTwo.TameSystems.Norm.DimensionBound

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology Norms Real
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {X Y V C : ∀ n, Sys (Ω n)} {a p q : Fin 2 → ℝ} {κ : I → ℝ} {j : I → ℕ} {b c t w ε σ τ Λ D : ℝ}

theorem Timed.exists_cut_of_le (time : 𝓕.Timed V j τ) (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (h : ∀ Λ, 0 ≤ Λ → 𝓕.hullIn (X * V) κ Λ ≤ D) :
    ∃ σ C, 𝓕.IsCut V j σ C X ∧ ∀ c > τ * D, ∀ᶠ n in 𝓕.𝒰, (X n).size - (C n).size ≤ c * κ n * (X n).rank := by
  obtain ⟨ε, e, t, l⟩ := exists_slow_pos fun ε (e : 0 < ε) =>
    (tendsto_hullIn (x.mul time.over) p (inv_pos.2 e).le).eventually_le_const (lt_add_of_le_of_pos (h _ (inv_pos.2 e).le) e)
  have t' := time.time.mul (t.const_add D)
  rw [add_zero] at t'
  obtain ⟨σ, C, cut, k⟩ := x.exists_isCut (V := V) (j := j) (P := fun n C => (X n).size - C.size ≤ j n * (V n).rank * (D + ε n) * κ n * (X n).rank) (by
    filter_upwards [l, x, time.over] with n l x v
    have := e n; have z := p n; have := x.pos; have := v.pos
    rw [div_le_iff₀ z, Pi.mul_apply] at l
    obtain ⟨C, c, s⟩ := Cut.exists_cut (σ := (D + ε n) * ε n) (Λ' := (ε n)⁻¹ * κ n) (𝓕.term n).rich v.1 x.1 (j n) le_rfl (by positivity)
      (l.trans_eq (by simp; field_simp))
    exact ⟨C, by rwa [mul_assoc _ (D + ε n)], s.trans (by grw [l, ← mul_assoc])⟩) (mul_zero (τ * D) ▸ t'.mul t)
  refine ⟨σ, C, cut, fun c l => ?_⟩
  filter_upwards [k, t'.eventually_le_const l] with n k l
  exact k.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l (p n).le) (X n).rank_nonneg)

theorem IsCut.hull_le_spread (h : 𝓕.IsCut Y j σ C X) (time : 𝓕.Timed Y j τ) (x : 𝓕.Spread X w) (y : 𝓕.LowerLe Y b) (t : ℝ) (l : 0 ≤ Λ) :
    letI e i := 𝓕.deg X i - τ * 𝓕.deg Y i - t
    σ * 𝓕.hull C Λ ≤ Real.exp (-τ) * (t ^ 2 + t * (e 0 + e 1) + e 0 ^ 2 + e 1 ^ 2 + w + τ * b ^ 2) - (Real.exp (-τ) - σ) * t ^ 2 / 2 := by
  have t0 := time.nonneg
  obtain rfl | s := h.nonneg.eq_or_lt
  · linear_combination exp (-τ) * (sq_nonneg (𝓕.deg X 0 - τ * 𝓕.deg Y 0 - t / 2) + sq_nonneg (𝓕.deg X 1 - τ * 𝓕.deg Y 1 - t / 2) + x.nonneg + τ * sq_nonneg b)
  obtain ⟨p, up, lp⟩ := x.split
  obtain ⟨q, lo, lq⟩ := y.split
  obtain ⟨r, r0, e⟩ : ∃ r, 0 ≤ r ∧ r ^ 2 = t ^ 2 / 2 := ⟨_, sqrt_nonneg _, sq_sqrt (by positivity)⟩
  have c := h.rational s x.1
  have k := c.hull_le_above' r0 (fun i => h.moments time s x.1 y.1 (up i) (lo i) r 2 (-2 * t) (t ^ 2 / 2) r0 zero_le_two
    (fun s => by linarith [sq_nonneg (s - t / 2)]) fun s => by linarith [sq_nonneg (s - t)]) l
  grw [k, price_hull_le_parameter₂ c.over (sq_nonneg r), e, ← lp, ← lq]
  apply le_of_eq; field_simp; ring

theorem IsCut.hull_le_even {d : Fin 2 → ℝ} (h : 𝓕.IsCut Y j σ C X) (time : 𝓕.Timed Y j τ) (x : 𝓕.Even X d) (y : 𝓕.Rational Y)
    (lo : ∀ i, Norms.Above (𝓕.lower Y i) 0 (q i)) (a0 : ∀ i, 0 < a i) (l : 0 ≤ Λ) : letI f i := ((d i - τ * 𝓕.deg Y i) ^ 2 + τ * q i) / (2 * a i ^ 2)
    σ * 𝓕.hull C Λ ≤ exp (-τ) * (a 0 * a 1) * (f 0 + f 1) := by
  have t0 := time.nonneg
  have := a0 0; have := a0 1
  obtain rfl | s := h.nonneg.eq_or_lt
  · have := (lo 0).nonneg; have := (lo 1).nonneg
    simp only [zero_mul]; positivity
  obtain ⟨p, up, lp⟩ := x.spread.split
  have z : ∀ i, p i ≤ 0 := by rw [Fin.forall_fin_two]; constructor <;> linarith [x.rational.deg_sq_le (up 0), x.rational.deg_sq_le (up 1)]
  have c := h.rational s x.rational
  have k := c.hull_le_above a0 le_rfl (fun i => (zero_mul (a i)).symm ▸ (h.moments time s x.rational y (up i) (lo i)).above) l
  grw [k, price_hull_le_parameter₂ c.over (by positivity), z 0, z 1, x.deg_eq]
  apply le_of_eq; field_simp; ring

theorem UpperLe.exists_cut_box (x : 𝓕.UpperLe X c) (v : 𝓕.Box V a) (time : 𝓕.Timed X j τ) (e : 0 < ε) : ∀ᶠ T : 𝓕.Pad in 𝓕.late .univ,
    ∃ σ C, 𝓕.IsCut X j σ C (T.sys * V) ∧ a 0 * a 1 ≤ σ * 𝓕.hull C (a 0 * a 1) + (τ * 𝓕.dim (V * X) + ε) := by
  obtain ⟨δ, d, l⟩ := Degree.exists_small (fun δ => τ * (𝓕.dim (V * X) + δ)) (b := τ * 𝓕.dim (V * X) + ε) (by simpa)
  filter_upwards [(v.even.normLe.upperLe.mul x).late d] with T h
  obtain ⟨σ, C, cut, k⟩ := time.exists_cut_of_le (T.over.mul v.even.over) T.κ_pos (mul_assoc T.sys V X ▸ h)
  have p := mul_nonneg (v.even.nonneg 0) (v.even.nonneg 1)
  exact ⟨σ, C, cut, by simpa [v.hull_eq p] using T.isPad.hull_le_sub v.even.over p (cut.isSub.and (k _ l)) cut.share⟩

theorem NormLe.hasCut_box (x : 𝓕.NormLe X b) (v : 𝓕.Box V fun _ => t) (t0 : 0 < t) (time : 𝓕.Timed X j τ) (l : τ ≤ 1) (e : 0 < ε) :
    ∀ᶠ T : 𝓕.Pad in 𝓕.late .univ, 𝓕.HasCut X j ((1 - (3 * τ * (b / t) ^ 2 + 10 * τ ^ 2 * (1 + b / t) ^ 2 + ε)) * Real.exp (-τ)) (T.sys * V) := by
  have w (i) := (tendsto_width_free (𝓕 := 𝓕) (Finset.mem_univ i)).sub_const (τ * 𝓕.deg X i)
  have d : 0 < ε * t ^ 2 / 4 := by positivity
  filter_upwards [x.upperLe.exists_cut_box v time (mul_pos (exp_pos (-τ)) d),
    (((((w 0).add (w 1)).const_mul t).add ((w 0).pow 2)).add ((w 1).pow 2)).eventually_le_const (lt_add_of_pos_right _ d)] with T ⟨σ, C, cut, k⟩ near
  have z := T.even.mul v.even
  have h := cut.hull_le_spread time z.spread x.lowerLe t (mul_self_nonneg t)
  simp only [z.deg_eq, Pi.add_apply] at h
  have p := time.nonneg
  have b0 := x.nonneg
  have d0 := add_nonneg (𝓕.deg_nonneg X 0) (𝓕.deg_nonneg X 1)
  have d1 := add_le_add (x.upperLe.deg_le 0) (x.upperLe.deg_le 1)
  have hi : exp (-τ) * (1 + τ) ≤ 1 := by rw [exp_neg, inv_mul_le_iff₀ (exp_pos τ)]; linarith [add_one_le_exp τ]
  have lo : 1 ≤ exp (-τ) * (1 + 2 * τ) := by
    rw [exp_neg, le_inv_mul_iff₀ (exp_pos τ)]
    linarith [le_of_abs_le (abs_exp_sub_one_le (x := τ) (by rwa [abs_of_nonneg p])), abs_of_nonneg p]
  refine cut.hasCut.mono (le_of_mul_le_mul_right ?_ (show 0 < t ^ 2 / 2 by positivity))
  rw [show (1 - (3 * τ * (b / t) ^ 2 + 10 * τ ^ 2 * (1 + b / t) ^ 2 + ε)) * exp (-τ) * (t ^ 2 / 2) =
    exp (-τ) * ((1 - ε) * t ^ 2 - 3 * τ * b ^ 2 - 10 * τ ^ 2 * (t + b) ^ 2) / 2 by field_simp; ring]
  have l := sub_nonneg.2 l
  linear_combination k + h + exp (-τ) * near + τ * x.upperLe.dim_box_le v + (1 - τ) * t ^ 2 * hi + τ * (t * (𝓕.deg X 0 + 𝓕.deg X 1) + b ^ 2 / 2) * lo +
    exp (-τ) * τ ^ 2 * (x.upperLe.sum_sq_le + 2 * t * d1 + (by positivity : 0 ≤ 4 * t ^ 2 + 6 * t * b + 3 * b ^ 2))

theorem UpperLe.le_dim_above (x : 𝓕.UpperLe X c) (lo : ∀ i, Norms.Above (𝓕.lower X i) 0 (q i)) (v : 𝓕.Box V a) (a0 : ∀ i, 0 < a i) :
    a 0 * a 1 + a 1 * (𝓕.deg X 0 - q 0 / (2 * a 0)) + a 0 * (𝓕.deg X 1 - q 1 / (2 * a 1)) ≤ 𝓕.dim (V * X) := by
  wlog thin : Tendsto (fun n => (X n).rank) 𝓕.𝒰 (𝓝 0) generalizing X c
  · obtain ⟨Z, z, thin⟩ := 𝓕.exists_thin
    have d (i) : 𝓕.deg (X * Z) i = 𝓕.deg X i := by simp [deg_mul x.1 z.rational, z.deg_eq]
    have o := v.even.over.mul x.1.over
    have := this (x.mul z.normLe.upperLe) (fun i => (lo i).of_le le_rfl fun u p => by
      simpa [d] using (incl_mul x.1.over z.over).lower_le x.1.over (x.1.mul z.rational) i p) (thin X)
    rwa [d, d, ← mul_assoc V, ← dimOver_univ (o.mul z.over), dimOver_mul_eq o z.rational (by simp [z.deg_eq]), dimOver_univ o] at this
  have := a0 0; have := a0 1
  let f (τ : ℝ) := (1 + τ) * 𝓕.dim (V * X) + τ * (a 1 * 𝓕.deg X 0 ^ 2 / (2 * a 0) + a 0 * 𝓕.deg X 1 ^ 2 / (2 * a 1))
  refine Degree.le_of_small f (fun τ p => ?_) (by simp [f])
  obtain ⟨j, time⟩ := exists_timed x.1.over thin p.le
  let g (i) (w : ℝ) := ((w + a i - τ * 𝓕.deg X i) ^ 2 + τ * q i) / (2 * a i ^ 2)
  have w (i) := ((show Continuous (g i) by fun_prop).tendsto 0).comp (tendsto_width_free (𝓕 := 𝓕) (Finset.mem_univ i))
  have k : a 0 * a 1 ≤ exp (-τ) * (a 0 * a 1) * (g 0 0 + g 1 0) + τ * 𝓕.dim (V * X) := le_of_forall_pos_le_add fun ε e =>
    ge_of_tendsto (((((w 0).add (w 1)).const_mul _).add_const _).add_const _) ((x.exists_cut_box v time e).mono fun T ⟨σ, C, cut, k⟩ =>
      k.trans ((add_le_add (cut.hull_le_even time (T.even.mul v.even) x.1 lo a0 (by positivity)) le_rfl).trans_eq (add_assoc ..).symm))
  have g0 (i) : 0 ≤ g i 0 := by have := (lo i).nonneg; positivity
  have := g0 0; have := g0 1
  grw [exp_neg, ← add_one_le_exp τ] at k
  linear_combination (norm := (apply le_of_eq; simp only [f, g]; field_simp; ring)) (τ + 1) / τ * k

theorem LowerLe.le_dim_box (x : 𝓕.LowerLe X b) (y : 𝓕.UpperLe X c) (v : 𝓕.Box V fun _ => t) :
    t ^ 2 + t * (𝓕.deg X 0 + 𝓕.deg X 1) - b ^ 2 / 2 ≤ 𝓕.dim (V * X) := by
  obtain rfl | t0 := (v.even.nonneg 0).eq_or_lt
  · have z := v.even.normLe.upperLe.mul y
    linarith [z.hull_le_dim le_rfl, hull_nonneg z.1.over le_rfl, sq_nonneg b]
  obtain ⟨q, lo, l⟩ := x.split
  grw [← y.le_dim_above lo v fun _ => t0, ← l]
  apply le_of_eq; field_simp; ring

theorem NormLe.abs_dim_sub_le (x : 𝓕.NormLe X b) (v : 𝓕.Box V fun _ => t) : |𝓕.dim (V * X) - t ^ 2 - t * (𝓕.deg X 0 + 𝓕.deg X 1)| ≤ b ^ 2 := by
  rw [abs_le]; constructor <;> linarith [x.upperLe.dim_box_le v, x.lowerLe.le_dim_box x.upperLe v, sq_nonneg b]

theorem LowerLe.le_fibre (x : 𝓕.LowerLe X b) (y : 𝓕.UpperLe X c) (v : 𝓕.Box V fun _ => t) (t0 : 0 < t) (i) (e : 0 < ε) :
    ∀ᶠ Λ in atTop, t + 𝓕.deg X i - b ^ 2 / (2 * t) - ε ≤ 𝓕.hullOver {i} (V * X) Λ := by
  obtain ⟨q, lo, l⟩ := x.split
  obtain ⟨r, h, r2⟩ := (((tendsto_id.atTop_mul_const t0).eventually (eventually_forall_ge_atTop.2 (y.eventually_above (ε := ε * t / 2) (by positivity)))).and
    (eventually_ge_atTop 2)).exists
  filter_upwards [eventually_ge_atTop (2 * r ^ 2 * t)] with Λ g
  have p : 0 ≤ Λ := le_trans (by positivity) g
  obtain ⟨D, k, big⟩ := ((eventually_hullOver_le (Finset.mem_univ (i + 1)) (v.even.over.mul x.1.over) p (half_pos e)).and (eventually_ge_atTop t)).exists
  have D0 := t0.trans_le big
  obtain ⟨W, w⟩ := 𝓕.exists_axis (i + 1) D0.le
  specialize k W w
  obtain ⟨a, z, ai, aj⟩ : ∃ a, 𝓕.Box (V * W) a ∧ a i = t ∧ a (i + 1) = t + D := ⟨_, v.mul w, by fin_cases i <;> simp, by simp⟩
  have u := z.even.normLe.upperLe.mul y
  rw [mul_right_comm, hullOver_univ u.1.over (by positivity), show Finset.univ.erase (i + 1) = {i} by clear * -; revert i; decide] at k
  have ta (k) : t ≤ a k := by
    obtain rfl | rfl : k = i ∨ k = i + 1 := by omega
    exacts [ai.ge, by linarith]
  have a0 (k) := t0.trans_le (ta k)
  have prod : a 0 * a 1 = t * (t + D) := by rw [← aj, ← ai]; fin_cases i <;> simp [mul_comm]
  have s := (y.le_dim_above lo z a0).trans (ciSup_le fun m => u.1.hull_le_above (y := r) a0 (by linarith)
    (fun k => h _ (mul_le_mul_of_nonneg_left (ta k) (zero_le_two.trans r2)) k _ _ z.even (mul_le_mul_of_nonneg_right r2 (a0 k).le)) m.cast_nonneg)
  grw [hull_mono u.1.over (by rw [prod]; positivity) (Λ' := D * Λ) (by rw [prod]; linear_combination D * g + r ^ 2 * t * big), k] at s
  have q0 (k) := (lo k).nonneg
  replace l : q i + q (i + 1) ≤ b ^ 2 := by fin_cases i <;> simp <;> linarith
  replace s : a i * a (i + 1) + a (i + 1) * (𝓕.deg X i - q i / (2 * a i)) + a i * (𝓕.deg X (i + 1) - q (i + 1) / (2 * a (i + 1))) ≤
      D * (𝓕.hullOver {i} (V * X) Λ + ε / 2) + a i * a (i + 1) * (ε * t / 2 / (2 * a i ^ 2) + ε * t / 2 / (2 * a (i + 1) ^ 2)) := by
    generalize 𝓕.hullOver {i} (V * X) Λ = H at s
    clear * - s
    fin_cases i <;> simp <;> linarith
  rw [ai, aj] at s
  have m₁ : ε * t / 2 / (2 * (t + D) ^ 2) ≤ ε * t / 2 / (2 * t ^ 2) := by gcongr; linarith
  have m₂ : t * (q (i + 1) / (2 * (t + D))) ≤ (t + D) * (q (i + 1) / (2 * t)) := by have := q0 (i + 1); gcongr <;> linarith
  refine le_of_mul_le_mul_left ?_ (add_pos t0 D0)
  linear_combination (norm := (apply le_of_eq; field_simp; ring)) s + t * (t + D) * m₁ + m₂ + (t + D) / (2 * t) * l +
    t * (𝓕.deg_nonneg X (i + 1) + hullOver_nonneg (s := {i}) (v.even.over.mul x.1.over) p + e.le / 2)

end
end Maass.Varieties
