import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.IntersectionForm.Serre
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.IntersectionForm.MumfordRegularity
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Saturation.Main

noncomputable section

namespace SteinbergRankThree.Hodge.Form
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family

attribute [local irreducible] Family.vol Family.hull Family.inter

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {𝓕 : Family V} {P : Packing} {X M W G S K : ℕ → Sys Ω} {ε : ℝ}

variable (𝓕) in
def Shrinks (θ : ℝ) (X M : ℕ → Sys Ω) : Prop := ∃ μ ≥ θ ^ 2 * 𝓕.vol X / 128, ∃ G, 𝓕.Rational G ∧ ∀ m : ℕ, 0 < m →
  ∃ O K, 𝓕.Null O ∧ 𝓕.HasShare K (X ^ m * G * O) 1 ∧ m ^ 2 * (𝓕.vol X - 2 * μ / (2 - θ)) ≤ 𝓕.vol K ∧ m * 𝓕.inter M X ≤ 𝓕.inter M K ∧
    ∀ j : ℕ, 𝓕.vol (M ^ j * K) + m ^ 2 * μ ≤ 𝓕.vol (M ^ j * X ^ m * G)

variable [Complete Ω]

theorem Packing.Thin.shrinks {t θ : ℚ} (h : P.Thin 𝓕) (t0 : 0 < t) (θ0 : 0 < θ) (θ1 : θ ≤ 1) (x : 𝓕.Rational X) (v0 : 0 < 𝓕.vol X)
    (big : θ ^ 2 * 𝓕.vol X / 128 ≤ t ^ 2) (pure : ∀ j m, 𝓕.Pure (M ^ j * X ^ m)) (pen : 𝓕.IsPencil W M) (g : 𝓕.Rational G) (cut : 𝓕.IsCut 1 W G S 1)
    (words : ∀ m : ℕ, 0 < m → ∃ D Z, 𝓕.Null D ∧ P.IsIdeal 𝓕 ↑(m * t) (D * X ^ m) Z ∧
      ∀ᶠ E in P.generic 𝓕, (1 - θ) ^ 2 * (m ^ 2 * 𝓕.vol X) ≤ 𝓕.hull (fun n => Z n (E n)) ((1 - θ) ^ 2 * (m ^ 2 * 𝓕.vol X))) : Shrinks 𝓕 θ X M := by
  obtain ⟨B, b, c⟩ := pen.covers
  have w := pen.rational
  have r := pen.right
  have cov (j : ℕ) : 𝓕.Covers (B * W ^ j) (B * M ^ j) := by
    induction j with
    | zero => simpa using .refl _
    | succ j i =>
      simp only [pow_succ, ← mul_assoc]
      exact (i.mul_right w.over).trans (by simpa only [mul_right_comm B (M ^ j)] using c.mul_right (r.over.pow j))
  refine ⟨_, big, _, b.mul g, fun m m0 => ?_⟩
  obtain ⟨D, Z, d, z, low⟩ := words m m0
  replace t0 : 0 < m * t := by positivity
  have y := (d.rational.mul (x.pow m)).mul b
  have large (j : ℕ) : 𝓕.vol (M ^ j * X ^ m) ≤ 𝓕.hull (D * X ^ m * B * G * W ^ j) (𝓕.vol (M ^ j * X ^ m)) := by
    have l := vol_nonneg (pure j m).rational
    have o := (d.over.mul (x.over.pow m)).mul g.over
    have a := hull_le_mul (pure j m).rational.over ((d.over.mul b.over).mul g.over) l
    rw [(pure j m).hull_eq l, min_self] at a
    refine a.trans ?_
    convert ((cov j).mul_right o).hull_le ((b.mul (w.pow j)).over.mul o) ((b.mul (r.pow j)).over.mul o) l using 2 <;> ac_rfl
  obtain ⟨p, base, mum, Q, K, q, i, tight, vol⟩ := ((bases_isBase 𝓕).and ((h.mumford t0 y (z.mul_right b.over) w pen.size g cut).and
    (h.exists_kernel t0 (y.mul g) ((z.mul_right b.over).mul_right g.over)))).exists
  specialize mum Q K q i tight
  have null := (base.null.mul d).mul (null_const (q.mono fun _ h => h.over))
  rw [show (fun n => (p n).1 * (D * X ^ m * B * G * Q) n) = X ^ m * (B * G) * ((fun n => (p n).1) * D * Q) by
    funext n; simp only [Pi.mul_apply]; ac_rfl] at i
  have u := ((x.pow m).mul (b.mul g)).mul null.rational
  obtain ⟨E, vol, low, z, s, mum, gain⟩ := (vol.and (low.and (z.hasShare.and (i.hasShare.and ((eventually_countable_forall.2 mum).and
    (eventually_countable_forall.2 fun j => h.vol_add_le t0 ((r.pow j).mul u) (i.mul_left (r.over.pow j)))))))).exists
  have k := s.rational u one_pos
  replace z := z.over (d.over.mul (x.over.pow m)) one_pos
  refine ⟨_, _, null, s, ?_, ?_, fun j => ?_⟩
  · refine le_trans (le_of_eq ?_) (vol (1 - θ) ⟨mod_cast sub_nonneg.2 θ1, by simpa using θ0.le⟩ (m ^ 2 * 𝓕.vol X) (by positivity)
      (by simpa [vol_pow x] using large 0) (low.trans ((hull_le_mul z b.over (by positivity)).trans (hull_le_mul (z.mul b.over) g.over (by positivity)))))
    rw [show 1 + (1 - θ : ℝ) = 2 - θ by ring]; push_cast; ring
  · rw [← inter_pow r x, ← add_zero (𝓕.inter M fun n => K n (E n))]
    refine le_of_tendsto_of_tendsto' (tendsto_inter r (x.pow m))
      ((tendsto_inter r k).add (tendsto_const_div_atTop_nhds_zero_nat ((m * t : ℚ) ^ 2 : ℝ))) fun j => ?_
    have := le_vol_of_chord (k.mul (w.pow j)) le_rfl zero_le_one (b := 𝓕.vol (M ^ j * X ^ m))
      (by grw [mul_comm, ← (covers_mul (x.over.pow m) (r.over.pow j)).vol_le ((x.pow m).mul (r.pow j)) (x.over.pow m), vol_pow x]; positivity)
      (by simp [(k.mul (w.pow j)).over.isHull.zero]) ((large j).trans (mum j _ (vol_nonneg (pure j m).rational)))
    rw [pen.vol_mul k, mul_comm _ (M ^ j)] at this
    linear_combination (2 * j : ℝ)⁻¹ * this
  · have := gain j
    rwa [← mul_assoc, null.vol_mul ((r.pow j).mul ((x.pow m).mul (b.mul g))), ← mul_assoc, Rat.cast_mul, Rat.cast_natCast, mul_pow] at this

theorem frequently_shrinks {θ : ℚ} (θ0 : 0 < θ) (θ1 : θ ≤ 1) (x : 𝓕.Rational X) (r : 𝓕.Rational M) (v : 0 < 𝓕.vol X) (w : 0 < 𝓕.vol M) :
    ∃ᶠ k in 𝓕.slow, Shrinks (𝓕.scale k) θ (fun n => X n ^ k n) fun n => M n ^ k n := by
  wlog pure : ∀ j, 𝓕.Pure (X ^ j) generalizing 𝓕 X M
  · refine frequently_trans (fun 𝓕 k => Shrinks 𝓕 θ (fun n => X n ^ k n) fun n => M n ^ k n) (Eventually.frequently ?_)
    filter_upwards [slow_line x, r.slow_pure, x.up] with k ⟨p, a⟩ ⟨r, b⟩ x
    simpa only [Pi.mul_apply, pow_mul, slow_scale] using this x r.rational (a ▸ v) (b ▸ w) p
  obtain ⟨P, h⟩ := Packing.exists_thin 𝓕
  obtain ⟨t, t0, big, small⟩ := exists_thickness (c := θ ^ 2 * 𝓕.vol X / 64) (by positivity)
  refine (serre r w).mp ?_
  filter_upwards [h.slow, slow_line r, x.slow_pure, eventually_countable_forall.2 fun j : ℕ × ℕ => ((r.pow j.1).mul (x.pow j.2)).slow_pure,
    eventually_countable_forall.2 fun m : ℕ+ => h.slow_ideal (N := X ^ (m : ℕ)) (t := m * t) (by positivity) (fun j => pow_mul X m j ▸ pure _) θ0 θ1
      (by rw [vol_pow x]; push_cast; linear_combination 64 * (m : ℝ) ^ 2 * small)] with k h ⟨line, b⟩ ⟨p, a⟩ pure words serre
  obtain ⟨W, pen⟩ := exists_isPencil line (b ▸ w)
  obtain ⟨G, S, g, cut⟩ := serre W pen
  refine h.shrinks t0 θ0 θ1 p.rational (a ▸ v) (by rw [a]; linarith) (fun j m => ?_) pen g cut fun m m0 => ?_
  · simpa only [Pi.pow_def, Pi.mul_def, mul_pow, pow_right_comm _ (k _)] using (pure (j, m)).1
  · have := words ⟨m, m0⟩
    rw [vol_pow x] at this
    simpa only [a, Pi.pow_def, pow_right_comm _ (k _), PNat.mk_coe] using! this

theorem vol_add_le (x : 𝓕.Rational X) (r : 𝓕.Rational M) (w : 0 < 𝓕.vol M) : 𝓕.vol M + 2 * 𝓕.inter M X + 𝓕.vol X ≤ 𝓕.vol (M * X) := by
  suffices 1 ∈ {c : ℝ | ∀ (𝓕 : Family V) X M, 𝓕.Rational X → 𝓕.Rational M → 0 < 𝓕.vol M → 𝓕.vol M + 2 * 𝓕.inter M X + c * 𝓕.vol X ≤ 𝓕.vol (M * X)} by
    simpa using this 𝓕 X M x r w
  clear! 𝓕 X M
  refine IsClosed.mem_of_ge_of_forall_exists_gt (.inter ?_ isClosed_Icc) (fun _ _ _ x r _ => by simpa using vol_add_inter_le r x) zero_le_one ?_
  · simp only [Set.ofPred_forall]
    iterate 6 refine isClosed_iInter fun _ => ?_
    exact isClosed_le (by fun_prop) continuous_const
  rintro c ⟨good, c0, c1⟩
  obtain ⟨θ, θ0, θ1⟩ := exists_rat_btwn (sub_pos.2 c1)
  have pos : 0 < 1 - 2 * c / (2 - θ) := sub_pos.2 ((div_lt_one (by linarith)).2 (by linarith))
  refine ⟨min (c + θ ^ 2 / 128 * (1 - 2 * c / (2 - θ))) 1, fun 𝓕 X M x r w => ?_, lt_min (lt_add_of_pos_right _ (by positivity)) c1, min_le_right ..⟩
  obtain v | v := (vol_nonneg x).eq_or_lt'
  · simpa [v] using vol_add_inter_le r x
  grw [min_le_left]
  wlog s : Shrinks 𝓕 θ X M generalizing 𝓕 X M
  · obtain ⟨k, s, ⟨x, a⟩, ⟨r, b⟩, ⟨-, d⟩, i⟩ := ((frequently_shrinks (θ := θ) (mod_cast θ0) (by rify; linarith) x r v w).and_eventually
      (x.slow_pure.and (r.slow_pure.and ((r.mul x).slow_pure.and (slow_inter r x))))).exists
    simp only [Pi.mul_apply, mul_pow] at d
    simpa only [a, b, Pi.mul_def, d, i] using this _ _ _ x.rational r.rational (b ▸ w) (a ▸ v) s
  obtain ⟨μ, big, G, g, s⟩ := s
  refine ge_of_tendsto (tendsto_vol (r.mul x) g) ((eventually_gt_atTop 0).mono fun m m0 => ?_)
  obtain ⟨O, K, o, k, lo, i, hi⟩ := s m m0
  replace k := k.rational (((x.pow m).mul g).mul o.rational) one_pos
  have := good 𝓕 K _ k (r.pow m) (by rw [vol_pow r]; positivity)
  rw [vol_pow r, inter_pow_left r k] at this
  rw [le_div_iff₀ (by positivity), mul_pow]
  linear_combination this + hi m + c * lo + 2 * m * i + m ^ 2 * mul_le_mul_of_nonneg_right big.le pos.le

end SteinbergRankThree.Hodge.Form
