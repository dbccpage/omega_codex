import Gln.GaussianModel.RankTwo.SignComparison.Defs
import Gln.GaussianModel.RankTwo.Arithmetic.Sampling.TraceMeanSquare

namespace RankTwoForms.Same.Places
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros Arithmetic Arithmetic.Sampling Filter Topology MeasureTheory Metric

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} (N : Cover Θ Z) {ε r : ℝ}

theorem norm_lt_of_norm_position_lt {x : MainLog} {c} (h : ‖posn (x.1, x.2, c)‖ < r) (k : ‖x.2‖ + r ≤ 1) : ‖x‖ < r := by
  refine max_lt (max_lt_iff.1 h).1 ((pi_norm_lt_iff ((norm_nonneg _).trans_lt h)).2 fun i => ?_)
  have a : |x.2 i - round (x.2 i)| < r :=
    UnitAddCircle.norm_eq.symm.trans_lt ((norm_le_pi_norm (posn (x.1, x.2, c)).2.1 i).trans_lt (((norm_fst_le _).trans (norm_snd_le _)).trans_lt h))
  have b : |x.2 i| ≤ _ := norm_le_pi_norm x.2 i
  have : |(round (x.2 i) : ℝ)| < 1 := by grind
  simpa [Int.abs_lt_one_iff.1 (mod_cast this : |round (x.2 i)| < 1)] using a

theorem class_eq_zero {z : Posn} (h : ‖z‖ < 4⁻¹) : z.2.2 = 0 := by_contra fun n =>
  (((norm_snd_le _).trans (norm_snd_le _)).trans_lt h).ne (ite_eq_right n)

theorem tendsto_dist_leg : Tendsto (fun x => dist (N.leg x) 1) (𝓝 0) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp [leg_zero])

theorem exists_volume (e : 0 < ε) : ∃ c > 0, ∀ᶠ r in 𝓝[>] 0, c * r ^ (datum.d + 1) ≤ volume.real {z | ‖N.posn z‖ < r ∧ dist z 1 < ε} := by
  have : (volume : Measure MainLog).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure ..
  let U (r ε : ℝ) := {z | ‖N.posn z‖ < r ∧ dist z 1 < ε}
  have o r ε : IsOpen (U r ε) := (isOpen_lt (by fun_prop) continuous_const).and isOpen_ball
  have fin r ε : volume (U r ε) ≠ ⊤ := measure_ne_top_of_subset (s := ball 1 ε) (fun _ => And.right) measure_ball_ne_top
  obtain ⟨R, p, small⟩ := Metric.eventually_nhds_iff.1 ((tendsto_dist_leg N).eventually_lt_const (half_pos e))
  obtain ⟨δ, d, l⟩ := exists_between (lt_min (half_pos p) (inv_pos.2 four_pos))
  rw [lt_min_iff] at l
  have a : 0 < volume.real (U δ (ε / 2)) := ENNReal.toReal_pos ((o ..).measure_ne_zero _ ⟨1, by simp [U, d, e]⟩) (fin _ _)
  have b {R} (p : 0 < R) : 0 < volume.real (ball (0 : MainLog) R) := ENNReal.toReal_pos (measure_ball_pos _ _ p).ne' measure_ball_ne_top
  refine ⟨_, div_pos (mul_pos (b one_pos) a) (b p), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT d] with r h
  have m : MeasurableSet {y : MainLog × Z | N.leg (LogLeg.ofMain y.1) * y.2 ∈ U r ε} := ((o ..).preimage (by fun_prop)).measurableSet
  have : volume (ball (0 : MainLog) r) * volume (U δ (ε / 2)) ≤ volume (U r ε) * volume (ball (0 : MainLog) R) := by
    rw [← setLIntegral_const, ← setLIntegral_const, ← lintegral_congr fun x => measure_preimage_mul volume (N.leg (LogLeg.ofMain x)) (U r ε)]
    refine le_trans ?_ ((Measure.prod_apply_symm m).symm.trans (Measure.prod_apply m)).le
    refine (setLIntegral_mono' (o ..).measurableSet fun z k => ?_).trans (setLIntegral_le_lintegral ..)
    obtain ⟨y, e, half⟩ : ∃ y, posn (LogLeg.ofMain y) = N.posn z ∧ ‖y.2‖ ≤ 2⁻¹ := ⟨LogLeg.main (N.posn z).lift,
      ((N.position_leg _).symm.trans (position_leg_lift N _)).trans (by rw [← class_eq_zero (k.1.trans l.2)]), (pi_norm_le_iff_of_nonneg (by simp)).2 fun i =>
        abs_le.2 ((AddCircle.equivIco 1 (-2⁻¹ : ℝ) _).2.imp_right (·.le.trans (by norm_num)))⟩
    have n : ‖y‖ < δ := norm_lt_of_norm_position_lt (c := 0) ((congrArg _ e).trans_lt k.1) (by linarith)
    rw [Measure.restrict_apply' measurableSet_ball, ← Measure.addHaar_ball_center _ (-y)]
    refine measure_mono fun x q => ?_
    rw [mem_ball_iff_norm, sub_neg_eq_add] at q
    have s : dist x 0 < R := by rw [dist_zero_right]; linarith [norm_le_add_norm_add x y, h.2]
    refine ⟨⟨lt_of_le_of_lt ?_ q, ?_⟩, s⟩
    · rw [N.toLogPosition_mul, N.position_leg, ← e, ← map_add]
      exact max_le_max le_rfl (max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => QuotientAddGroup.norm_mk_le_norm.trans (norm_le_pi_norm (x + y).2 i))
        (by simp))
    · have := @small (LogLeg.ofMain x) (by simpa [Prod.norm_def] using s)
      generalize N.leg _ = w at this ⊢
      linarith [dist_triangle (w * z) z 1, show dist (w * z) z = _ by simpa using dist_mul_right w 1 z, k.2]
  replace := ENNReal.toReal_mono (ENNReal.mul_ne_top (fin _ _) measure_ball_ne_top) this
  rw [Measure.addHaar_ball_of_pos _ _ h.1] at this
  rw [div_mul_eq_mul_div, div_le_iff₀ (b p), mul_comm, ← mul_assoc]
  simpa [h.1.le, add_comm] using! this

variable [Sheaves L] [GaussianFoundations.Places L] {T T' : Set (PrimePlace L)} {Fr : RayPrime → Z}

theorem _root_.RankTwoForms.Same.Frequent.mp (h : Frequent Θ T) (k : ∀ᶠ x in inMeasure atTop (window Θ.primes 1), x ∈ T → x ∈ T') : Frequent Θ T' := by
  obtain ⟨c, p, h⟩ := h
  refine ⟨c / 2, half_pos p, fun η q u l => ?_⟩
  have pos := mul_pos (half_pos p) (pow_pos q.1 (datum.d + 1))
  filter_upwards [h η q u l, Tendsto.eventually_le_const (ENNReal.ofReal_pos.2 pos) k] with t a b
  replace b := (windowOn_le Θ (s := primesAt η (t, u)) (fun p m => mem_primesIn.2 ((mem_primesAt.1 m).1.imp_right (·.trans (by linarith [q.2])))) _).trans b
  rw [← add_halves c, add_mul, ENNReal.ofReal_add pos.le pos.le] at a
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top
    (a.trans (((measure_mono fun x m => by by_cases x ∈ T' <;> simp [*]).trans (measure_union_le T' _)).trans (add_le_add le_rfl b)))

theorem _root_.RankTwoForms.Same.Frequent.principal (h : Frequent Θ T) : Frequent Θ {x ∈ T | x.1.cls = 0} := h.imp fun _ => .imp_right fun h η q u l =>
  (h η q u l).mono fun _ k => k.trans (windowOn_mono Θ fun _ m i => ⟨m, (mem_primesAt.1 i).2.2.trans (cls_eq_zero (l.trans_lt (by norm_num)))⟩)

variable {N} in
theorem frequent_leg (F : N.AreClasses Fr) (e : 0 < ε) : Frequent Θ {x | dist (Fr x.1) (N.leg x.1.leg.log) < 3 * ε} := by
  obtain ⟨c, pos, vol⟩ := exists_volume N e
  obtain ⟨R, p, small⟩ := Metric.eventually_nhds_iff.1 ((tendsto_dist_leg N).eventually_lt_const e)
  obtain ⟨ρ, q, vol⟩ := (nhdsGT_basis _).eventually_iff.1 vol
  obtain ⟨δ, d, l⟩ := exists_between (lt_min (lt_min p q) (inv_pos.2 four_pos))
  simp only [lt_min_iff] at l
  refine ⟨c * δ ^ (datum.d + 1) / 4, by positivity, fun η ⟨h, le⟩ u n => ?_⟩
  have r := mul_pos d h
  let f (z : Z) := max 0 (2 - max (‖N.posn z‖ / (δ * η)) (dist z 1 / ε))
  have supp {z} (n : f z ≠ 0) : ‖N.posn z‖ < 2 * (δ * η) ∧ dist z 1 < 2 * ε := by simpa [f, div_lt_iff₀, r, e] using n
  have cont : Continuous f := by fun_prop
  have k : HasCompactSupport f := .intro (isCompact_closedBall 1 (2 * ε)) fun _ m => by_contra fun n => m (supp n).2.le
  have low : c * (δ * η) ^ (datum.d + 1) ≤ ∫ z, f z := (vol ⟨r, by nlinarith⟩).trans <| ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun _ => le_max_left ..) <|
    (cont.integrable_of_hasCompactSupport k).measure_le_integral (.of_forall fun _ => le_max_left ..) fun z m =>
      le_max_of_le_right (by linarith [max_lt ((div_lt_one r).2 m.1) ((div_lt_one e).2 m.2)])
  let P (t : ℝ) : LogLeg := (t + η / 2, u.1 + fun _ => η / 2, 0)
  have t := (F.chebotarev_leg f cont k fun x y => by
    simp only [f, N.toLogPosition_mul, add_comm]; rw [← dist_mul_left y, ← dist_mul_right (y * x) 1 y]; simp [mul_assoc]).comp
    (tendsto_remote (σ := P).2 (tendsto_atTop_add_const_right _ _ tendsto_id))
  filter_upwards [t.eventually_const_le ((half_lt_self (by positivity)).trans_le low)] with t (big : _ ≤ ∑' _, _)
  have key {p} (ne : f (Fr p * (N.leg (P t))⁻¹) ≠ 0) : p ∈ primesAt η (t, u) ∧ dist (Fr p) (N.leg p.leg.log) < 3 * ε := by
    obtain ⟨a, b⟩ := supp ne
    rw [N.toLogPosition_mul, N.toLogPosition_inv, F.posn, N.position_leg, ← sub_eq_add_neg, RayPrime.frob, ← map_sub] at a
    rw [← dist_mul_right _ _ (N.leg (P t)), inv_mul_cancel_right, one_mul] at b
    have cls : p.cls = 0 := (cls_eq_iff (c := 0).2 (by simpa [P] using! class_eq_zero (a.trans (by nlinarith)))).trans
      (funext fun _ => by simp [RayClass.lift])
    have turn : ‖(p.leg.log - P t).2.1‖ ≤ 2⁻¹ + (4⁻¹ + η / 2) := norm_sub_le_of_le
      ((pi_norm_le_iff_of_nonneg (by simp)).2 fun i => abs_le.2 (Set.Ico_subset_Icc_self (datum.turn_mem p.out i)))
      (norm_add_le_of_le (le_of_max_le_left n) ((pi_norm_const_le _).trans (abs_of_pos (half_pos h)).le))
    replace a : ‖p.leg.log - P t‖ < 2 * (δ * η) := by
      simpa [Prod.norm_def, P, show p.leg.log.2.2 = 0 from cls] using norm_lt_of_norm_position_lt (x := LogLeg.main (p.leg.log - P t)) a (by grw [LogLeg.main_apply, turn]; nlinarith)
    have s := @small (p.leg.log - P t) (by rw [dist_zero_right]; nlinarith)
    rw [← dist_mul_right _ _ (N.leg (P t)), ← N.leg_add, sub_add_cancel, one_mul] at s
    have mid {x y : ℝ} (k : |x - (y + η / 2)| ≤ ‖p.leg.log - P t‖) : x ∈ Set.Ico y (y + η) := by rw [abs_le] at k; constructor <;> nlinarith
    exact ⟨mem_primesAt.2 ⟨mid (norm_fst_le (p.leg.log - P t)), fun i => mid ((norm_le_pi_norm (p.leg.log - P t).2.1 i).trans ((norm_fst_le _).trans (norm_snd_le _))),
      cls.trans (cls_eq_zero (n.trans_lt (by norm_num))).symm⟩,
      (dist_triangle_right _ _ (N.leg (P t))).trans_lt (by linarith)⟩
  rw [tsum_eq_sum (s := primesAt η (t, u)) fun p m => mul_eq_zero_of_right _ (by_contra fun n => m (key n).1)] at big
  rw [show c * δ ^ (datum.d + 1) / 4 * η ^ (datum.d + 1) = c * (δ * η) ^ (datum.d + 1) / 2 / 2 by ring]
  grw [big, windowOn_apply, Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun p _ => by positivity]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [mul_div_assoc, ENNReal.ofReal_mul (weight_pos p).le]
  gcongr
  by_cases z : f (Fr p * (N.leg (P t))⁻¹) = 0
  · simp [z]
  suffices f (Fr p * (N.leg (P t))⁻¹) ≤ 2 by simpa [(key z).2, div_le_one]
  exact max_le zero_le_two (sub_le_self _ (by positivity))

end RankTwoForms.Same.Places
