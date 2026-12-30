import Gln.GaussianModel.Foundations.SlidingFunctions.Box.SharpBounds
import Gln.GaussianModel.Foundations.SlidingFunctions.Box.Heights
import Gln.GaussianModel.Foundations.SlidingFunctions.Box.Crossing

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Box
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (placesOver)
variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) {M : Coefs ℓ} (B : Frame M) {a ε h : ℝ}

theorem near_levels (k : ℕ) (p : 0 < a) (C K : ℝ) : ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, n ≤ K * N → C * log n ^ k ≤ N ^ a := by
  filter_upwards [levels (eventually_log_pow k (half_pos p) C), eventually_cast_ge K] with N h big n ten l
  grw [h n ten, l.trans (mul_le_mul_of_nonneg_right big N.cast_nonneg), ← sq, ← rpow_two, ← rpow_mul N.cast_nonneg, mul_div_cancel₀ _ two_ne_zero]

variable [Averaging L] [Values T]

theorem thin_contains (p : 0 < ε) : ∃ K, ∃ e > 0, ∀ᶠ n in atTop, ∀ {N δ}, 10 * N ≤ n → Tight T c B N n δ K e → IsPlain n δ → ∀ i t, ∀ ξ ≥ log n ^ 3,
    ξ + 1 ≤ (N : ℝ) ^ (1 / 20 : ℝ) → ∫ z in unitBand Z ξ, max (1 - pair (T.box c B N n δ t z) (T.natural c M N n δ i z⁻¹)) 0 ≤ ε := by
  have p : 0 < ε / 3 := by positivity
  obtain ⟨K, e, e0, contains⟩ := contains_of_tight T c B one_pos p
  obtain ⟨C, thin⟩ := Values.thin (T := T) 1
  obtain ⟨d, d0, small⟩ := exists_pos_mul_lt p ((8 * B.top) ^ 2 / 2)
  refine ⟨K, e, e0, ?_⟩
  filter_upwards [cube (thin.and ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const p)), T.fine_main c B, far_cube, eventually_gt_atTop 0]
    with n ⟨thin, big⟩ fine cube n0 N δ ten h plain i t ξ far near
  have m := T.marked_main c B h.pos h.slack h.shift.real
  have h0 : 0 < min d (((n ^ 3 : ℕ) : ℝ) ^ C)⁻¹ := by positivity
  have Y := T.bddFlags_avg m (measurable_const (a := t)) measurable_id'
  have ξ0 : 0 ≤ ξ := le_trans (by positivity) far
  refine ((contains h i t ξ (fun k => k.2.not_ge ξ0) (by rwa [abs_of_nonneg ξ0])).pair (η := ε / 3) m (T.bddFlags_natural c h.pos h.slack h.shift.real i)
    (T.norm_natural_le c N n δ i) (T.neutral_natural c N n δ i) h0 (T.norm_box_le c B h.pos h.slack h.shift.real t) ((eventually_good M).mono fun q g => ?_)).trans ?_
  · simpa using (mean_rampDist_le T Y Y (η := 0) (t := t) (by simp) h0 (mul_le_mul_of_nonneg_right (min_le_right ..) (exp_pos _).le) q 1).trans
      (add_le_add ((thin _ _ (fine N h.pos ten δ h.shift.real plain _ le_rfl) t ξ (cube.trans far) q (g.inertia_le_level n) 1).trans (by rwa [pow_one])) le_rfl :
        _ ≤ ε / 3 + _)
  · grw [min_le_left]; linarith

omit [Values T] in
theorem mean_response_box_bound {m y : Z → L.SubspaceFlag} (M : Marked m) (Y : BddFlags y) (n : ∀ ζ, ‖y ζ‖ ≤ 1) (h0 : 0 < h) (e : 0 < ε) (p : Nat.Primes) (k : ℕ) (ξ) :
    ∫ z in unitBand Z (ξ + k * log p), ∫ v, max (1 - response v (h * Z.exp z * D.ord p v) (y (T.θ (p, v) ^ k * z⁻¹)) (T.avg m 0 z)) 0 ∂placesOver D p ≤
      (∫ z in unitBand Z ξ, max (1 - pair (T.avg m 0 z) (y z⁻¹)) 0) +
        (∫ z in unitBand Z ξ, ∫ v, gap T m (h * exp (k * log p) / (ε * log p)) 0 k z (p, v) ∂placesOver D p) + ε / 2 := by
  have := Integers.log_prime_pos p
  have tr (v) (f : Z → ℝ) := mean_translate f (T.θ (p, v) ^ k) ξ
  simp only [Z.pos_pow, T.pos_θ] at tr
  rw [mean_swap (by fun_prop)]; conv_lhs => enter [2, v]; rw [← tr v]
  simp only [mul_inv_rev, mul_inv_cancel_left]; rw [mean_swap (by fun_prop)]
  refine mean_le (fun z => ∫ v, max (1 - pair (T.avg m 0 z) (y z⁻¹)) 0 + gap T m (h * exp (k * log p) / (ε * log p)) 0 k z (p, v) + ε / 2 ∂placesOver D p)
    (.of_forall fun z => mean_mono ((ae_ord_pos D p).mono fun v o => ?_)) (by linear; rfl)
  have a0 := thick_pos (ω := (p, v)) o (show 0 < h * exp (k * log p) / (ε * log p) by positivity) (Z.pos z - 0)
  rw [gap, show h * Z.exp (z * T.θ (p, v) ^ k) * D.ord p v = ε * D.thick (h * exp (k * log p) / (ε * log p)) (Z.pos z - 0) (p, v) by
    simp only [Flow.exp, PrimeDivisors.thick, Z.pos_mul, Z.pos_pow, T.pos_θ, exp_add, sub_zero]; field_simp]
  generalize D.thick _ _ (p, v) = a at a0 ⊢; generalize T.avg m 0 (z * _) = Y'
  have x := rampPairing_exchange v Y' (y z⁻¹) a0 e
  have b := le_of_abs_le ((abs_rampPairing_sub_left v a (T.avg m 0 z) Y' (y z⁻¹)).trans (mul_le_of_le_one_right (rampDist_nonneg ..) (n _)))
  have := Flag.norm_nonneg (y z⁻¹); have := rampDist_nonneg v a (T.avg m 0 z) Y'
  grw [n] at x
  exact max_le (by linarith [le_max_left (1 - pair (T.avg m 0 z) (y z⁻¹)) 0, pair_le_rampPairing v a (T.avg m 0 z) (y z⁻¹)]) (by positivity)

variable [Ladder T c M]

theorem far_box : ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, ∀ δ, T.IsShift c M δ → IsPlain n δ → ∀ ξ ≥ log n ^ 3, ∀ t,
    ∫ z in unitBand Z ξ, |‖T.box c B N n δ t z‖ ^ 2 - M.s| ≤ C / √N ∧ ∫ z in unitBand Z ξ, (T.box c B N n δ t z).height.toReal / exp (Z.pos z - t) ≤ C / √√N := by
  obtain ⟨C, tight⟩ := tight T c B B.top
  obtain ⟨W, W0, weight⟩ := total_slice T
  have t0 := B.top_pos
  refine ⟨3 * (|C| + 1) + (B.top * (1 + W)) ^ 2, by positivity, ?_⟩
  filter_upwards [tight, levels ((T.fine_cut c B).and <| (T.fine_main c B).and <| (cube (far_energy T)).and <| far_cube.and (eventually_log_ge 4))]
    with N tight big n ten δ s plain ξ far t
  obtain ⟨cut, fine, norm, cube, big⟩ := big n ten
  replace tight := (tight n ten δ s).mono (ε := |C| / √N) (by grw [← le_abs_self])
  have p := tight.pos
  have m := T.marked_main c B p tight.slack s.real
  have N1 : 1 ≤ √N := one_le_sqrt.2 (mod_cast p)
  have Nn : √N ≤ n := sqrt_le_iff.2 ⟨by simp, by norm_cast; nlinarith⟩
  replace norm {m} (f) := (norm (M.level n) m f t ξ (cube.trans far)).trans
    (show _ ≤ 1 / √N by grw [one_div, Nn, ← Nat.le_self_pow (by simp) n]; exact_mod_cast (by omega))
  have one : ∫ z in unitBand Z ξ, |‖T.box c B N n δ t z‖ ^ 2 - M.s| ≤ (|C| + 1) / √N := by
    refine (mean_mono (.of_forall fun z => abs_sub_le (‖T.box c B N n δ t z‖ ^ 2) (energy T (T.main c B N n δ)) M.s)).trans ?_
    linear; grw [norm (fine N p ten δ s.real plain _ le_rfl), tight.abs_le, add_div, add_comm]
  refine ⟨one.trans (by gcongr ?_ / _; linarith [abs_nonneg C, sq_nonneg (B.top * (1 + W))]), ?_⟩
  have x1 := one_le_sqrt.2 N1
  have xx := sq_sqrt (sqrt_nonneg N)
  generalize √√(N : ℝ) = x at x1 xx ⊢
  have k0 : 0 < ⌈x⌉₊ := by positivity
  have m' (i) := m.indicator (measurableSet_slice Z ⌈x⌉₊ i).compl
  have near {f : Z → ℝ} {a e} (l : ∫ z in unitBand Z ξ, |f z - a| ≤ e) (b : BddReal f) : |(∫ z in unitBand Z ξ, f z) - a| ≤ e := by simpa using (abs_mean_sub b a).trans l
  replace one := abs_le.1 (near one (by fun_prop))
  have unit {ζ} (h : Z.pos ζ ∈ Ioo 0 (1 / 2)) : Z.pos ζ ∈ Ico 0 1 := ⟨h.1.le, by linarith [h.2]⟩
  have I := (B.confined T.galois).integrable_volume
  have I' (i) := I.indicator (measurableSet_slice Z ⌈x⌉₊ i).compl
  have sum := (integral_congr_ae (.of_forall fun ζ => sum_slice k0 (ζ := ζ) (f := B.strength T.galois) (unit ∘ B.pos_mem))).trans (B.integral_strength T.surjective)
  rw [integral_finsetSum _ fun i _ => I.sub' (I' i)] at sum
  have each (i) : ∫ z in unitBand Z ξ, ‖T.box c B N n δ t z‖ ^ 2 - ‖T.avg ((slice Z ⌈x⌉₊ i)ᶜ.indicator (T.main c B N n δ)) t z‖ ^ 2 + (B.top * (1 + W) / x) ^ 2 ≤
      2 * (∫ ζ, B.strength T.galois ζ - (slice Z ⌈x⌉₊ i)ᶜ.indicator (B.strength T.galois) ζ) + (2 * ((|C| + 1) / √N) + (B.top * (1 + W) / x) ^ 2) := by
    have := m' i
    have a := neg_le_of_abs_le (near (norm (cut N p ten δ s.real plain _ le_rfl (i / ⌈x⌉₊) ((i + 1) / ⌈x⌉₊))) (by fun_prop))
    have b := tight.lower _ ((B.fits_shifted T.galois s.real p).restrict _ (measurableSet_slice Z ⌈x⌉₊ i).compl) fun _ _ => zero_add _
    rw [Style.marks_restrict, T.marks_shifted, Style.restrict_strength, show (B.shifted T.galois s.real).strength = B.strength T.galois from rfl] at b
    rw [integral_sub I (I' i), B.integral_strength T.surjective]; linear; linarith [one.2, add_div |C| 1 √N]
  have H := T.bddReal_height_avg m t
  have J (i) : BddReal fun z => ‖T.box c B N n δ t z‖ ^ 2 - ‖T.avg ((slice Z ⌈x⌉₊ i)ᶜ.indicator (T.main c B N n δ)) t z‖ ^ 2 + (B.top * (1 + W) / x) ^ 2 := by
    have := m' i; fun_prop
  have Y : BddReal fun z => ‖T.box c B N n δ t z‖ ^ 2 := by fun_prop
  have := setIntegral_mono_on (μ := volume) (s := unitBand Z ξ) ((Y.add H).integrable.const_mul 2) (integrable_finsetSum (.range ⌈x⌉₊) fun i _ => (J i).integrable)
    (band_measurableSet ..) fun z o => height_le_cuts T m k0 (fun _ h => unit (of_not_not (mt Tower.main_eq_zero h))) t z fun i => by
      have : exp (-Z.pos z / 4) ≤ x⁻¹ := by
        rw [← le_log_iff_exp_le (by positivity), log_inv]
        have : log x ≤ log n := by gcongr; nlinarith
        nlinarith [o.1, mul_self_nonneg (log n), pow_le_pow_right₀ (show 1 ≤ log n by linarith) (show 2 ≤ 3 by simp)]
      grw [weight fun ζ => (T.norm_main_le c B N n δ ζ).trans (B.strength_le ..), this, ← Nat.le_ceil x]; exact le_of_eq (by ring)
  rw [integral_const_mul, mean_add Y H, integral_finsetSum _ fun i _ => (J i).integrable] at this
  replace := this.trans (Finset.sum_le_sum fun i _ => each i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  grw [Nat.ceil_le_two_mul (show 2⁻¹ ≤ x by linarith)] at this
  refine le_trans (b := (|C| + 1) / √N + x * (2 * ((|C| + 1) / √N) + (B.top * (1 + W) / x) ^ 2)) (by linarith [one.1]) ?_
  rw [← xx]; field_simp; linarith [mul_le_mul_of_nonneg_left x1 (show 0 ≤ |C| + 1 by positivity)]

theorem far_gap (K : ℝ) (h0 : 0 < h) (e : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, n ≤ K * N → ∀ δ, T.IsShift c M δ → IsPlain n δ → ∀ t, ∀ ξ ≥ log n ^ 3,
    ∀ p : Nat.Primes, M.Good p → ∀ k, ∫ z in unitBand Z ξ, ∫ v, gap T (T.main c B N n δ) h t k z (p, v) ∂placesOver D p ≤ ε := by
  obtain ⟨C, C0, box⟩ := far_box T c B
  obtain ⟨A, thin⟩ := Values.thin (T := T) 1
  have two := log_pos one_lt_two
  let b := (3 * A + 1) / log 2 + 1
  filter_upwards [box, eventually_gt_atTop 0, near_levels 2 (a := 1 / 2 * (1 / 2)) (by simp) (C * (12 * b / ε) ^ 2) K, levels <| (cube (thin.and
    ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const (half_pos e)))).and <| (T.fine_main c B).and <| far_cube.and <|
    (eventually_log_ge 1).and (eventually_cast_ge h)] with N box N0 near big n ten l δ s plain t ξ far p g k
  obtain ⟨⟨thin, small⟩, fine, cube, big, hn⟩ := big n ten
  replace fine := fine N N0 ten δ s.real plain _ le_rfl
  have m := fine.1.marked
  have n0 : 0 < n := by omega
  let q := ⌈(3 * A + 1) / log 2 * log n⌉₊
  have x : C / √√N ≤ (ε / (12 * b * log n)) ^ 2 := by
    have := near n ten l
    rw [rpow_mul N.cast_nonneg, ← sqrt_eq_rpow, ← sqrt_eq_rpow] at this
    have b0 : 0 < b := by positivity
    grw [div_le_iff₀ (by positivity), ← this]; exact le_of_eq (by field_simp)
  refine (mean_rampDist_le T (Y := T.box c B N n δ t) (Y' := T.box c B N n δ (t - q * log 2)) (by fun_prop) (by fun_prop) (η := ε / 4) (fun ξ' o => ?_) h0
    (h' := (((n ^ 3 : ℕ) : ℝ) ^ A)⁻¹) (t' := t - q * log 2) ?_ p k).trans ?_
  · replace box := box n ten δ s plain ξ' (far.le.trans o)
    refine (mean_unit_le T m (by positivity) (fun t => (box t).1.trans (le_trans ?_ x)) (fun t => (box t).2.trans x) t q).trans ?_
    · gcongr; exact sqrt_le_iff.2 ⟨by simp, by norm_cast; nlinarith⟩
    · have : q ≤ b * log n := (Nat.ceil_lt_add_one (by positivity)).le.trans (by simp only [b]; linarith)
      have b0 : 0 < b := by positivity
      grw [this]; field_simp; norm_num
  · have : (n : ℝ) ^ (3 * A + 1) ≤ exp (q * log 2) := by
      rw [← log_le_iff_le_exp (by positivity), log_pow, ← div_le_iff₀ two]; exact le_trans (by simp [div_mul_eq_mul_div]) (Nat.le_ceil _)
    grw [neg_sub, sub_eq_add_neg, exp_add, ← this, hn, Nat.cast_pow, ← pow_mul, pow_succ]; field_simp; rfl
  · grw [thin _ _ fine _ ξ (cube.trans far) p (g.inertia_le_level n) k, pow_one, small]; linarith

end GaussianFoundations.SlidingFunctions.Box
