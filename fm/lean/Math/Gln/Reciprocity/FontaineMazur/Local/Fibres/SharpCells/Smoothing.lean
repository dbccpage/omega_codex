import Gln.Reciprocity.FontaineMazur.Local.Fibres.SharpCells.Barycentre
import Gln.Reciprocity.FontaineMazur.Local.Fibres.SharpCells.LipschitzCells
import Gln.Reciprocity.FontaineMazur.Fibres.MapsToJets

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice RealFiltration
open scoped NNReal CatZeroCone RealInnerProductSpace

namespace FontaineMazurTheory.Local

open Cover

namespace Step

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K} {M u₀ : ℝ}

theorem big (h : 1000 ≤ M) (a b : ℕ) (lt : a < b := by omega) : 1000 * M ^ a ≤ M ^ b := by
  grw [← pow_le_pow_right₀ (by linarith) (Nat.succ_le_of_lt lt), pow_succ']; gcongr

theorem small (h : 1000 ≤ M) (a b : ℕ) (lt : a < b := by omega) : 1000 * M⁻¹ ^ b ≤ M⁻¹ ^ a := by
  have := big h a b lt
  rw [inv_pow, inv_pow]; field_simp; linarith

theorem cancel (h : 1000 ≤ M) (a b : ℕ) : M ^ a * M⁻¹ ^ (a + b) = M⁻¹ ^ b := by
  rw [pow_add, inv_pow, mul_inv_cancel_left₀ (by positivity)]

theorem eventually_le_frequency (X₀ : ℝ) : ∀ᶠ X : Pt K in comap Pt.u atTop, X₀ ≤ X.freq :=
  (tendsto_exp_atTop.comp tendsto_comap).eventually_ge_atTop X₀

theorem abs_mean_sub_le (x y : RealFiltration G.Sub) : |x.mean - y.mean| ≤ dist x y := by
  refine abs_le_of_sq_le_sq ?_ dist_nonneg
  have := (sq_nonneg _).trans_eq (dist_translate_sq x y (-x.mean) (-y.mean))
  rw [mass_eq] at this
  linarith

theorem exists_centred {y : RealFiltration G.Sub} (h : IsMarkValue u₀ M y) (hM : 1000 ≤ M) :
    ∃ y', dist y y' ≤ 2 * M⁻¹ ^ 8 ∧ y'.IsBounded (M ^ 10) ∧ y'.mean = 0 ∧ HtLE y' (M ^ 200 * exp u₀) := by
  obtain ⟨y', near, bounded, htLE⟩ := h.approx (M ^ 8) (by linarith [big hM 0 8])
  have le := (abs_mean_sub_le y y').trans near
  rw [h.mean_eq, zero_sub] at le
  rw [← inv_pow] at near le
  refine ⟨y'.translate (-y'.mean), ?_, (Fibres.isBounded_translate bounded _).mono ?_, by rw [mean_translate]; ring,
    (htLE.translate _).mono (mul_le_mul_of_nonneg_right ?_ (exp_nonneg _))⟩
  · grw [dist_triangle y y', dist_translate]; linarith
  · linarith [big hM 9 10, big hM 0 9, small hM 0 8]
  · linarith [big hM 9 200, big hM 0 9]

theorem exists_isAmple : ∃ M₀ : ℝ, ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K}
    {T : Sites K Λ} {z : SimpleFunc (Pt K) (RealFiltration G.Sub)} {u₀ M : ℝ}, T.Curves G g → M₀ ≤ M → 1000 ≤ M →
    g.Doubling M → IsStepMarking g u₀ M z → ∀ a : ℝ, ∃ A ≤ 34 * M ^ 162, ∃ c : Fitted g z (u₀ - M) u₀ A,
      (∀ x, |x.u - a| ≤ 2 * M⁻¹ ^ 30 → c.total x = 0) ∧ ∫ x, c.gap x ≤ 7 * M⁻¹ ^ 30 ∧
      IsAmple {X | |(∫ v, T.weight ((strip (u₀ - M) u₀).indicator 1) X v) - M| ≤ M⁻¹ ^ 30 ∧
        ∫ v, T.weight c.gap X v ≤ 9 * M⁻¹ ^ 30} (M ^ 640 * exp u₀) (M⁻¹ ^ 40) := by
  obtain ⟨M₀, M₀_pos, primes⟩ := abs_integral_weight_strip_sub_le
  refine ⟨M₀, fun {K _ _ Λ G g T z u₀ M} 𝒞 le hM doubling h a => ?_⟩
  have pos n : 0 < M⁻¹ ^ n := by positivity
  have w0 := pos 30
  have w1 := small hM 0 30
  obtain ⟨c, B, avoids, hB, B0, intB, gap_le⟩ := exists_fitted (w := M⁻¹ ^ 30) h doubling (pos 80)
    (by linarith [small hM 30 80]) (by linarith) a
  replace intB : ∫ x, B x ≤ 4 * M⁻¹ ^ 79 := by rwa [← cancel hM 1 79, pow_one]
  have far {a b} {X : Pt K} (hab : a ≤ b) (hb : b ≤ u₀ + 1) (hX : M ^ 640 * exp u₀ ≤ X.freq) :
      |(∫ v, T.weight ((strip a b).indicator 1) X v) - (b - a)| ≤ M⁻¹ ^ 30 := by
    grw [primes T X hab, ← cancel hM 1 30, pow_one]
    gcongr
    have k := log_le_log (by positivity) hX
    rw [log_mul (by positivity) (by positivity), log_pow, Pt.freq, log_exp, log_exp] at k
    have : 1 ≤ log M := by rw [le_log_iff_exp_le (by positivity)]; linarith [exp_one_lt_three]
    rw [← le_log_iff_exp_le (pos _), log_pow, log_inv]
    push_cast at k ⊢; linarith
  have whole {X : Pt K} (hX : M ^ 640 * exp u₀ ≤ X.freq) := sub_sub_cancel u₀ M ▸ far c.le (by linarith) hX
  have int : ∫ x, c.gap x ≤ 7 * M⁻¹ ^ 30 := by
    grw [integral_mono c.isWeight_gap.integrable (hB.add (isWeight_strip ..)).integrable gap_le,
      integral_add' hB.integrable (integrable_strip ..), integral_indicator_one measurableSet_strip,
      volume_real_strip (by linarith)]
    linarith [small hM 30 79]
  refine ⟨_, le_of_eq (by field_simp), c, avoids, int, ?_, ?_, fun {u} hu => ?_⟩
  · exact (measurableSet_le ((T.measurable_integral_weight (isWeight_strip ..).measurable).sub_const M).abs
      measurable_const).inter (measurableSet_le (T.measurable_integral_weight c.isWeight_gap.measurable) measurable_const)
  · filter_upwards [eventually_le_frequency (M ^ 640 * exp u₀),
      (𝒞.tendsto_weight c.isDivisor_total).eventually_const_le (sub_lt_self _ w0)] with X hX k
    refine ⟨whole hX, ?_⟩
    have := (abs_le.1 (whole hX)).2
    clear hX
    linarith [c.integral_weight_gap T X, c.integral_gap]
  have markov := (mul_meas_ge_le_lintegral (T.measurable_integral_weight hB.measurable).ennreal_ofReal
    (.ofReal (M⁻¹ ^ 30))).trans (T.lintegral_integral_weight_le hB B0 (show u ≤ u + 1 by simp))
  rw [Measure.restrict_apply' measurableSet_strip] at markov
  rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 w0).ne' ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul w0.le]
  refine le_trans (mul_le_mul_right (measure_mono ?_) _)
    (markov.trans (ENNReal.ofReal_le_ofReal (by linarith only [intB, small hM 70 79, pos 79])))
  refine fun X ⟨m, out⟩ => ⟨ENNReal.ofReal_le_ofReal ?_, m⟩
  have hX := hu.trans (exp_le_exp.2 m.1)
  have k := integral_mono (c.isWeight_gap.integrable_weight T X) ((hB.add (isWeight_strip ..)).integrable_weight T X)
    (T.weight_mono X gap_le)
  rw [T.weight_add, integral_add' (hB.integrable_weight T X) (T.integrable_weight_strip ..)] at k
  have thin := far (a := min a u₀ - 3 * M⁻¹ ^ 30) (b := min a u₀ + 3 * M⁻¹ ^ 30) (by linarith only [w0])
    (by linarith only [w1, min_le_right a u₀]) hX
  linarith only [k, (abs_le.1 thin).2, w0, not_le.1 fun k => out ⟨whole hX, k⟩]

end Step

open Step

theorem exists_isSmoothing : ∃ M₀ : ℝ, ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K}
    {T : Sites K Λ} {z : SimpleFunc (Pt K) (RealFiltration G.Sub)} {u₀ M : ℝ}, T.Curves G g → M₀ ≤ M → g.Doubling M →
    IsStepMarking g u₀ M z → ∀ a : ℝ, ∃ (z' : Marking G g) (Z : Set (Pt K)), IsSmoothing T z z' Z u₀ M ∧
      ∀ i x, |x.u - a| ≤ 2 * M⁻¹ ^ 30 → z'.divisor i x = 0 := by
  obtain ⟨M₀, main⟩ := exists_isAmple
  refine ⟨max M₀ 1000, fun {K _ _ Λ G g T z u₀ M} 𝒞 le doubling h a => ?_⟩
  obtain ⟨le, hM⟩ := max_le_iff.1 le
  obtain ⟨A, hA, c, avoids, int, ample⟩ := main 𝒞 le hM doubling h a
  choose y near bounded mean htLE using fun i => exists_centred (h.value (c.steep.centre i)) hM
  have pos n : 0 < M⁻¹ ^ n := by positivity
  have w1 := small hM 0 30
  have gap_le : c.steep.gap ≤ c.gap := fun x => (c.gap_steep x).1
  have upper := (integral_mono c.steep.isWeight_gap.integrable c.isWeight_gap.integrable gap_le).trans int
  have lower := integral_nonneg (μ := volume) c.steep.gap_nonneg
  rw [Fitted.integral_gap] at upper lower
  obtain ⟨z', low, high, room, order, htLE', zero, mean', eta⟩ :=
    c.steep.exists_marking T (by linarith [big hM 0 10]) bounded mean htLE (by linarith)
  have span : z'.span ≤ 20 * M := by rw [Marking.span, low, high]; linarith
  have one := big hM 0 200
  have total X (m : |(∫ v, T.weight ((strip (u₀ - M) u₀).indicator 1) X v) - M| ≤ M⁻¹ ^ 30 ∧
      ∫ v, T.weight c.gap X v ≤ 9 * M⁻¹ ^ 30) : ∫ v, T.weight c.steep.total X v ≤ 2 * M ∧
      |-(2 * M ^ 10 * ∫ v, T.weight c.steep.total X v) - z'.mean| ≤ M⁻¹ ^ 19 := by
    have a := (integral_mono (c.steep.isWeight_gap.integrable_weight T X) (c.isWeight_gap.integrable_weight T X)
      (T.weight_mono X gap_le)).trans m.2
    have b := integral_nonneg (μ := volume) (T.weight_nonneg X c.steep.gap_nonneg)
    rw [Fitted.integral_weight_gap] at a b
    have := abs_le.1 m.1
    refine ⟨by linarith, ?_⟩
    have k : |(∫ x, c.steep.total x) - ∫ v, T.weight c.steep.total X v| ≤ 10 * M⁻¹ ^ 30 := by
      rw [abs_le]; constructor <;> linarith
    grw [mean', neg_sub_neg, ← mul_sub, abs_mul, k, abs_of_pos (by positivity)]
    linarith [cancel hM 10 20, small hM 19 20, pos 20]
  refine ⟨z', _, ⟨high, ⟨⟨by positivity, by positivity, fun i x => ?_, fun i => (order.lipschitz i).mono ?_⟩, ?_,
    (inv_le_one_of_one_le₀ (by linarith)).trans room, high ▸ htLE'⟩, fun X => ?_, ample, fun X m => ?_, fun X m => ?_⟩,
    fun i x hx => zero i x (by simp [c.total_steep, avoids x hx])⟩
  · linarith [order.le i x, big hM 10 200]
  · grw [hA]; linarith [big hM 172 200]
  · linarith [big hM 1 200]
  · refine Fibres.isBounded_of_le (by positivity) (le_trans (Fibres.const_mono ?_) (order.const_le_eta T X)) (z'.eta_le_zero T X)
    grw [span]; linarith [big hM 11 12, big hM 0 12]
  · have k := c.steep.dist_stepEta_le T X h near c.isWeight_gap c.gap_nonneg fun x => (c.gap_steep x).2
    grw [m.2, (total X m).1] at k
    rw [eta, RealFiltration.translate_translate, dist_comm, ← sub_eq_add_neg]
    refine (dist_triangle ..).trans ((add_le_add k ((Step.dist_translate ..).trans_le (total X m).2)).trans ?_)
    linarith [cancel hM 1 29, cancel hM 1 7, small hM 6 7, small hM 6 19, small hM 6 29, small hM 6 30, pos 6]
  · rw [eta, Step.mean_translate, mean_smul, mean_barycentre (c.steep.apart T X)]
    simpa only [mean, mul_zero, Finset.sum_const_zero, zero_add] using (total X m).2

end FontaineMazurTheory.Local
