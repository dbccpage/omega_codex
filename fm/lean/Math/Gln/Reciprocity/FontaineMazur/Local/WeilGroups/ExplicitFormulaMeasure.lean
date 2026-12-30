import Gln.Reciprocity.FontaineMazur.WeilPairing.Conductor.DedekindExplicitFormula

noncomputable section

open MeasureTheory Real Set Filter Topology Metric
open scoped ENNReal ContDiff

namespace FontaineMazurTheory.Local.Groups

open Weil

variable {μ ν : Measure ℝ} {C U s : Set ℝ} {D : ℝ → ℝ} {a : ℕ → ℝ} {c t r : ℝ}

theorem exists_test_between (hC : IsCompact C) (hU : IsOpen U) (sub : C ⊆ U) :
    ∃ D, IsTest D ∧ 0 ≤ D ∧ D ≤ 1 ∧ (∀ t ∈ C, D t = 1) ∧ tsupport D ⊆ U := by
  obtain ⟨O, hO, first, second, compact⟩ := exists_open_between_and_isCompact_closure hC hU sub
  obtain ⟨D, smooth, range, rfl, one⟩ := exists_contMDiff_support_eq_eq_one_iff (modelWithCornersSelf ℝ ℝ) (n := ⊤) hO hC.isClosed first
  exact ⟨D, ⟨smooth.contDiff, compact⟩, fun t => (range ⟨t, rfl⟩).1, fun t => (range ⟨t, rfl⟩).2, fun t => (one t).1, second⟩

theorem measure_le_lintegral_test (hC : MeasurableSet C) (one : ∀ t ∈ C, D t = 1) : μ C ≤ ∫⁻ t, .ofReal (D t) ∂μ := by
  rw [← lintegral_indicator_one hC]
  exact lintegral_mono (indicator_le fun t ht => by simp [one t ht])

theorem lintegral_test_le (le : D ≤ 1) (sub : tsupport D ⊆ U) : ∫⁻ t, .ofReal (D t) ∂μ ≤ μ U :=
  lintegral_le_meas (fun t => ENNReal.ofReal_le_one.2 (le t)) fun t ht => by
    simp [image_eq_zero_of_notMem_tsupport fun h => ht (sub h)]

theorem measure_le_of_testFunctions (hU : IsOpen U)
    (h : ∀ D, IsTest D → 0 ≤ D → tsupport D ⊆ U → ∫⁻ t, .ofReal (D t) ∂μ ≤ ∫⁻ t, .ofReal (D t) ∂ν) : μ U ≤ ν U := by
  refine le_of_forall_lt fun x lt => ?_
  obtain ⟨C, sub, compact, lt⟩ := ((Measure.InnerRegularWRT.isCompact_isClosed μ).trans
    (.of_pseudoMetrizableSpace μ)) hU x lt
  obtain ⟨D, test, nonneg, le, one, sub⟩ := exists_test_between compact hU sub
  exact lt.trans_le <| (measure_le_lintegral_test compact.measurableSet one).trans <|
    (h D test nonneg sub).trans (lintegral_test_le le sub)

def HasTerms (f : (ℝ → ℝ) → ℝ) (ν : Measure ℝ) : Prop :=
  ∀ D, IsTest D → 0 ≤ D → tsupport D ⊆ Ioi 0 → ∫⁻ t, .ofReal (D t) ∂ν = .ofReal (f D)

theorem HasTerms.ne_top {f} (h : HasTerms f ν) (hC : IsCompact C) (sub : C ⊆ Ioi 0) : ν C ≠ ⊤ := by
  obtain ⟨D, test, nonneg, -, one, sub⟩ := exists_test_between hC isOpen_Ioi sub
  exact ne_top_of_le_ne_top ((h D test nonneg sub).trans_ne ENNReal.ofReal_ne_top)
    (measure_le_lintegral_test hC.measurableSet one)

theorem HasTerms.measure_le {f} (terms : HasTerms f ν)
    (h : ∀ D, IsTest D → 0 ≤ D → tsupport D ⊆ Ioi 0 → ∫⁻ t, .ofReal (D t) ∂μ ≤ .ofReal (f D))
    (sub : s ⊆ Ioi 0) : μ s ≤ ν s := by
  have cover : s ⊆ ⋃ n : ℕ, s ∩ Ioo (1 / (n + 1) : ℝ) n := fun x hx => mem_iUnion.2 <|
    ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (sub hx))).and
      (tendsto_natCast_atTop_atTop.eventually_gt_atTop x)).exists.imp fun _ m => ⟨hx, m⟩
  refine (measure_mono cover).trans ?_
  rw [Monotone.measure_iUnion fun _ _ le => by gcongr]
  refine iSup_le fun n => le_trans ?_ (Measure.restrict_apply_le (Ioo (1 / (n + 1) : ℝ) n) s)
  have pos : Icc (1 / (n + 1) : ℝ) n ⊆ Ioi 0 := fun x hx => Nat.one_div_pos_of_nat.trans_le hx.1
  have := isFiniteMeasure_restrict.2 (measure_ne_top_of_subset Ioo_subset_Icc_self (terms.ne_top isCompact_Icc pos))
  rw [s.measure_eq_iInf_isOpen (ν.restrict _)]
  refine le_iInf₂ fun U le => le_iInf fun hU => ?_
  grw [Measure.restrict_apply hU.measurableSet, le]
  refine measure_le_of_testFunctions (hU.inter isOpen_Ioo) fun D a b c => ?_
  have c := c.trans (inter_subset_right.trans (Ioo_subset_Icc_self.trans pos))
  exact (h D a b c).trans (terms D a b c).ge

def archDensity (c t : ℝ) : ℝ := (1 - exp (-2 * t))⁻¹ - c * (1 + exp (-t))⁻¹

@[fun_prop] theorem measurable_archDensity (c : ℝ) : Measurable (archDensity c) := by unfold archDensity; fun_prop

theorem archDensity_eq (pos : 0 < t) : archDensity c t = 2⁻¹ * (1 - exp (-t))⁻¹ + (2⁻¹ - c) * (1 + exp (-t))⁻¹ := by
  have : 0 < 1 - exp (-t) := by simpa
  rw [archDensity, show 1 - exp (-2 * t) = (1 - exp (-t)) * (1 + exp (-t)) by
    rw [show -2 * t = -t + -t by ring, exp_add]; ring]
  field

theorem archDensity_nonneg (le : c ≤ 2⁻¹) (pos : 0 < t) : 0 ≤ archDensity c t := by
  have : 0 < 1 - exp (-t) := by simpa
  have := sub_nonneg.2 le
  rw [archDensity_eq pos]
  positivity

theorem archDensity_le_two (le : 1 ≤ t) : archDensity 0 t ≤ 2 := by
  have : exp (-2 * t) ≤ 2⁻¹ := by
    rw [neg_mul, exp_neg]
    gcongr
    linarith [add_one_le_exp (2 * t)]
  rw [archDensity, zero_mul, sub_zero]
  exact inv_le_of_inv_le₀ two_pos (by linarith)

def termMeasure (a : ℕ → ℝ) (c : ℝ) : Measure ℝ :=
  (.sum fun n => ENNReal.ofReal (a n) • .dirac (log n)) + volume.withDensity fun t => .ofReal (archDensity c t)

theorem lintegral_termMeasure (a0 : ∀ n, 0 ≤ a n) (le : c ≤ 2⁻¹) (hD : IsTest D) (nonneg : 0 ≤ D) (sub : tsupport D ⊆ Ioi 0) :
    ∫⁻ t, .ofReal (D t) ∂termMeasure a c =
      .ofReal ((∑' n, a n * Conductor.bothWays D n) + archTerm D 0 - c * Zeta.signTerm D) := by
  have zero {t} (h : t ≤ 0) : D t = 0 := image_eq_zero_of_notMem_tsupport fun m => (sub m).not_ge h
  have cont := hD.contDiff.continuous
  have int {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0)) : Integrable fun t => g t * D t :=
    (integrableOn_iff_integrable_of_support_subset fun t ht => subset_tsupport D (right_ne_zero_of_mul ht)).1
      (((hg.mono sub).mul cont.continuousOn).integrableOn_compact hD.hasCompactSupport)
  have whole (g : ℝ → ℝ) : ∫ t in Ioi 0, g t * D t = ∫ t, g t * D t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by rw [zero (not_lt.1 ht), mul_zero]
  have c₁ : ContinuousOn (fun t => (1 - exp (-2 * t))⁻¹) (Ioi 0) :=
    .inv₀ (by fun_prop) fun t ht => (sub_pos.2 (by simpa using ht)).ne'
  have c₂ : ContinuousOn (fun t => (1 + exp (-t))⁻¹) (Ioi 0) := .inv₀ (by fun_prop) fun t _ => by positivity
  have arch : archTerm D 0 = ∫ t, (1 - exp (-2 * t))⁻¹ * D t := by
    rw [← whole, archTerm, zero le_rfl, exp_zero, one_mul, mul_zero, zero_add]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by simp [zero (neg_nonpos.2 (le_of_lt ht)), div_eq_inv_mul]
  have sign : Zeta.signTerm D = ∫ t, (1 + exp (-t))⁻¹ * D t := by
    rw [← whole]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by simp [zero (neg_nonpos.2 (le_of_lt ht))]
  have both : archTerm D 0 - c * Zeta.signTerm D = ∫ t, archDensity c t * D t := by
    rw [arch, sign, ← integral_const_mul, ← integral_sub (int c₁) ((int c₂).const_mul c)]
    simp only [archDensity, sub_mul, mul_assoc]
  have pos (t) : 0 ≤ archDensity c t * D t :=
    (le_or_gt t 0).elim (fun h => by simp [zero h]) fun h => mul_nonneg (archDensity_nonneg le h) (nonneg t)
  have terms (n) := mul_nonneg (a0 n) (Conductor.bothWays_nonneg nonneg n)
  rw [add_sub_assoc, both, ENNReal.ofReal_add (tsum_nonneg terms) (integral_nonneg pos),
    ENNReal.ofReal_tsum_of_nonneg terms (Conductor.summable_bothWays hD a),
    ofReal_integral_eq_lintegral_ofReal (int (g := archDensity c) (c₁.sub (continuousOn_const.mul c₂))) (.of_forall pos),
    termMeasure, lintegral_add_measure, lintegral_sum_measure,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  simp [Conductor.bothWays, zero (neg_nonpos.2 (log_natCast_nonneg _)), ENNReal.ofReal_mul' (nonneg _)]

theorem hasTerms_base : HasTerms (pairing · 0) (termMeasure ArithmeticFunction.vonMangoldt 0) := fun D hD nonneg sub => by
  rw [lintegral_termMeasure (fun _ => ArithmeticFunction.vonMangoldt_nonneg) (by norm_num) hD nonneg sub]
  simp [pairing, finiteTerm, Conductor.bothWays]

section

open Module NumberField

variable (F : Type) [Field F] [NumberField F]

def complexShare : ℝ := InfinitePlace.nrComplexPlaces F / finrank ℚ F

theorem complexShare_mem : complexShare F ∈ Icc 0 2⁻¹ := by
  refine ⟨by unfold complexShare; positivity, ?_⟩
  rw [complexShare, div_le_iff₀ (mod_cast finrank_pos), ← InfinitePlace.card_add_two_mul_card_eq_rank F]
  push_cast
  linarith [(InfinitePlace.nrRealPlaces F).cast_nonneg (α := ℝ)]

def fieldMeasure : Measure ℝ := termMeasure (fun n => NumberField.vonMangoldt F n / finrank ℚ F) (complexShare F)

theorem fieldPairing_div (D : ℝ → ℝ) : Zeta.fieldPairing F D / finrank ℚ F =
    (∑' n, NumberField.vonMangoldt F n / finrank ℚ F * Conductor.bothWays D n) + archTerm D 0 -
      complexShare F * Zeta.signTerm D - logRootDiscr F * D 0 := by
  have pos : (0 : ℝ) < finrank ℚ F := mod_cast finrank_pos
  simp only [Zeta.fieldPairing, div_mul_eq_mul_div, tsum_div_const, ← Conductor.bothWays.eq_1, complexShare, logRootDiscr]
  field

theorem hasTerms_field : HasTerms (Zeta.fieldPairing F · / finrank ℚ F) (fieldMeasure F) := fun D hD nonneg sub => by
  rw [fieldMeasure, lintegral_termMeasure (fun n => div_nonneg (field_vonMangoldt_nonneg F n) (by positivity))
    (complexShare_mem F).2 hD nonneg sub]
  simp [fieldPairing_div, image_eq_zero_of_notMem_tsupport fun m => lt_irrefl (0 : ℝ) (sub m)]

theorem fieldPairing_div_of_small (sub : tsupport D ⊆ ball 0 (log 2)) : Zeta.fieldPairing F D / finrank ℚ F =
    archTerm D 0 - complexShare F * Zeta.signTerm D - logRootDiscr F * D 0 := by
  have zero {t} (le : log 2 ≤ |t|) : D t = 0 := image_eq_zero_of_notMem_tsupport fun m => le.not_gt (by simpa using sub m)
  have each (n : ℕ) : NumberField.vonMangoldt F n / finrank ℚ F * Conductor.bothWays D n = 0 := by
    obtain lt | le := lt_or_ge n 2
    · rw [le_antisymm ((NumberField.vonMangoldt_le F n).trans (by interval_cases n <;> simp)) (field_vonMangoldt_nonneg F n)]
      simp
    · have : log 2 ≤ |log n| := (log_le_log two_pos (mod_cast le)).trans (le_abs_self _)
      simp [Conductor.bothWays, zero this, zero (t := -log n) (by simpa)]
  simp only [fieldPairing_div, each, tsum_zero, zero_add]

end

theorem signTerm_le_of_small (nonneg : 0 ≤ D) (le : D ≤ 1) (pos : 0 < r) (sub : tsupport D ⊆ ball 0 r) :
    Zeta.signTerm D ≤ r * 2 := by
  have zero {t} (le : r ≤ |t|) : D t = 0 := image_eq_zero_of_notMem_tsupport fun m => le.not_gt (by simpa using sub m)
  refine (Conductor.signTerm_le (g := (Ioo 0 r).indicator fun _ => 2) nonneg
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo).integrableOn fun v hv => ?_).trans ?_
  · obtain lt | ge := lt_or_ge v r
    · rw [indicator_of_mem (mem_Ioo.2 ⟨hv, lt⟩)]
      linarith [show D v ≤ 1 from le v, mul_le_one₀ (exp_le_one_iff.2 (neg_nonpos.2 hv.le)) (nonneg (-v)) (le (-v))]
    · have := ge.trans (le_abs_self v)
      simp [zero this, zero (t := -v) (by simpa), ge]
  · simp [inter_eq_left.2 Ioo_subset_Ioi_self, pos.le]

theorem termMeasure_singleton {n : ℕ} (lt : 1 < n) : termMeasure a c {log n} = .ofReal (a n) := by
  rw [termMeasure, Measure.add_apply, measure_singleton (μ := volume.withDensity _), add_zero,
    Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single n]
  · simp
  · intro m ne
    have : log m ≠ log n := fun e => by
      obtain rfl | pos := m.eq_zero_or_pos
      · exact (log_pos (x := n) (mod_cast lt)).ne (by simpa using e)
      · exact ne (Nat.cast_injective (log_injOn_pos (mem_Ioi.2 (by positivity)) (mem_Ioi.2 (by positivity)) e))
    simp [this]

def primePowers : Set ℝ := {t | ∃ p j : ℕ, p.Prime ∧ 0 < j ∧ t = j * log p}

theorem countable_primePowers : primePowers.Countable :=
  (countable_range fun i : ℕ × ℕ => i.2 * log i.1).mono (by rintro _ ⟨p, j, _, _, e⟩; exact ⟨(p, j), e.symm⟩)

theorem termMeasure_diff (le : ∀ n, a n ≤ ArithmeticFunction.vonMangoldt n) (s : Set ℝ) :
    termMeasure a c (s \ primePowers) = ∫⁻ t in s, .ofReal (archDensity c t) := by
  rw [termMeasure, Measure.add_apply, measure_diff_null (countable_primePowers.measure_zero (volume.withDensity _)),
    withDensity_apply', Measure.sum_apply_eq_zero.2, zero_add]
  intro n
  by_cases h : IsPrimePow n
  · obtain ⟨p, j, hp, pos, rfl⟩ := (isPrimePow_nat_iff n).1 h
    have : j * log p ∈ primePowers := ⟨p, j, hp, pos, rfl⟩
    simp [this]
  · simp [ENNReal.ofReal_of_nonpos ((le n).trans (ArithmeticFunction.vonMangoldt_eq_zero_iff.2 h).le)]

end FontaineMazurTheory.Local.Groups
