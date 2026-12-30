import Gln.GaussianModel.RankTwo.BaseField.Windows

noncomputable section
namespace RankTwoForms
open Filter Topology MeasureTheory Set

theorem finite_frob {O : Set Posn} (b : Bornology.IsBounded O) (t : Posn) : {p : RayPrime | p.frob - t ∈ O}.Finite :=
  b.image_fst.bddAbove.elim fun y h => (eventually_cofinite.1 (tendsto_log_prime.eventually_gt_atTop (y + t.1))).subset fun p m => by simpa using h ⟨_, m, rfl⟩

private theorem tendsto_real (f : Posn → ℝ) (c : Continuous f) (k : HasCompactSupport f) :
    Tendsto (fun t : ℝ => ∑' p : RayPrime, Real.log p / p * f (p.frob - (t, 0))) atTop (𝓝 (∫ z, f z)) := by
  let g (a : RayClass) (z : ℝ × (Fin datum.d → UnitAddCircle)) := f (z.1, z.2, a)
  have lim := tendsto_finsetSum .univ fun a _ => datum.equidistributed (fun i => (RayClass.equiv a i).val) (g a) (fun _ => ZMod.val_lt _) (by fun_prop)
    (.intro (k.image (continuous_fst.prodMk continuous_snd.fst)) fun z n => image_eq_zero_of_notMem_tsupport (f := f) fun m => n ⟨_, m, rfl⟩)
  have int : ∫ z, f z = ∑ a, (∫ z, g a z) / ∏ i, (datum.ord i : ℝ) := by
    have m := volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := Fin datum.d → UnitAddCircle) (γ₁ := RayClass)
    have : (volume : Measure Posn).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure ..
    refine (m.integral_comp' f).symm.trans ((integral_prod_symm _ (m.integrable_comp_of_integrable (c.integrable_of_hasCompactSupport k))).trans ?_)
    rw [integral_fintype .of_finite]
    exact Finset.sum_congr rfl fun a _ => by rw [div_eq_inv_mul]; exact congrArg (· * _) (by simp [Measure.real, RayClass.volume_eq, RayClass.card_eq])
  rw [int]
  refine lim.congr fun t => .trans (b := ∑ a, ∑' p : RayPrime, if p.frob.2.2 = a then Real.log p / p * f (p.frob - (t, 0)) else 0)
    (Finset.sum_congr rfl fun a _ => ?_) ?_
  · rw [← RayPrime.equiv.tsum_eq]
    refine tsum_congr fun p => ?_
    have e i : (RayClass.equiv p.frob.2.2 i).val = p.natCls i := (congrArg ZMod.val (Int.cast_natCast _)).trans (ZMod.val_natCast_of_lt (p.natCls_lt i))
    rw [show (RayPrime.equiv p).1.asIdeal.absNorm = p.1 from p.norm_eq]
    refine ite_congr (propext ⟨fun h => funext fun i => ZMod.val_injective _ ((e i).trans (congrFun h i)), fun h => h ▸ (funext e).symm⟩) ?_ fun _ => rfl
    rintro rfl
    exact congrArg (_ * f ·) (Prod.ext rfl (sub_zero p.frob.2).symm)
  rw [← Summable.tsum_finsetSum fun a _ => summable_of_hasFiniteSupport ((finite_frob k.isBounded (t, 0)).subset fun p n =>
    subset_tsupport f (right_ne_zero_of_mul (ite_ne_right_iff.1 n).2))]
  simp

theorem tendsto_frob (f : Posn → ℝ) (c : Continuous f) (k : HasCompactSupport f) :
    Tendsto (fun t : Posn => ∑' p : RayPrime, Real.log p / p * f (p.frob - t)) (comap Prod.fst atTop) (𝓝 (∫ z, f z)) := by
  have : (volume : Measure Posn).IsAddLeftInvariant := Measure.prod.instIsAddLeftInvariant
  have : BorelSpace Posn := inferInstance
  have : ContinuousAdd Posn := inferInstance
  refine (tendsto_iff_ultrafilter ..).2 fun 𝒰 l => ?_
  obtain ⟨x, -, lim⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map Prod.snd) (by simp)
  have main : Tendsto (fun t : Posn => ∑' p : RayPrime, Real.log p / p * f (p.frob - (t.1, x))) 𝒰 (𝓝 (∫ z, f z)) := by
    rw [← integral_sub_right_eq_self f (0, x)]
    have := tendsto_real (f ∘ Homeomorph.subRight ((0, x) : Posn)) (c.comp (map_continuous _)) (k.comp_homeomorph _)
    exact (this.comp (tendsto_comap.mono_left l)).congr fun t => by simp [sub_sub]
  obtain ⟨R, supp⟩ := k.isBounded.subset_ball 0
  have eq (t : Posn) : ∑' p : RayPrime, Real.log p / p * f (p.frob - t) = ∑ p ∈ primesIn (2 * R) (t.1 - R), Real.log p / p * f (p.frob - t) :=
    tsum_eq_sum fun p n => mul_eq_zero_of_right _ <| image_eq_zero_of_notMem_tsupport fun m => n <| by
      have := (norm_fst_le _).trans_lt (mem_ball_zero_iff.1 (supp m))
      simp [abs_lt] at this ⊢; constructor <;> linarith
  refine main.congr_dist (Metric.tendsto_nhds.2 fun ε e => ?_)
  obtain ⟨η, pos, small⟩ := exists_pos_mul_lt e (fldDeg * Real.log 4 * Real.exp (2 * R))
  obtain ⟨δ, d, near⟩ := Metric.uniformContinuous_iff.1 (k.uniformContinuous_of_continuous c) η pos
  filter_upwards [(Metric.tendsto_nhds (u := Prod.snd) (f := (𝒰 : Filter Posn))).1 lim δ d] with t h
  grw [dist_zero_right, Real.norm_of_nonneg dist_nonneg, eq, eq, ← small, ← sum_primesIn_le _ (t.1 - R), Finset.sum_mul]
  refine dist_sum_sum_le_of_le _ fun p _ => ?_
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (weight_pos p)]
  exact mul_le_mul_of_nonneg_left (near (by rw [dist_sub_left]; simpa [Prod.dist_eq, dist_comm] using h)).le (weight_pos p).le

theorem tendsto_indicator {ι Y : Type} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [μ.Regular]
    {l : Filter ι} {x : ι → RayPrime → Y} (fin : ∀ i S, IsCompact S → (x i ⁻¹' S).Finite)
    (h : ∀ f : Y → ℝ, Continuous f → HasCompactSupport f → Tendsto (fun i => ∑' v : RayPrime, Real.log v / v * f (x i v)) l (𝓝 (∫ u, f u ∂μ)))
    {O : Set Y} (b : Bornology.IsBounded O) (null : μ (frontier O) = 0) :
    Tendsto (fun i => ∑' v : RayPrime, Real.log v / v * O.indicator 1 (x i v)) l (𝓝 (μ.real O)) := by
  have sum (i) {f : Y → ℝ} (k : HasCompactSupport f) : Summable fun v : RayPrime => Real.log v / v * f (x i v) :=
    summable_of_hasFiniteSupport ((fin i _ k).subset fun _ n => subset_tsupport f (right_ne_zero_of_mul n))
  have supp : HasCompactSupport (O.indicator (1 : Y → ℝ)) := .intro b.isCompact_closure fun _ n => indicator_of_notMem (mt (subset_closure ·) n) _
  have between {S U : Set Y} (k : IsCompact S) (o : IsOpen U) (sub : S ⊆ U) (fin : μ U ≠ ⊤) : ∃ f : Y → ℝ, Continuous f ∧ HasCompactSupport f ∧
      S.indicator 1 ≤ f ∧ f ≤ U.indicator 1 ∧ μ.real S ≤ ∫ u, f u ∂μ ∧ ∫ u, f u ∂μ ≤ μ.real U := by
    obtain ⟨f, one, zero, supp, m⟩ := exists_continuous_one_zero_of_isCompact k o.isClosed_compl (disjoint_compl_right_iff_subset.2 sub)
    have a : S.indicator 1 ≤ ⇑f := indicator_le' (fun _ k => (one k).ge) fun u _ => (m u).1
    have b : ⇑f ≤ U.indicator 1 := le_indicator (fun u _ => (m u).2) fun _ k => (zero k).le
    have i : Integrable f μ := f.2.integrable_of_hasCompactSupport supp
    rw [← integral_indicator_one k.measurableSet, ← integral_indicator_one o.measurableSet]
    exact ⟨f, f.2, supp, a, b, integral_mono ((integrableOn_const k.measure_ne_top).integrable_indicator k.measurableSet) i a,
      integral_mono i ((integrableOn_const fin).integrable_indicator o.measurableSet) b⟩
  refine tendsto_order.2 ⟨fun a lt => ?_, fun a lt => ?_⟩
  · obtain neg | pos := lt_or_ge a 0
    · exact .of_forall fun _ => neg.trans_le (tsum_nonneg fun p => mul_nonneg (weight_pos p).le (indicator_nonneg (fun _ _ => zero_le_one) _))
    obtain ⟨S, sub, k, lt⟩ := isOpen_interior.exists_lt_isCompact
      (((ENNReal.ofReal_lt_iff_lt_toReal pos b.measure_lt_top.ne).2 lt).trans_eq (measure_interior_of_null_frontier null).symm)
    obtain ⟨f, c, s, -, le, i, -⟩ := between k isOpen_interior sub (b.subset interior_subset).measure_lt_top.ne
    filter_upwards [(h f c s).eventually_const_lt (((ENNReal.ofReal_lt_iff_lt_toReal pos k.measure_ne_top).1 lt).trans_le i)] with i lt
    refine lt.trans_le ((sum i s).tsum_le_tsum (fun v => ?_) (sum i supp))
    gcongr; exact (le _).trans (indicator_le_indicator_of_subset interior_subset zero_le_one _)
  · obtain ⟨U, sub, o, lt⟩ := (closure O).exists_isOpen_lt_of_lt _
      ((measure_closure_of_null_frontier null).trans_lt ((ENNReal.lt_ofReal_iff_toReal_lt b.measure_lt_top.ne).2 lt))
    obtain ⟨f, c, s, le, -, -, i⟩ := between b.isCompact_closure o sub lt.ne_top
    filter_upwards [(h f c s).eventually_lt_const (i.trans_lt (ENNReal.toReal_lt_of_lt_ofReal lt))] with i lt
    refine lt.trans_le' ((sum i supp).tsum_le_tsum (fun v => ?_) (sum i s))
    gcongr; exact (indicator_le_indicator_of_subset subset_closure zero_le_one _).trans (le _)

theorem tendsto_frob_set {O : Set Posn} (b : Bornology.IsBounded O) (null : volume (frontier O) = 0) {s : Posn → Finset RayPrime}
    (h : ∀ t p, p ∈ s t ↔ p.frob - t ∈ O) : Tendsto (fun t => ∑ p ∈ s t, Real.log p / p) (comap Prod.fst atTop) (𝓝 (volume.real O)) :=
  have : (volume : Measure Posn).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure ..
  have : (volume : Measure Posn).Regular := .of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  (tendsto_indicator (x := fun t p => p.frob - t) (fun t _ k => finite_frob k.isBounded t) tendsto_frob b null).congr fun t =>
    (tsum_eq_sum (s := s t) fun p n => by simp [(h t p).not.1 n]).trans (Finset.sum_congr rfl fun p m => by simp [(h t p).1 m])

end RankTwoForms
