import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.HoweMoore

noncomputable section
namespace SteinbergRankThree.Gauss.Count.Points
open Filter Topology MeasureTheory Set
open scoped MatrixGroups ENNReal Pointwise

structure Bump {X : Type} [TopologicalSpace X] (Θ : X → ℝ) : Prop where
  continuous : Continuous Θ
  compact : HasCompactSupport Θ
  nonneg (x) : 0 ≤ Θ x

theorem Bump.eventually_le {X : Type} [TopologicalSpace X] [Group X] [IsTopologicalGroup X] {Θ : X → ℝ} (b : Bump Θ) {η} (h : 0 < η) :
    ∃ U ∈ 𝓝 (1 : X), ∀ u ∈ U, ∀ v ∈ U, ∀ w, Θ w - η ≤ Θ (u * w * v) := by
  have := b.continuous
  have k := b.compact.eventually_forall_of_forall_eventually (x₀ := (1, 1))
    (P := fun (u : X × X) w => Θ w - η < Θ (u.1 * w * u.2)) fun w _ => ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
  rw [nhds_prod_eq] at k
  obtain ⟨U, n, k⟩ := eventually_prod_self_iff'.1 k
  refine ⟨U, n, fun u x v y w => ?_⟩
  by_cases m : w ∈ tsupport Θ
  · exact (k u x v y w m).le
  · linarith [image_eq_zero_of_notMem_tsupport m, b.nonneg (u * w * v)]

theorem exists_lt_lintegral_sub {X : Type} [MeasureSpace X] {Θ : X → ℝ} (m : Measurable Θ) {A} (h : A < ∫⁻ x, .ofReal (Θ x)) :
    ∃ η > 0, A < ∫⁻ x, .ofReal (Θ x - η) := by
  have := lintegral_tendsto_of_tendsto_of_monotone (μ := volume) (f := fun (n : ℕ) x => .ofReal (Θ x - 1 / (n + 1))) (F := fun x => .ofReal (Θ x))
    (fun _ => by fun_prop) (.of_forall fun x a b l => by dsimp only; gcongr)
    (.of_forall fun x => ENNReal.tendsto_ofReal (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (Θ x)))
  obtain ⟨n, l⟩ := (this.eventually_const_lt h).exists
  exact ⟨_, by positivity, l⟩

variable [Datum]

theorem le_lintegral {l} (h : Mixing l) {f : AllPlacesGroup₂ → ℝ≥0∞} (p : Γ.Periodic f) (m : Measurable f) {T : Set AllPlacesGroup₂} (t : MeasurableSet T) (v : volume T ≠ ⊤)
    {A} (lt : A < ∫⁻ x, f x ∂Γ.prob) : ∀ᶠ a in l, A * volume T ≤ ∫⁻ x in T, f (x * a) := by
  by_cases z : volume T = 0
  · simp [z]
  obtain ⟨M, lt⟩ : ∃ M : ℕ, A < ∫⁻ x, min (f x) M ∂Γ.prob := by
    rw [← lt_iSup_iff, ← lintegral_iSup (fun _ => by fun_prop) fun a b l x => by dsimp only; gcongr]
    simpa [← inf_iSup_eq, ENNReal.iSup_natCast] using lt
  have e (μ : Measure AllPlacesGroup₂) [IsFiniteMeasure μ] {f : AllPlacesGroup₂ → ℝ≥0∞} (m : Measurable f) : .ofReal (∫ x, (min (f x) M).toReal ∂μ) = ∫⁻ x, min (f x) M ∂μ := by
    rw [integral_toReal (by fun_prop) (by simp), ENNReal.ofReal_toReal]
    exact ne_top_of_le_ne_top (by simp [ENNReal.mul_eq_top]) (lintegral_mono fun _ => min_le_right ..)
  have := isFiniteMeasure_restrict.2 v
  have k := ENNReal.tendsto_ofReal (h (fun x => (min (f x) M).toReal) (T.indicator 1) (fun γ x => by simp only [p γ x]) (by fun_prop)
    ⟨M, fun x => by simpa using ENNReal.toReal_mono (by simp) (min_le_right (f x) M)⟩ ((integrable_indicator_iff t).2 (integrable_const 1)))
  have i (g : AllPlacesGroup₂ → ℝ) : ∫ x, g x * T.indicator 1 x = ∫ x in T, g x := by simp [← indicator_mul_right, integral_indicator t]
  simp only [i] at k
  rw [integral_indicator_one t, ENNReal.ofReal_mul' measureReal_nonneg, e _ m, ofReal_measureReal v] at k
  filter_upwards [k.eventually_const_le (ENNReal.mul_lt_mul_left z v lt)] with a l
  exact l.trans ((e _ (by fun_prop)).trans_le (lintegral_mono fun _ => min_le_left ..))

theorem return_displacement_equidistribution {l : Filter G} (h : Mixing (l.map (·, 1))) {I : Set SL(3, ℚ_[ℓ])} (c : IsCompact I) (o : IsOpen I) {Θ : G → ℝ} (b : Bump Θ)
    {T : Set G} (t : IsCompact T) {A} (lt : A < (∫⁻ g, .ofReal (Θ g)) * (volume I / volume Γ.domain)) :
    ∀ᶠ a in l, A * volume T ≤ ∫⁻ g in T, ∑' δ, .ofReal (Θ (g⁻¹ * Γ.toG δ * g * a)) * I.indicator 1 (Γ.toSL δ) := by
  have := b.continuous
  obtain ⟨η, pos, k⟩ := exists_lt_lintegral_sub this.measurable (ENNReal.div_lt_of_lt_mul lt)
  replace k := (ENNReal.div_lt_iff (.inl fun e => by simp [e] at lt) (.inr lt.ne_top)).1 k
  obtain ⟨U, n, u⟩ := b.eventually_le pos
  obtain ⟨B', n', i⟩ := compact_open_separated_mul_right c o subset_rfl
  obtain ⟨B, nB, sub, cB⟩ := local_compact_nhds (inv_mem_nhds_one _ n')
  let P (S : Set G) := ∀ᶠ a in l, A * volume S ≤ ∫⁻ g in S, ∑' δ, .ofReal (Θ (g⁻¹ * Γ.toG δ * g * a)) * I.indicator 1 (Γ.toSL δ)
  have near (z : G) {S} (m : MeasurableSet S) (s : S ⊆ T) (w : ∀ g ∈ S, g⁻¹ * z ∈ U) : P S := by
    have mI : Measurable (I.indicator (1 : SL(3, ℚ_[ℓ]) → ℝ≥0∞)) := measurable_one.indicator o.measurableSet
    have mΘ : Measurable fun g => ENNReal.ofReal (Θ (z⁻¹ * g) - η) := by fun_prop
    let F (x : AllPlacesGroup₂) := ENNReal.ofReal (Θ (z⁻¹ * x.1) - η) * I.indicator 1 x.2
    have mF : Measurable F := (mΘ.comp measurable_fst).mul (mI.comp measurable_snd)
    refine (le_lintegral h (f := fun x => ∑' γ, F (Γ.diag γ * x)) (A := A)
      (fun γ x => by simpa only [Equiv.coe_mulRight, map_mul, mul_assoc] using (Equiv.mulRight γ).tsum_eq fun γ => F (Γ.diag γ * x))
      (.tsum fun γ => mF.comp (measurable_const_mul _)) (m.prod cB.measurableSet)
      (measure_ne_top_of_subset (prod_mono_left s) (t.prod cB).measure_ne_top) ?_ |> eventually_map.1).mono fun a l => ?_
    · rw [Γ.lintegral_tsum mF, show ∫⁻ x, F x = _ from lintegral_prod_mul mΘ.aemeasurable mI.aemeasurable, lintegral_indicator_one o.measurableSet,
        lintegral_mul_left_eq_self fun g => ENNReal.ofReal (Θ g - η)]
      rwa [mul_comm, mul_assoc]
    rw [← ENNReal.mul_le_mul_iff_left (Measure.measure_pos_of_mem_nhds volume nB).ne' cB.measure_ne_top, mul_assoc, ← Measure.prod_prod,
      ← setLIntegral_one B, ← lintegral_prod_mul (Measurable.tsum fun _ => by fun_prop).aemeasurable aemeasurable_const, Measure.prod_restrict]
    refine l.trans (setLIntegral_mono' (m.prod cB.measurableSet) fun x r => ?_)
    rw [mul_one]
    refine ENNReal.tsum_le_tsum fun δ => mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (indicator_apply_le' (fun j => ?_) (by simp))
    · simpa [mul_assoc] using u _ (w _ r.1) 1 (mem_of_mem_nhds n) (z⁻¹ * Γ.toG δ * x.1 * a)
    · rw [indicator_of_mem (by simpa using i (mul_mem_mul j (mem_inv.1 (sub r.2))))]; rfl
  obtain ⟨Z, cover⟩ := t.elim_finite_subcover (fun z => (·⁻¹ * z) ⁻¹' interior U) (fun _ => isOpen_interior.preimage (by fun_prop))
    fun g _ => mem_iUnion.2 ⟨g, by simpa using mem_interior_iff_mem_nhds.2 n⟩
  suffices ∀ S ⊆ T, MeasurableSet S → S ⊆ ⋃ z ∈ Z, (·⁻¹ * z) ⁻¹' interior U → P S from this T subset_rfl t.measurableSet cover
  clear cover
  induction Z using Finset.cons_induction with
  | empty => simp +contextual [P]
  | cons z Z _ ih =>
    intro S s m w
    have v : MeasurableSet ((·⁻¹ * z) ⁻¹' interior U) := (isOpen_interior.preimage (by fun_prop)).measurableSet
    filter_upwards [near z (m.inter v) (inter_subset_left.trans s) fun _ r => interior_subset r.2,
      ih _ (sdiff_subset.trans s) (m.diff v) (sdiff_subset_iff.2 (by simpa using w))] with a x y
    rw [← measure_inter_add_sdiff S v, ← lintegral_inter_add_sdiff _ S v, mul_add]
    exact add_le_add x y

end SteinbergRankThree.Gauss.Count.Points
