import Gln.GaussianModel.QuaternionForms.Spectral.Baire.RegularMeasures

set_option linter.unusedSectionVars false

noncomputable section
namespace QuaternionForms
open Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal CompactlySupported

variable {X Y Z T : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [MeasurableSpace T]
variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]

instance regular_mix [MeasurableSpace X] (μ : Measure X) (κ : X → Measure Y) : (mix μ κ).Regular := by
  unfold mix; split
  · next h => exact h.choose_spec.1
  · infer_instance

theorem isKernel_dirac {f : X → Y} (c : Continuous f) : IsKernel fun x => Measure.dirac (f x) :=
  ⟨fun _ => regular_dirac _, ⟨1, by simp⟩, fun d => by simpa using d.baire.comp_continuous c⟩

theorem isKernel_const (ν : Measure Y) [ν.Regular] : IsKernel fun _ : X => ν :=
  ⟨fun _ => ‹_›, ⟨(ν univ).toNNReal, by simp⟩, fun _ => measurable_const⟩

omit [T2Space Y] in
theorem Baire.exists_rising {f : Y → ℝ} (c : Continuous f) : ∃ u : ℕ → Y → ℝ, (∀ n, Continuous (u n)) ∧ 0 ≤ u ∧ Monotone u ∧
    ∀ μ : Measure Y, μ {y | 0 < f y} = ⨆ n, ∫⁻ y, .ofReal (u n y) ∂μ := by
  have m : Monotone fun (n : ℕ) y => min 1 (n * max (f y) 0) := fun i j l y => by dsimp; gcongr
  refine ⟨_, by fun_prop, fun n y => by dsimp; positivity, m, fun μ => ?_⟩
  rw [← lintegral_iSup (by fun_prop) fun i j l y => ENNReal.ofReal_le_ofReal (m l y),
    ← lintegral_indicator_one (isOpen_lt continuous_const c).measurableSet]
  refine lintegral_congr fun y => ?_
  rcases le_or_gt (f y) 0 with p | p
  · simp [p]
  · obtain ⟨n, h⟩ := exists_nat_ge (1 / f y)
    rw [div_le_iff₀ p] at h
    exact le_antisymm (le_iSup_of_le n (by simp [p, p.le, h])) (by simp [p])

namespace IsKernel
variable {κ κ' : X → Measure Y} {η : Y → Measure Z}

theorem lintegral_ofReal (k : IsKernel κ) {u : Y → ℝ} (c : Continuous u) (p : 0 ≤ u) (x : X) :
    ∫⁻ y, .ofReal (u y) ∂κ x = .ofReal (∫ y, u y ∂κ x) :=
  have := k.regular x; (ofReal_integral_eq_lintegral_ofReal (Baire.integrable c) (.of_forall p)).symm

theorem baire_ofReal (k : IsKernel κ) {u : Y → ℝ} (c : Continuous u) (p : 0 ≤ u) : Baire fun x => ∫⁻ y, .ofReal (u y) ∂κ x := by
  simp only [k.lintegral_ofReal c p]; exact ENNReal.measurable_ofReal.comp (k.baire c)

theorem baire_apply (k : IsKernel κ) {V : Set Y} (m : MeasurableSet[QuaternionForms.baire Y] V) : Baire fun x => κ x V := by
  have := k.regular
  let := QuaternionForms.baire X
  induction V, m using Baire.induction with
  | basic f c =>
    obtain ⟨u, c, p, -, e⟩ := Baire.exists_rising c
    simp only [e]; exact .iSup fun n => k.baire_ofReal (c n) (p n)
  | compl V m u h => simp only [measure_compl (baire_le V m) (measure_ne_top (κ _) V)]; exact Measurable.sub u h
  | iUnion V m d h => simp only [measure_iUnion d fun n => baire_le _ (m n)]; exact .tsum h

theorem baire_lintegral (k : IsKernel κ) {u : Y → ℝ≥0∞} (b : Baire u) : Baire fun x => ∫⁻ y, u y ∂κ x := by
  let := QuaternionForms.baire X
  refine @Measurable.ennreal_induction Y (QuaternionForms.baire Y) (fun u => Baire fun x => ∫⁻ y, u y ∂κ x) (fun c V m => ?_) (fun u w _ b _ p q => ?_)
    (fun u b m h => ?_) u b
  · simp only [lintegral_indicator_const (baire_le V m)]; exact (k.baire_apply m).const_mul c
  · simp only [Pi.add_apply, lintegral_add_left (Baire.borel b)]; exact Measurable.add p q
  · simp only [lintegral_iSup (fun n => Baire.borel (b n)) m]; exact .iSup h

theorem comp {W : Type*} [TopologicalSpace W] (k : IsKernel κ) {f : W → X} (c : Continuous f) : IsKernel fun w => κ (f w) :=
  ⟨fun _ => k.regular _, k.bounded.imp fun _ h _ => h _, fun d => (k.baire d).comp_continuous c⟩

theorem map (k : IsKernel κ) {f : Y → Z} (c : Continuous f) : IsKernel fun x => (κ x).map f :=
  have := k.regular
  ⟨fun _ => regular_map c, by simpa [Measure.map_apply c.measurable] using k.bounded,
    fun d => by simp only [integral_map c.aemeasurable d.aestronglyMeasurable]; exact k.baire (d.comp c)⟩

theorem add (k : IsKernel κ) (k' : IsKernel κ') : IsKernel fun x => κ x + κ' x := by
  obtain ⟨_, ⟨C, h⟩, b⟩ := k
  obtain ⟨_, ⟨C', h'⟩, b'⟩ := k'
  refine ⟨fun _ => regular_add, ⟨C + C', fun x => add_le_add (h x) (h' x)⟩, fun c => ?_⟩
  simp only [integral_add_measure (Baire.integrable (μ := κ _) c) (Baire.integrable (μ := κ' _) c)]
  exact Measurable.add (b c) (b' c)

theorem smul (k : IsKernel κ) {c : ℝ≥0∞} (n : c ≠ ∞) : IsKernel fun x => c • κ x := by
  obtain ⟨_, ⟨C, h⟩, b⟩ := k
  refine ⟨fun _ => .smul n, ⟨c.toNNReal * C, fun x => by simpa [n] using mul_le_mul' le_rfl (h x)⟩, fun d => ?_⟩
  simp only [integral_smul_measure]; exact (b d).const_mul _

section
variable [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

theorem integrable (k : IsKernel κ) {u : Y → ℝ} (c : Continuous u) : Integrable (fun x => ∫ y, u y ∂κ x) μ := by
  obtain ⟨_, ⟨C, h⟩, b⟩ := k
  let w : C(Y, ℝ) := ⟨u, c⟩
  refine .of_bound (b c).borel.aestronglyMeasurable (‖w‖ * C) (.of_forall fun x => ?_)
  refine (norm_integral_le_of_norm_le_const (.of_forall w.norm_coe_le_norm)).trans ?_
  gcongr; exact ENNReal.toReal_le_coe_of_le_coe (h x)

theorem integral_mix (k : IsKernel κ) {u : Y → ℝ} (c : Continuous u) : ∫ y, u y ∂mix μ κ = ∫ x, ∫ y, u y ∂κ x ∂μ := by
  have := k.regular
  let Λ : C_c(Y, ℝ) →ₚ[ℝ] ℝ := .mk₀ ⟨⟨fun f => ∫ x, ∫ y, f y ∂κ x ∂μ, fun f g => by
    rw [← integral_add (k.integrable μ (map_continuous f)) (k.integrable μ (map_continuous g))]
    congr! 2 with x
    exact integral_add (Baire.integrable (map_continuous f)) (Baire.integrable (map_continuous g))⟩, by simp [integral_const_mul]⟩
    fun f p => integral_nonneg fun _ => integral_nonneg p
  have h : ∃ ν : Measure Y, ν.Regular ∧ ∀ f : Y → ℝ, Continuous f → ∫ y, f y ∂ν = ∫ x, ∫ y, f y ∂κ x ∂μ :=
    ⟨RealRMK.rieszMeasure Λ, inferInstance, fun f c => RealRMK.integral_rieszMeasure Λ ⟨⟨f, c⟩, .of_compactSpace f⟩⟩
  rw [mix, dite_eq_left h]; exact h.choose_spec.2 u c

theorem mix_apply (k : IsKernel κ) {V : Set Y} (m : MeasurableSet[QuaternionForms.baire Y] V) : mix μ κ V = ∫⁻ x, κ x V ∂μ := by
  induction V, m using Baire.induction with
  | basic f c =>
    obtain ⟨u, c, p, m, e⟩ := Baire.exists_rising c
    simp only [e]
    rw [lintegral_iSup (fun n => (k.baire_ofReal (c n) (p n)).borel) fun i j l x => lintegral_mono fun y => ENNReal.ofReal_le_ofReal (m l y)]
    refine iSup_congr fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (Baire.integrable (c n)) (.of_forall (p n)), k.integral_mix μ (c n),
      ofReal_integral_eq_lintegral_ofReal (k.integrable μ (c n)) (.of_forall fun _ => integral_nonneg (p n))]
    simp only [k.lintegral_ofReal (c n) (p n)]
  | compl V m u h =>
    refine (ENNReal.add_right_inj (measure_ne_top (mix μ κ) V)).1 ?_
    rw [measure_add_measure_compl (baire_le V m), u, h, ← lintegral_add_left (k.baire_apply m).borel]
    simp only [measure_add_measure_compl (baire_le V m)]
  | iUnion V m d h => simp only [measure_iUnion d fun n => baire_le _ (m n), h, lintegral_tsum fun n => (k.baire_apply (m n)).borel.aemeasurable]

theorem lintegral_mix (k : IsKernel κ) {u : Y → ℝ≥0∞} (b : Baire u) : ∫⁻ y, u y ∂mix μ κ = ∫⁻ x, ∫⁻ y, u y ∂κ x ∂μ := by
  refine @Measurable.ennreal_induction Y (QuaternionForms.baire Y) (fun u => ∫⁻ y, u y ∂mix μ κ = ∫⁻ x, ∫⁻ y, u y ∂κ x ∂μ) (fun c V m => ?_)
    (fun u w _ b _ p q => ?_) (fun u b m h => ?_) u b
  · simp only [lintegral_indicator_const (baire_le V m), k.mix_apply μ m, lintegral_const_mul c (k.baire_apply m).borel]
  · simp only [Pi.add_apply, lintegral_add_left (Baire.borel b), p, q, lintegral_add_left (k.baire_lintegral b).borel]
  · simp only [lintegral_iSup (fun n => Baire.borel (b n)) m, h]
    exact (lintegral_iSup (fun n => (k.baire_lintegral (b n)).borel) fun i j l x => lintegral_mono (m l)).symm

theorem ae_mix_iff (k : IsKernel κ) {P : Y → Prop} (m : MeasurableSet[QuaternionForms.baire Y] {y | P y}) : (∀ᵐ y ∂mix μ κ, P y) ↔ ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, P y := by
  change mix μ κ {y | P y}ᶜ = 0 ↔ _
  rw [k.mix_apply μ m.compl, lintegral_eq_zero_iff (k.baire_apply m.compl).borel]; rfl

theorem ae_mix_of_isClosed (k : IsKernel κ) {V : Set Y} (c : IsClosed V) (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, y ∈ V) : ∀ᵐ y ∂mix μ κ, y ∈ V := by
  change mix μ κ Vᶜ = 0
  simp only [c.isOpen_compl.measure_eq_iSup_isClosed (mix μ κ), ENNReal.iSup_eq_zero]
  intro K l d
  obtain ⟨W, m, i, j⟩ := Baire.exists_between d c.isOpen_compl l
  exact measure_mono_null i <| measure_eq_zero_iff_ae_notMem.2 <| (k.ae_mix_iff μ m.compl).2 <| h.mono fun _ h => h.mono fun _ p q => j q p

theorem map_mix (k : IsKernel κ) {f : Y → Z} (c : Continuous f) : (mix μ κ).map f = mix μ fun x => (κ x).map f :=
  have := regular_map (μ := mix μ κ) c
  measure_ext_of_continuous fun u d => by
    simp only [(k.map c).integral_mix μ d, integral_map c.aemeasurable d.aestronglyMeasurable]; exact k.integral_mix μ (d.comp c)

end

protected theorem mix (k : IsKernel κ) (e : IsKernel η) : IsKernel fun x => mix (κ x) η := by
  have ⟨_, ⟨C, h⟩, _⟩ := k
  have ⟨D, l⟩ := e.bounded
  refine ⟨inferInstance, ⟨D * C, fun x => ?_⟩, fun c => ?_⟩
  · grw [e.mix_apply _ .univ, lintegral_mono l, lintegral_const, h x]; rfl
  · simp only [e.integral_mix _ c, integral_eq_lintegral_pos_part_sub_lintegral_neg_part (e.integrable (κ _) c)]
    exact Measurable.sub (ENNReal.measurable_toReal.comp (k.baire_lintegral (ENNReal.measurable_ofReal.comp (e.baire c))))
      (ENNReal.measurable_toReal.comp (k.baire_lintegral (ENNReal.measurable_ofReal.comp (measurable_neg.comp (e.baire c)))))

variable [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

theorem mix_mix (k : IsKernel κ) (e : IsKernel η) : mix (mix μ κ) η = mix μ fun x => mix (κ x) η := by
  have := k.regular
  refine measure_ext_of_baire fun V m => ?_
  simp only [e.mix_apply _ m, (k.mix e).mix_apply μ m, k.lintegral_mix μ (e.baire_apply m)]

theorem mix_map (e : IsKernel η) {f : X → Y} (m : Measurable f) : mix (μ.map f) η = mix μ fun x => η (f x) := by
  have i (u : Z → ℝ) (c : Continuous u) : ∫ z, u z ∂mix (μ.map f) η = ∫ x, ∫ z, u z ∂η (f x) ∂μ := by
    rw [e.integral_mix _ c, integral_map m.aemeasurable (e.baire c).borel.aestronglyMeasurable]
  refine measure_ext_of_continuous fun u c => ?_
  rw [i u c, mix]; split
  · next h => exact (h.choose_spec.2 u c).symm
  · next h => exact (h ⟨_, inferInstance, i⟩).elim

theorem mix_dirac (k : IsKernel κ) (x : X) : mix (.dirac x) κ = κ x :=
  have := k.regular x
  measure_ext_of_continuous fun u c => by rw [k.integral_mix _ c, integral_dirac' _ _ (k.baire c).borel.stronglyMeasurable]

end IsKernel
end QuaternionForms
