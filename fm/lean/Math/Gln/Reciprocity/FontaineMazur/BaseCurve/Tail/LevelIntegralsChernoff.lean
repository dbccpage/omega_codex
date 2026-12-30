import Gln.Reciprocity.FontaineMazur.BaseCurve.Tail.Defs

noncomputable section

open Filter Topology Real MeasureTheory MetricLattice CatZeroCone EuclideanCone FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.FirstCurve

variable {L Ω : Type*} [CompleteMetricLattice L] [MeasurableSpace Ω] {μ : Measure Ω}
  {w x : RealFiltration L} {S S' : ℝ → L} {f g : ℝ → ℝ}

def level (w : RealFiltration L) (T : ℝ) : L := w.step (T + ‖w‖ ^ 2 / 2)

theorem antitone_level (w : RealFiltration L) : Antitone (level w) := fun _ _ h =>
  w.antitone_step (by linarith)

theorem tailShare_eq (w : RealFiltration L) (N : L) : tailShare w N = ∫ T, exp T * val (level w T ⊓ N) := by
  rw [tailShare, ← integral_add_right_eq_self _ (‖w‖ ^ 2 / 2)]
  simp [level]

theorem measurable_val_of_antitone (hS : Antitone S) : Measurable fun T => val (S T) :=
  (val_mono.comp_antitone hS).measurable

theorem measurable_relVal_of_antitone (hS : Antitone S) (hS' : Antitone S') :
    Measurable fun T => relVal (S T) (S' T) :=
  (measurable_val_of_antitone hS).sub (measurable_val_of_antitone (hS.inf hS'))

theorem relVal_le_val_left (a b : L) : relVal a b ≤ val a := sub_le_self _ (CompleteMetricLattice.val_nonneg _)

theorem exp_mul_val_nonneg (T : ℝ) (a : L) : 0 ≤ exp T * val a :=
  mul_nonneg (exp_pos T).le (CompleteMetricLattice.val_nonneg a)

theorem exp_mul_relVal_nonneg (T : ℝ) (a b : L) : 0 ≤ exp T * relVal a b :=
  mul_nonneg (exp_pos T).le (relVal_nonneg a b)

theorem integrable_exp_mul_of_le {ν : Measure ℝ} (hg : Integrable (fun T => exp T * g T) ν) (hf : Measurable f)
    (nonneg : ∀ T, 0 ≤ f T) (le : ∀ T, f T ≤ g T) : Integrable (fun T => exp T * f T) ν :=
  hg.mono' (measurable_exp.mul hf).aestronglyMeasurable (.of_forall fun T => by
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos T).le (nonneg T))]
    gcongr
    exact le T)

theorem integrable_exp_mul_val {ν : Measure ℝ} (hg : Integrable (fun T => exp T * g T) ν) (hS : Antitone S)
    (le : ∀ T, val (S T) ≤ g T) : Integrable (fun T => exp T * val (S T)) ν :=
  integrable_exp_mul_of_le hg (measurable_val_of_antitone hS) (fun _ => CompleteMetricLattice.val_nonneg _) le

theorem integrable_exp_mul_val_inf (h : Integrable fun T => exp T * val (S T)) (hS : Antitone S) (N : L) :
    Integrable fun T => exp T * val (S T ⊓ N) :=
  integrable_exp_mul_val h (hS.inf antitone_const) fun _ => val_mono inf_le_left

theorem integrable_exp_mul_relVal (h : Integrable fun T => exp T * val (S T)) (hS : Antitone S) (N : L) :
    Integrable fun T => exp T * relVal (S T) N :=
  integrable_exp_mul_of_le h (measurable_relVal_of_antitone hS antitone_const) (fun _ => relVal_nonneg ..)
    fun _ => relVal_le_val_left ..

theorem integrableOn_exp_mul_val (hS : Antitone S) (R : ℝ) :
    IntegrableOn (fun T => exp T * val (S T)) (Set.Iic R) :=
  integrable_exp_mul_val ((integrableOn_exp_Iic R).mul_const (val (⊤ : L))) hS fun _ => val_mono le_top

theorem lintegral_exp_Iic (a : ℝ) : ∫⁻ T in Set.Iic a, .ofReal (exp T) = .ofReal (exp a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_Iic a) (.of_forall fun _ => (exp_pos _).le),
    integral_exp_Iic]

theorem integral_exp_mul_measureReal [IsFiniteMeasure μ] {W : Ω → ℝ} (hW : Measurable W) :
    ∫ T, exp T * μ.real {ω | T ≤ W ω} = ∫ ω, exp (W ω) ∂μ := by
  have hs : MeasurableSet {p : ℝ × Ω | p.1 ≤ W p.2} := measurableSet_le measurable_fst (hW.comp measurable_snd)
  have hm : Measurable fun T => μ {ω | T ≤ W ω} := measurable_measure_prodMk_left hs
  have e : ∫⁻ T, μ {ω | T ≤ W ω} ∂volume.withDensity (fun T => .ofReal (exp T)) =
      ∫⁻ ω, volume.withDensity (fun T => .ofReal (exp T)) (Set.Iic (W ω)) ∂μ :=
    (Measure.prod_apply hs).symm.trans (Measure.prod_apply_symm hs)
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm] at e
  simp only [withDensity_apply _ measurableSet_Iic, lintegral_exp_Iic, Pi.mul_apply] at e
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun ω => exp (W ω)) (.of_forall fun _ => (exp_pos _).le)
    hW.exp.aestronglyMeasurable, ← e, ← integral_toReal (f := fun T => .ofReal (exp T) * μ {ω | T ≤ W ω})
    (measurable_exp.ennreal_ofReal.mul hm).aemeasurable
    (.of_forall fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))]
  simp [(exp_pos _).le, Measure.real]

section Joint

variable {J : JointLaw L μ} {X W : Ω → ℝ} (hx : J.Var x X) (hw : J.Var w W) (h : x.JointlyGaussian w)
include hx hw h

theorem integral_exp_mul_measureReal_combination (a b c : ℝ) :
    ∫ T, exp T * μ.real {ω | T ≤ a * X ω + b * W ω + c} =
      exp ((a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, w⟫ + b ^ 2 * ‖w‖ ^ 2) / 2 + c) := by
  have := J.isFiniteMeasure
  have := hx.measurable
  have := hw.measurable
  rw [integral_exp_mul_measureReal (by fun_prop)]
  simp only [exp_add _ c, integral_mul_const, hx.integral_exp_combination hw h]

theorem setIntegral_le_exp (a b c : ℝ) {s : Set ℝ} (hs : MeasurableSet s) {A : ℝ → Set Ω}
    (hA : ∀ T ∈ s, ∀ ω ∈ A T, T ≤ a * X ω + b * W ω + c) :
    ∫ T in s, exp T * μ.real (A T) ≤ exp ((a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, w⟫ + b ^ 2 * ‖w‖ ^ 2) / 2 + c) := by
  have := J.isFiniteMeasure
  have e := integral_exp_mul_measureReal_combination hx hw h a b c
  have int := Integrable.of_integral_ne_zero (e.trans_ne (exp_ne_zero _))
  rw [← e]
  refine le_trans ?_ (setIntegral_le_integral (s := s) int (.of_forall fun _ => by positivity))
  refine integral_mono_of_nonneg (.of_forall fun _ => by positivity) int.integrableOn ?_
  filter_upwards [ae_restrict_mem hs] with T hT
  exact mul_le_mul_of_nonneg_left (measureReal_mono (hA T hT)) (exp_pos T).le

theorem setIntegral_le_exp_neg (a b : ℝ) {V t : ℝ} (hV : 0 ≤ V) (ht : 0 ≤ t)
    (var : a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, w⟫ + b ^ 2 * ‖w‖ ^ 2 ≤ V) {s : Set ℝ} (hs : MeasurableSet s)
    {A : ℝ → Set Ω}
    (hA : ∀ T, ∀ ω ∈ A T, T + ‖w‖ ^ 2 / 2 ≤ W ω ∧ a * ⟪x, w⟫ + b * ‖w‖ ^ 2 + t ≤ a * X ω + b * W ω) :
    ∫ T in s, exp T * μ.real (A T) ≤ exp (-t ^ 2 / (2 * V)) := by
  obtain ⟨r, hr, e⟩ : ∃ r ≥ 0, -t ^ 2 / (2 * V) = r ^ 2 * V / 2 - r * t := ⟨t / V, by positivity, by
    rcases eq_or_ne V 0 with rfl | ne
    · simp
    · field_simp; ring⟩
  refine (setIntegral_le_exp hx hw h (r * a) (r * b + 1)
    (-‖w‖ ^ 2 / 2 - r * (a * ⟪x, w⟫ + b * ‖w‖ ^ 2 + t)) hs fun T _ ω hω => ?_).trans (exp_le_exp.2 ?_)
  · linear_combination (hA T ω hω).1 + r * (hA T ω hω).2
  · rw [e]
    linear_combination r ^ 2 / 2 * var

end Joint

theorem jointlyGaussian_self (h : w.IsGaussian) : w.JointlyGaussian w := fun a b => by
  rw [smul_coneAdd_smul]; exact h.smul _

theorem jointlyGaussian_symm (h : x.JointlyGaussian w) : w.JointlyGaussian x := fun a b => by
  rw [coneAdd_comm]; exact h b a

theorem isGaussian_of_jointlyGaussian (h : x.JointlyGaussian w) : x.IsGaussian := by
  simpa only [RealFiltration.one_smul, RealFiltration.zero_smul, coneAdd_zero] using h 1 0

theorem integral_level (h : w.IsGaussian) : ∫ T, exp T * val (level w T) = 1 := by
  obtain ⟨Ω, _, μ, J, W, -, hw, -⟩ := exists_jointLaw w w
  have := integral_exp_mul_measureReal_combination hw hw (jointlyGaussian_self h) 0 1 (-(‖w‖ ^ 2 / 2))
  simpa [level, (hw.step _).val_eq] using this.trans ((exp_eq_one_iff _).2 (by ring))

theorem integrable_level (h : w.IsGaussian) : Integrable fun T => exp T * val (level w T) :=
  .of_integral_ne_zero (by simp [integral_level h])

theorem integral_Ioi_level_le (h : w.IsGaussian) (R : ℝ) :
    ∫ T in Set.Ioi R, exp T * val (level w T) ≤ exp (‖w‖ ^ 2 - R) := by
  obtain ⟨Ω, _, μ, J, W, -, hw, -⟩ := exists_jointLaw w w
  simp only [level, (hw.step _).val_eq]
  refine (setIntegral_le_exp hw hw (jointlyGaussian_self h) 0 2 (-‖w‖ ^ 2 - R) measurableSet_Ioi
    fun T hT ω hω => ?_).trans_eq (by congr 1; ring)
  linarith [hT.out, hω.out]

theorem integral_Iic_level_le (h : w.IsGaussian) {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1) (τ : ℝ) :
    ∫ T in Set.Iic (‖w‖ ^ 2 / 2 - τ), exp T * val (level w T) ≤ exp (r ^ 2 * ‖w‖ ^ 2 / 2 - r * τ) := by
  obtain ⟨Ω, _, μ, J, W, -, hw, -⟩ := exists_jointLaw w w
  simp only [level, (hw.step _).val_eq]
  refine (setIntegral_le_exp hw hw (jointlyGaussian_self h) 0 (1 - r) (r * (‖w‖ ^ 2 - τ) - ‖w‖ ^ 2 / 2)
    measurableSet_Iic fun T hT ω hω => ?_).trans_eq (by congr 1; ring)
  nlinarith [mul_le_mul_of_nonneg_left hT.out h₀, mul_le_mul_of_nonneg_left hω.out (sub_nonneg.2 h₁)]

theorem relVal_step_step_le (h : x.JointlyGaussian w) {r : ℝ} (hr : 0 ≤ r) (a b : ℝ) :
    relVal (x.step a) (w.step b) ≤ exp ((r ^ 2 * ‖x‖ ^ 2 + ‖w‖ ^ 2) / 2 - r * ⟪x, w⟫ - r * a + b) := by
  obtain ⟨Ω, _, μ, J, X, W, hx, hw⟩ := exists_jointLaw x w
  have := setIntegral_le_exp hx hw h r (-1) (b - r * a) (measurableSet_Iic (a := 0))
    (A := fun _ => {ω | a ≤ X ω} \ {ω | b ≤ W ω}) fun T hT ω hω => by
      linarith [hT.out, mul_le_mul_of_nonneg_left hω.1.out hr, (not_le.1 hω.2 : W ω < b)]
  rw [integral_mul_const, integral_exp_Iic_zero, one_mul] at this
  rw [(hx.step a).relVal_eq (hw.step b)]
  exact this.trans_eq (by congr 1; ring)

end FontaineMazurTheory.FirstCurve
