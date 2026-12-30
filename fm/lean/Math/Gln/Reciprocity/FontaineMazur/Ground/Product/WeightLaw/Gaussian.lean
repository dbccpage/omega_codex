import Gln.Reciprocity.FontaineMazur.Ground.Product.WeightLaw.Fubini

noncomputable section

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone EuclideanCone
open scoped NNReal ENNReal RealInnerProductSpace
open ProbabilityTheory

variable {L Ω : Type*} [CompleteMetricLattice L] [MeasurableSpace Ω] {μ : Measure Ω}

namespace RealFiltration

def IsGaussian (x : RealFiltration L) : Prop := x.law = gaussianReal 0 (‖x‖ ^ 2).toNNReal

def JointlyGaussian (x y : RealFiltration L) : Prop := ∀ a b : ℝ≥0, (a • x ∔ b • y).IsGaussian

variable {x y w : RealFiltration L}

theorem isGaussian_of_law_eq {v : ℝ≥0} (h : x.law = gaussianReal 0 v) : x.IsGaussian := by
  rw [IsGaussian, ← integral_sq_law, h, ← variance_of_integral_eq_zero aemeasurable_id' integral_id_gaussianReal]
  simp

theorem isGaussian_zero (h : mass L = 1) : (0 : RealFiltration L).IsGaussian :=
  isGaussian_of_law_eq (v := 0) (by simp [← const_zero, law_const, h])

theorem continuous_charFun_law (θ : ℝ) : Continuous fun x : RealFiltration L => charFun x.law θ := by
  obtain ⟨C, h⟩ : ∃ C, LipschitzWith C fun a : ℝ => Complex.exp (θ * a * Complex.I) :=
    ⟨_, by simpa [Function.comp_def, circleMap] using (lipschitzWith_circleMap 0 1).comp (_root_.lipschitzWith_smul (β := ℝ) θ)⟩
  refine (LipschitzWith.of_dist_le' (K := C * √(mass L)) fun x y => ?_).continuous
  simpa only [charFun_apply_real, dist_eq_norm, mul_assoc] using norm_integral_law_sub_le x y h

theorem isClosed_isGaussian : IsClosed {x : RealFiltration L | x.IsGaussian} := by
  have e (x : RealFiltration L) : x.IsGaussian ↔ ∀ θ, charFun x.law θ = charFun (gaussianReal 0 (‖x‖ ^ 2).toNNReal) θ :=
    ⟨fun h _ => by rw [h], fun h => Measure.ext_of_charFun (funext h)⟩
  simp only [e, ofPred_forall, charFun_gaussianReal, norm_def]
  exact isClosed_iInter fun θ => isClosed_eq (continuous_charFun_law θ) (by fun_prop)

theorem IsGaussian.mass_eq (h : x.IsGaussian) : mass L = 1 := by rw [← x.law_real_univ, h]; simp

theorem IsGaussian.mean_eq (h : x.IsGaussian) : x.mean = 0 := by rw [← integral_law, h]; simp

theorem IsGaussian.smul (h : x.IsGaussian) (c : ℝ≥0) : (c • x).IsGaussian :=
  isGaussian_of_law_eq (by rw [law_smul, h, gaussianReal_map_const_mul, mul_zero])

theorem IsGaussian.hasSubgaussianMGF (h : x.IsGaussian) : HasSubgaussianMGF id (‖x‖ ^ 2).toNNReal x.law := by
  rw [h]; exact ⟨integrable_exp_mul_gaussianReal, fun t => by simp [mgf_id_gaussianReal]⟩

theorem IsGaussian.law_singleton (h : x.IsGaussian) (ne : x ≠ 0) (a : ℝ) : x.law {a} = 0 := by
  rw [h]; exact gaussianReal_absolutelyContinuous 0 (by simpa using ne) (measure_singleton a)

theorem JointlyGaussian.symm (h : JointlyGaussian x y) : JointlyGaussian y x :=
  fun a b => coneAdd_comm (b • x) _ ▸ h b a

theorem JointlyGaussian.left (h : JointlyGaussian x y) : x.IsGaussian := by
  simpa [RealFiltration.zero_smul] using h 1 0

theorem JointlyGaussian.right (h : JointlyGaussian x y) : y.IsGaussian := h.symm.left

theorem jointlyGaussian_of_mem {K : Set (RealFiltration L)} (cone : IsSubcone K) (gaussian : ∀ x ∈ K, x.IsGaussian)
    (hx : x ∈ K) (hy : y ∈ K) : JointlyGaussian x y :=
  fun a b => gaussian _ (cone.coneAdd_mem _ (cone.smul_mem a x hx) _ (cone.smul_mem b y hy))

theorem IsGaussian.val_step_le (h : x.IsGaussian) {a : ℝ} (ha : 0 ≤ a) :
    val (x.step a) ≤ Real.exp (-a ^ 2 / (2 * ‖x‖ ^ 2)) := by
  have := h.hasSubgaussianMGF.measure_ge_le ha
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at this
  exact x.law_real_Ici a ▸ this

theorem IsGaussian.one_sub_val_step_le (h : x.IsGaussian) {a : ℝ} (ha : a ≤ 0) :
    1 - val (x.step a) ≤ Real.exp (-a ^ 2 / (2 * ‖x‖ ^ 2)) := by
  have := h.hasSubgaussianMGF.neg.measure_ge_le (neg_nonneg.2 ha)
  rw [Real.coe_toNNReal _ (sq_nonneg _), neg_sq] at this
  rw [← h.mass_eq, ← law_real_Iio]
  exact le_trans (measureReal_mono fun b lt => by simpa using lt.le) this

end RealFiltration

namespace FontaineMazurTheory

namespace JointLaw

variable {J : JointLaw L μ} {x y : RealFiltration L} {X Y : Ω → ℝ}

theorem map_eq_gaussianReal_of_mgf [IsFiniteMeasure μ] (hX : Measurable X) {m v : ℝ} (hv : 0 ≤ v)
    (h : ∀ t, mgf X μ t = Real.exp (m * t + v * t ^ 2 / 2)) : μ.map X = gaussianReal m v.toNNReal := by
  have e : mgf id (gaussianReal m v.toNNReal) = mgf X μ := by ext t; simp [mgf_id_gaussianReal, h, hv]
  rw [← Measure.ext_of_complexMGF_eq aemeasurable_id hX.aemeasurable
    (funext fun z => eqOn_complexMGF_of_mgf e (by simp)), Measure.map_id]

private theorem integral_exp_eq [NeZero μ] (int : ∀ t, Integrable (fun ω => Real.exp (X ω + t * Y ω)) μ)
    {g : ℝ → ℝ} (hg : ∀ t, AnalyticAt ℝ g t) (h : ∀ t ≥ 0, ∫ ω, Real.exp (X ω + t * Y ω) ∂μ = g t) (t : ℝ) :
    ∫ ω, Real.exp (X ω + t * Y ω) ∂μ = g t := by
  have int₀ : Integrable (fun ω => Real.exp (X ω)) μ := by simpa using int 0
  have e (t) : ∫ ω, Real.exp (X ω + t * Y ω) ∂μ = mgf Y (μ.tilted X) t * ∫ ω, Real.exp (X ω) ∂μ := by
    rw [mgf, integral_exp_tilted, div_mul_cancel₀ _ (integral_exp_pos int₀).ne']; rfl
  have all : integrableExpSet Y (μ.tilted X) = univ :=
    eq_univ_of_forall fun t => (integrable_tilted_iff int₀ _).2 (by simpa [Real.exp_add] using int t)
  have analytic := analyticOnNhd_mgf (X := Y) (μ := μ.tilted X)
  rw [all, interior_univ] at analytic
  simp only [e] at h ⊢
  exact congrFun ((analytic.mul analyticOnNhd_const).eq_of_eventuallyEq (fun t _ => hg t)
    ((eventually_ge_nhds zero_lt_one).mono h)) t

theorem Var.integrable_exp (hx : J.Var x X) (h : x.IsGaussian) (a : ℝ) :
    Integrable (fun ω => Real.exp (a * X ω)) μ :=
  (hx.law_eq ▸ h.hasSubgaussianMGF.1 a).comp_measurable hx.measurable

theorem Var.integral_exp (hx : J.Var x X) (h : x.IsGaussian) : ∫ ω, Real.exp (X ω) ∂μ = Real.exp (‖x‖ ^ 2 / 2) := by
  simpa [mgf, sq_nonneg] using mgf_gaussianReal ⟨hx.measurable.aemeasurable, hx.law_eq.symm.trans h⟩ 1

theorem Var.integrable_exp_combination (hx : J.Var x X) (hy : J.Var y Y) (h : x.JointlyGaussian y) (a b : ℝ) :
    Integrable (fun ω => Real.exp (a * X ω + b * Y ω)) μ := by
  have := hx.measurable
  have := hy.measurable
  refine ((hx.integrable_exp h.left (2 * a)).sup (hy.integrable_exp h.right (2 * b))).mono' (by fun_prop)
    (.of_forall fun ω => ?_)
  simp only [Real.norm_eq_abs, Real.abs_exp, Pi.sup_apply, le_sup_iff, Real.exp_le_exp]
  exact (le_total (b * Y ω) (a * X ω)).imp (fun _ => by linarith) fun _ => by linarith

theorem Var.integral_exp_combination (hx : J.Var x X) (hy : J.Var y Y) (h : x.JointlyGaussian y) (a b : ℝ) :
    ∫ ω, Real.exp (a * X ω + b * Y ω) ∂μ =
      Real.exp ((a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫ + b ^ 2 * ‖y‖ ^ 2) / 2) := by
  have := J.isProbabilityMeasure h.left.mass_eq
  let q (a b : ℝ) := Real.exp ((a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫ + b ^ 2 * ‖y‖ ^ 2) / 2)
  simp only [add_comm (a * X _)]
  refine integral_exp_eq (g := (q · b)) (hy.integrable_exp_combination hx h.symm b) (by fun_prop) (fun a ha => ?_) a
  simp only [add_comm (b * Y _)]
  refine integral_exp_eq (g := q a) (hx.integrable_exp_combination hy h a) (by fun_prop) (fun b hb => ?_) b
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  rw [((hx.smul a).coneAdd (hy.smul b)).integral_exp (h a b), norm_coneAdd_sq, inner_smul_smul]
  simp only [q, EuclideanCone.norm_smul]
  congr 1; ring

theorem Var.map_combination (hx : J.Var x X) (hy : J.Var y Y) (h : x.JointlyGaussian y) (a b : ℝ) :
    μ.map (fun ω => a * X ω + b * Y ω) =
      gaussianReal 0 (a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫ + b ^ 2 * ‖y‖ ^ 2).toNNReal := by
  have := J.isFiniteMeasure
  refine map_eq_gaussianReal_of_mgf ((hx.measurable.const_mul a).add (hy.measurable.const_mul b)) ?_ fun t => ?_
  · have h₁ := inner_le_norm_mul_norm x y
    have h₂ := inner_sub_inner_le x 0 y
    rw [EuclideanCone.inner_zero_right, dist_comm, ← norm_def] at h₂
    obtain s | s := le_total 0 (a * b)
    · nlinarith [sq_nonneg (a * ‖x‖ - b * ‖y‖)]
    · nlinarith [sq_nonneg (a * ‖x‖ + b * ‖y‖)]
  · simp only [mgf, Pi.add_apply, mul_add t, ← mul_assoc, hx.integral_exp_combination hy h]
    congr 1; ring

theorem Var.map_tilted (hx : J.Var x X) (hy : J.Var y Y) (h : x.JointlyGaussian y) :
    (μ.tilted Y).map X = gaussianReal ⟪x, y⟫ (‖x‖ ^ 2).toNNReal := by
  refine map_eq_gaussianReal_of_mgf hx.measurable (sq_nonneg _) fun t => ?_
  have := hx.integral_exp_combination hy h t 1
  simp only [one_mul, add_comm _ (Y _)] at this
  simp only [mgf, integral_exp_tilted, Pi.add_apply, this, hy.integral_exp h.right, ← Real.exp_sub]
  congr 1; ring

theorem Var.covariance_eq (hx : J.Var x X) (hy : J.Var y Y) (h : x.mean = 0) (h' : y.mean = 0) :
    covariance X Y μ = ⟪x, y⟫ := by
  simp only [covariance, ← hx.mean_eq, ← hy.mean_eq, h, h', sub_zero, hx.inner_eq hy]

theorem Var.hasGaussianLaw_prodMk (hx : J.Var x X) (hy : J.Var y Y) (h : x.JointlyGaussian y) :
    HasGaussianLaw (fun ω => (X ω, Y ω)) μ := by
  refine ⟨(hx.measurable.prodMk hy.measurable).aemeasurable,
    isGaussian_of_map_eq_gaussianReal fun l => ⟨_, _, .trans ?_ (hx.map_combination hy h (l (1, 0)) (l (0, 1)))⟩⟩
  rw [Measure.map_map l.measurable (hx.measurable.prodMk hy.measurable)]
  congr 1 with ω
  simp only [Function.comp, mul_comm (l _)]
  simp only [← smul_eq_mul, ← l.map_smul, ← l.map_add]
  simp

theorem Var.integral_exp_mul_measure (hx : J.Var x X) (A : Set Ω) :
    ∫ T, Real.exp T * μ.real ({ω | T ≤ X ω} ∩ A) = ∫ ω in A, Real.exp (X ω) ∂μ := by
  have := J.isFiniteMeasure
  have meas := hx.measurable
  have anti : Antitone fun T => μ.real ({ω | T ≤ X ω} ∩ A) := fun _ _ h =>
    measureReal_mono fun _ m => ⟨h.trans m.1, m.2⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => by positivity)
      (Real.measurable_exp.fun_mul anti.measurable).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => by positivity) (by fun_prop),
    ← lintegral_map (f := fun a => .ofReal (Real.exp a)) (by fun_prop) meas,
    RealFiltration.lintegral_exp_eq_lintegral_measure_Ici]
  congr 2 with T
  rw [ENNReal.ofReal_mul (Real.exp_nonneg _), ofReal_measureReal, Measure.map_apply meas measurableSet_Ici,
    Measure.restrict_apply (meas measurableSet_Ici)]; rfl

theorem Var.integral_exp_mul_measure_preimage (hx : J.Var x X) (hy : J.Var y Y) (h : x.JointlyGaussian y)
    {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ T, Real.exp (T - ‖y‖ ^ 2 / 2) * μ.real ({ω | T ≤ Y ω} ∩ X ⁻¹' s) =
      (gaussianReal ⟪x, y⟫ (‖x‖ ^ 2).toNNReal).real s := by
  rw [← hx.map_tilted hy h, map_measureReal_apply hx.measurable hs, Measure.real,
    tilted_apply_eq_ofReal_integral' _ (hx.measurable hs), ENNReal.toReal_ofReal (by positivity)]
  simp only [Real.exp_sub, div_mul_eq_mul_div, integral_div, hy.integral_exp_mul_measure, hy.integral_exp h.right]

theorem isGaussianProcess {ι : Type*} {K : Set (RealFiltration L)} (cone : IsSubcone K)
    (gaussian : ∀ x ∈ K, x.IsGaussian) {x : ι → RealFiltration L} {X : ι → Ω → ℝ} (mem : ∀ i, x i ∈ K)
    (var : ∀ i, J.Var (x i) (X i)) : IsGaussianProcess X μ := by
  classical
  refine ⟨fun I => ⟨(measurable_pi_iff.2 fun i => by exact (var i).measurable).aemeasurable,
    isGaussian_of_map_eq_gaussianReal fun l => ?_⟩⟩
  have part (c : I → ℝ≥0) : ∃ z ∈ K, J.Var z fun ω => ∑ i, c i * X i ω :=
    ⟨coneSum .univ fun i => c i • x i, coneSum_induction_on (P := fun _ z => z ∈ K) _ cone.zero_mem
      fun i _ _ _ => cone.coneAdd_mem _ (cone.smul_mem _ _ (mem i)), .coneSum fun i _ => (var i).smul (c i)⟩
  let c (i : I) := l fun j => if i = j then 1 else 0
  obtain ⟨p, hp, vp⟩ := part fun i => (c i).toNNReal
  obtain ⟨n, hn, vn⟩ := part fun i => (-c i).toNNReal
  refine ⟨_, _, .trans ?_ (vp.map_combination vn (RealFiltration.jointlyGaussian_of_mem cone gaussian hp hn) 1 (-1))⟩
  rw [Measure.map_map l.measurable (measurable_pi_iff.2 fun i => by exact (var i).measurable)]
  congr 1 with ω
  rw [one_mul, neg_one_mul, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine (l.toLinearMap.pi_apply_eq_sum_univ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [← sub_mul, Real.coe_toNNReal', Real.coe_toNNReal', max_zero_sub_max_neg_zero_eq_self]
  exact mul_comm ..

end JointLaw

section

variable {x y w : RealFiltration L}

open RealFiltration (JointlyGaussian)

theorem _root_.RealFiltration.JointlyGaussian.val_inf (h : JointlyGaussian x y) (orthogonal : ⟪x, y⟫ = 0)
    (a b : ℝ) : val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b) := by
  obtain ⟨Ω, _, μ, J, X, Y, hx, hy⟩ := exists_jointLaw x y
  have indep := (hx.hasGaussianLaw_prodMk hy h).indepFun_of_covariance_eq_zero
    ((hx.covariance_eq hy h.left.mean_eq h.right.mean_eq).trans orthogonal)
  rw [((hx.step a).inf (hy.step b)).val_eq, (hx.step a).val_eq, (hy.step b).val_eq]
  exact (congrArg ENNReal.toReal (indep.measure_inter_preimage_eq_mul (Ici a) (Ici b) measurableSet_Ici
    measurableSet_Ici)).trans ENNReal.toReal_mul

theorem _root_.RealFiltration.JointlyGaussian.integral_exp_mul_val_inf (h : JointlyGaussian x w) (a : ℝ) :
    ∫ T, Real.exp (T - ‖w‖ ^ 2 / 2) * val (w.step T ⊓ x.step a) =
      (gaussianReal ⟪x, w⟫ (‖x‖ ^ 2).toNNReal).real (Ici a) := by
  obtain ⟨Ω, _, μ, J, X, W, hx, hw⟩ := exists_jointLaw x w
  simp only [((hw.step _).inf (hx.step a)).val_eq]
  exact hx.integral_exp_mul_measure_preimage hw h measurableSet_Ici

theorem _root_.RealFiltration.JointlyGaussian.integral_exp_mul_relVal (h : JointlyGaussian x w) (a : ℝ) :
    ∫ T, Real.exp (T - ‖w‖ ^ 2 / 2) * relVal (w.step T) (x.step a) =
      (gaussianReal ⟪x, w⟫ (‖x‖ ^ 2).toNNReal).real (Iio a) := by
  obtain ⟨Ω, _, μ, J, X, W, hx, hw⟩ := exists_jointLaw x w
  simp only [(hw.step _).relVal_eq (hx.step a), ← compl_Ici]
  exact hx.integral_exp_mul_measure_preimage hw h measurableSet_Ici.compl

end

theorem val_step_inf_iSup_of_orthogonal {ι : Type*} [Finite ι] {K K' : Set (RealFiltration L)}
    (cone : IsSubcone K) (gaussian : ∀ x ∈ K, x.IsGaussian) (flat : IsFlat K') {w : RealFiltration L}
    {x : ι → RealFiltration L} (hw : w ∈ K ∩ K') (hx : ∀ i, x i ∈ K ∩ K') (orthogonal : ∀ i, ⟪w, x i⟫ = 0)
    (a : ℝ) (b : ι → ℝ) :
    val (w.step a ⊓ ⨆ i, (x i).step (b i)) = val (w.step a) * val (⨆ i, (x i).step (b i)) := by
  obtain ⟨Ω, _, μ, J, X, var⟩ := exists_jointLaw_of_isFlat flat
  have vw := var w hw.2
  have vx (i) := var _ (hx i).2
  have indep := (J.isGaussianProcess cone gaussian (x := Sum.elim (fun _ : Unit => w) x)
    (X := Sum.elim (fun _ => X w) fun i => X (x i)) (Sum.rec (fun _ => hw.1) fun i => (hx i).1)
    (Sum.rec (fun _ => vw) vx)).indepFun_of_covariance_eq_zero (fun _ => vw.measurable.aemeasurable)
    (fun i => (vx i).measurable.aemeasurable) fun _ i =>
      (vw.covariance_eq (vx i) (gaussian _ hw.1).mean_eq (gaussian _ (hx i).1).mean_eq).trans (orthogonal i)
  have N := JointLaw.Event.iSup fun i => (vx i).step (b i)
  rw [((vw.step a).inf N).val_eq, (vw.step a).val_eq, N.val_eq, iUnion_ofPred]
  exact (congrArg ENNReal.toReal (indep.measure_inter_preimage_eq_mul {v | a ≤ v ()} {v | ∃ i, b i ≤ v i}
    (by measurability) (by measurability))).trans ENNReal.toReal_mul

variable {Λ : DepthSpace} {E F P : Bundle Λ}

theorem Embedding.isGaussian_filt (e : Embedding E F) {x : RealFiltration E.Sub} (h : x.IsGaussian) :
    (e.filt x).IsGaussian := RealFiltration.isGaussian_of_law_eq ((e.law_filt x).trans h)

theorem Tensor.isGaussian_sum (t : Tensor E F P) {x : RealFiltration E.Sub} {y : RealFiltration F.Sub}
    (hx : x.IsGaussian) (hy : y.IsGaussian) : (t.sum x y).IsGaussian :=
  RealFiltration.isGaussian_of_law_eq (by rw [t.law_sum, hx, hy, gaussianReal_conv_gaussianReal, add_zero])

namespace Ground

variable (G : Ground Λ)

theorem isGaussian_copySum {ι : Type*} [Countable ι] {s : Finset ι} {x : ι → RealFiltration G.Sub}
    (h : ∀ i ∈ s, (x i).IsGaussian) : (G.copySum s x).IsGaussian := by
  refine RealFiltration.isGaussian_of_law_eq (v := ∑ i ∈ s, (‖x i‖ ^ 2).toNNReal) (Measure.ext_of_charFun ?_)
  ext θ
  rw [charFun_law_copySum, Finset.prod_congr rfl fun i hi => congrArg (charFun · θ) (h i hi)]
  simp [charFun_gaussianReal, ← Complex.exp_sum, Finset.sum_mul, Finset.sum_div]

def normalSum (M : ℕ) (x : RealFiltration G.Sub) : RealFiltration G.Sub :=
  (NNReal.sqrt M)⁻¹ • G.copySum (Finset.range M) fun _ => x

variable {x : RealFiltration G.Sub}

end Ground

end FontaineMazurTheory
