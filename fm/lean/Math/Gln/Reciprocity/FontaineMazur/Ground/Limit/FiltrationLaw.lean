import Gln.Reciprocity.FontaineMazur.Ground.Limit.Pairing
import Gln.Reciprocity.FontaineMazur.Ground.Limit.ConstantFamilies
import Gln.Reciprocity.FontaineMazur.Ground.Product.WeightLaw.Gaussian

noncomputable section

open Set Filter Topology MeasureTheory MetricLattice CompleteMetricLattice RealFiltration
open scoped NNReal RealInnerProductSpace CatZeroCone

namespace FontaineMazurTheory.Scales

variable {ι : Type} {c : Scales ι} {Λ' : DepthSpace} {E' : Bundle Λ'} {a : ℝ}

section Law

variable {Λ : ι → DepthSpace} {D : c.DepthLimit Λ Λ'} {E : ∀ i, Bundle (Λ i)} {A : c.BundleLimit D E E'}
  {x : ∀ i, RealFiltration (E i).Sub} {x' : RealFiltration E'.Sub} {μ : Measure ℝ}

theorem UniformSq.of_law_eq (h : ∀ᶠ i in c.filter, (x i).law = μ) : c.UniformSq x := by
  obtain ⟨j, rfl⟩ := h.exists
  refine .of_tails_le (g := fun a => |layerCakeIntegrand val (x j).step a|) ?_ (h.mono fun i eq a => ?_)
  · exact (x j).integrable_mul.mono (aestronglyMeasurable_id.mul (x j).integrable_layerCakeIntegrand_val.abs.1)
      (by simp)
  · have dim : (E i).dim = (E j).dim := (x i).law_real_univ.symm.trans (eq ▸ (x j).law_real_univ)
    unfold layerCakeIntegrand
    split_ifs <;> simp [(law_eq_law_iff _ _).1 eq a, dim]

theorem UniformSq.of_isGaussian (h : ∀ᶠ i in c.filter, (x i).IsGaussian) {C : ℝ}
    (le : ∀ᶠ i in c.filter, ‖x i‖ ≤ C) : c.UniformSq x := .of_tails_le_exp (C := C ^ 2 / 2) <| by
  filter_upwards [h, le] with i h le a
  obtain zero | pos := (EuclideanCone.norm_nonneg (x i)).eq_or_lt'
  · simp [EuclideanCone.norm_eq_zero.1 zero, layerCakeIntegrand, step_zero, Real.exp_nonneg]
  trans Real.exp (-a ^ 2 / (2 * ‖x i‖ ^ 2))
  · have dim : (E i).dim = 1 := h.mass_eq
    rw [abs_layerCakeIntegrand_val]
    split_ifs with ha
    · simpa [relVal, dim] using h.one_sub_val_step_le ha
    · simpa [relVal] using h.val_step_le (not_le.1 ha).le
  · refine Real.exp_le_exp.2 (le_trans (b := ‖x i‖ ^ 2 / 2 - |a|) ?_ (by gcongr))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|a| - ‖x i‖ ^ 2), sq_abs a]

namespace BundleLimit.FiltLim

theorem law_eq_of_tendsto (h : A.FiltLim x x') [IsFiniteMeasure μ]
    (lim : ∀ᵐ a, Tendsto (fun i => val ((x i).step a)) c.filter (𝓝 (μ.real (Ici a)))) : x'.law = μ := by
  refine x'.law_eq fun a => ?_
  rw [h.1.val_step_eq lim, ofReal_measureReal]
  refine (ENNReal.tendsto_toReal (measure_ne_top μ (Ici a))).comp
    (tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure _ μ (fun _ => measurableSet_Ici) fun t => ?_)
  obtain le | lt := le_or_gt a t
  · exact eventually_nhdsWithin_of_forall fun b (hb : b < a) => iff_of_true (hb.le.trans le) le
  · exact eventually_nhdsWithin_of_eventually_nhds <|
      (eventually_gt_nhds lt).mono fun b hb => iff_of_false hb.not_ge lt.not_ge

protected theorem law_eq (h : A.FiltLim x x') (eq : ∀ᶠ i in c.filter, (x i).law = μ) : x'.law = μ := by
  obtain ⟨j, rfl⟩ := eq.exists
  exact h.law_eq_of_tendsto <| .of_forall fun a =>
    tendsto_nhds_of_eventually_eq (eq.mono fun i eq => by rw [← eq, law_real_Ici])

theorem step_of_law_eq (h : A.FiltLim x x') (eq : ∀ᶠ i in c.filter, (x i).law = μ) (a : ℝ) :
    A.SubLim (fun i => (x i).step a) (x'.step a) := h.1.subLim_of_tendsto_val <|
  tendsto_nhds_of_eventually_eq (eq.mono fun _ e => (law_eq_law_iff _ _).1 (e.trans (h.law_eq eq).symm) a)

protected theorem isGaussian (h : A.FiltLim x x') (gauss : ∀ᶠ i in c.filter, (x i).IsGaussian) :
    x'.IsGaussian := by
  obtain zero | pos := (EuclideanCone.norm_nonneg x').eq_or_lt'
  · rw [EuclideanCone.norm_eq_zero.1 zero]
    exact isGaussian_zero (A.dim_eq (gauss.mono fun _ h => h.mass_eq))
  have k := h.smul_of_tendsto
    (tendsto_real_toNNReal ((tendsto_const_nhds (x := ‖x'‖)).div h.tendsto_norm pos.ne'))
  rw [div_self pos.ne', Real.toNNReal_one, one_smul] at k
  refine k.law_eq ?_
  filter_upwards [gauss, h.tendsto_norm.eventually_const_lt pos] with i gauss hi
  rw [gauss.smul _, EuclideanCone.norm_smul, Pi.div_apply, Real.coe_toNNReal _ (by positivity),
    div_mul_cancel₀ _ hi.ne']

end BundleLimit.FiltLim

end Law

namespace BundleLimit

variable {Λ : DepthSpace} {D : c.DepthLimit (fun _ => Λ) Λ'} {E : Bundle Λ}
  (A : c.BundleLimit D (fun _ => E) E') (x y : RealFiltration E.Sub)

section

variable [c.IsBddBelow]

def filtrationInLimit : RealFiltration E'.Sub :=
  x.map ⟨⟨A.old, OrderHomClass.mono A.old⟩, fun S => A.val_constLimit S, TopHomClass.map_top A.old⟩

@[simp] theorem step_filtrationInLimit₂ (a : ℝ) : (A.filtrationInLimit x).step a = A.old (x.step a) := rfl

theorem filtLim_filtrationInLimit : A.FiltLim (fun _ => x) (A.filtrationInLimit x) :=
  ⟨fun _ _ => A.subLim_constLimit _, .of_law_eq (μ := x.law) (.of_forall fun _ => rfl)⟩

theorem filtLim_filtrationInLimit_of_tendsto {u : ι → RealFiltration E.Sub} {x : RealFiltration E.Sub}
    (h : Tendsto u c.filter (𝓝 x)) : A.FiltLim u (A.filtrationInLimit x) :=
  (A.filtLim_filtrationInLimit x).of_near (by simpa only [dist_comm] using tendsto_iff_dist_tendsto_zero.1 h)

@[simp] theorem law_filtrationInLimit : (A.filtrationInLimit x).law = x.law := law_map ..

@[simp] theorem mean_filtrationInLimit : (A.filtrationInLimit x).mean = x.mean := mean_map ..

@[simp] theorem norm_filtrationInLimit : ‖A.filtrationInLimit x‖ = ‖x‖ := RealFiltration.norm_map ..

@[simp] theorem inner_filtrationInLimit : ⟪A.filtrationInLimit x, A.filtrationInLimit y⟫ = ⟪x, y⟫ :=
  (A.filtLim_filtrationInLimit x).inner_eq (A.filtLim_filtrationInLimit y) (.of_forall fun _ => rfl)

@[simp] theorem dist_filtrationInLimit : dist (A.filtrationInLimit x) (A.filtrationInLimit y) = dist x y :=
  tendsto_nhds_unique ((A.filtLim_filtrationInLimit x).tendsto_dist (A.filtLim_filtrationInLimit y)) tendsto_const_nhds

@[simp] theorem filtrationInLimit_zero : A.filtrationInLimit 0 = 0 := (A.filtLim_filtrationInLimit _).unique .zero

theorem filtrationInLimit_smul (t : ℝ≥0) : A.filtrationInLimit (t • x) = t • A.filtrationInLimit x :=
  (A.filtLim_filtrationInLimit _).unique ((A.filtLim_filtrationInLimit x).smul t)

theorem filtrationInLimit_coneAdd : A.filtrationInLimit (x ∔ y) = A.filtrationInLimit x ∔ A.filtrationInLimit y :=
  (A.filtLim_filtrationInLimit _).unique ((A.filtLim_filtrationInLimit x).coneAdd (A.filtLim_filtrationInLimit y))

theorem htLE_filtrationInLimit_of_one_le [E.IsNeutral] {x : RealFiltration E.Sub} (h : HtLE x a)
    (one : ∀ i, 1 ≤ c.factor i) : HtLE (A.filtrationInLimit x) a :=
  (A.filtLim_filtrationInLimit x).htLE (.of_forall fun i => h.mono (le_mul_of_one_le_right h.nonneg (one i)))

theorem pairing_filtrationInLimit_hom (one : ∀ i, c.factor i = 1) {δ : Λ} (h : 0 ≤ δ) :
    pairing (D.hom δ) (A.filtrationInLimit y) (A.filtrationInLimit x) = pairing δ y x :=
  (A.filtLim_filtrationInLimit y).pairing_eq (A.filtLim_filtrationInLimit x) (D.lim_const one δ) (.of_forall fun _ => h)
    (by simp [one])

end

theorem htLE_filtrationInLimit [c.IsFar] : HtLE (A.filtrationInLimit x) 0 := htLE_zero_iff_step.2 fun _ => A.degGE_zero_copy _

end BundleLimit

end FontaineMazurTheory.Scales
