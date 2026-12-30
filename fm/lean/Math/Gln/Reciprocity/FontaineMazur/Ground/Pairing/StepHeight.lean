import Gln.Reciprocity.FontaineMazur.Ground.Pairing.StaircaseHeights
import Gln.Reciprocity.FontaineMazur.Ground.Product.WeightLaw.Gaussian

noncomputable section

open Set Filter Topology MeasureTheory MetricLattice RealFiltration
open scoped NNReal ENNReal CatZeroCone RealInnerProductSpace
open ProbabilityTheory

namespace FontaineMazurTheory

variable {Λ : DepthSpace} {E F P : Bundle Λ} {x : RealFiltration E.Sub} {y : RealFiltration F.Sub} {h k : ℝ}

def heightMeasure (x : RealFiltration E.Sub) : Measure ℝ := volume.withDensity fun a => (x.step a).height

structure StepHtLE (x : RealFiltration E.Sub) (h : ℝ) : Prop where
  nonneg : 0 ≤ h
  le : heightMeasure x ≤ ENNReal.ofReal h • x.law

theorem heightMeasure_apply (x : RealFiltration E.Sub) (s : Set ℝ) :
    heightMeasure x s = ∫⁻ a in s, (x.step a).height := withDensity_apply' _ s

private theorem finite_heightMeasure (hx : HtLE x h) : IsFiniteMeasure (heightMeasure x) :=
  isFiniteMeasure_withDensity hx.ne_top

private theorem conv_Ico (x : RealFiltration E.Sub) (y : RealFiltration F.Sub) {c' c : ℝ} (le : c' ≤ c) :
    (heightMeasure x).conv y.law (Ico c' c) = ∫⁻ a, Pairing.Stairs.share x y c' c a := by
  have m : MeasurableSet ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Ico c' c) := measurable_add measurableSet_Ico
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Ico, Measure.prod_apply m, heightMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_height_step x) (measurable_measure_prodMk_left m)]
  congr 1 with a
  rw [Pairing.Stairs.share, ← y.law_real_Ico (sub_le_sub_right le a), ofReal_measureReal, ← preimage_const_add_Ico]
  rfl

theorem exists_step_of_heightMeasure_le {a b : ℝ} (lt : a < b) (nonneg : 0 ≤ h)
    (le : heightMeasure x (Ioo a b) ≤ .ofReal h) : ∃ c ∈ Ioo a b, (x.step c).DegGE (-(h / (b - a))) := by
  have pos := sub_pos.2 lt
  obtain ⟨c, mem, low⟩ := exists_le_setLAverage (μ := volume) (s := Ioo a b) (by simpa) (by simp)
    (measurable_height_step x).aemeasurable
  refine ⟨c, mem, (Bundle.Sub.height_le_iff (by positivity)).1 ?_⟩
  grw [low, setLAverage_eq, ← heightMeasure_apply, le, Real.volume_Ioo, ENNReal.ofReal_div_of_pos pos]

theorem stepHtLE_iff_of_density {f : ℝ → ℝ} (hf : Continuous f) (f₀ : ∀ a, 0 ≤ f a)
    (law : x.law = volume.withDensity fun a => .ofReal (f a)) (h₀ : 0 ≤ h) :
    StepHtLE x h ↔ ∀ a, (x.step a).DegGE (-(h * f a)) := by
  have e : ENNReal.ofReal h • x.law = volume.withDensity fun a => .ofReal (h * f a) := by
    rw [law, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    simp only [ENNReal.ofReal_mul h₀]; rfl
  simp only [← Bundle.Sub.height_le_iff (mul_nonneg h₀ (f₀ _))]
  refine ⟨fun hx a => ?_, fun le => ⟨h₀, e ▸ withDensity_mono (.of_forall le)⟩⟩
  have ae : ∀ᵐ a, (x.step a).height ≤ .ofReal (h * f a) :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_height_step x) fun s _ _ => by
      simpa only [e, heightMeasure, withDensity_apply'] using hx.2 s
  obtain ⟨u, -, mem, lim⟩ := (Measure.dense_of_ae ae).exists_seq_strictMono_tendsto a
  exact Pairing.Stairs.height_le_of_tendsto (ENNReal.tendsto_ofReal (((hf.tendsto a).comp lim).const_mul h))
    (tendsto_iff_dist_tendsto_zero.1 ((x.tendsto_step_nhdsLT a).comp
      (tendsto_nhdsWithin_iff.2 ⟨lim, .of_forall fun n => (mem n).1⟩))) (.of_forall fun n => ⟨_, le_rfl, (mem n).2⟩)

theorem stepHtLE_zero_iff : StepHtLE x 0 ↔ HtLE x 0 := by
  rw [htLE_zero_iff, height, ← setLIntegral_univ, ← heightMeasure_apply, Measure.measure_univ_eq_zero]
  exact ⟨fun h => Measure.nonpos_iff_eq_zero'.1 (by simpa using h.2), fun h => ⟨le_rfl, by simp [h]⟩⟩

theorem StepHtLE.mono (hx : StepHtLE x h) (le : h ≤ k) : StepHtLE x k :=
  ⟨hx.1.trans le, hx.2.trans (Measure.le_iff'.2 fun _ => mul_le_mul_left (ENNReal.ofReal_le_ofReal le) _)⟩

theorem stepHtLE_iff_of_isGaussian [E.IsNeutral] (hx : x.IsGaussian) (h₀ : 0 ≤ h) :
    StepHtLE x h ↔ ∀ a, (x.step a).DegGE (-(h * gaussianPDFReal 0 (‖x‖ ^ 2).toNNReal a)) := by
  by_cases zero : x = 0
  · subst zero
    exact iff_of_true ((stepHtLE_zero_iff.2 htLE_zero).mono h₀) (by simpa using htLE_zero_iff_step.1 (htLE_zero (E := E)))
  exact stepHtLE_iff_of_density (by unfold gaussianPDFReal; fun_prop) (gaussianPDFReal_nonneg _ _)
    (Eq.trans hx (gaussianReal_of_var_ne_zero _ (by simpa))) h₀

namespace StepHtLE

theorem htLE (hx : StepHtLE x h) : HtLE x (h * E.dim) := by
  refine ⟨mul_nonneg hx.1 E.dim_nonneg, ?_⟩
  have := hx.2 univ
  rwa [heightMeasure_apply, setLIntegral_univ, Measure.smul_apply, law_univ, smul_eq_mul, ← ENNReal.ofReal_mul hx.1] at this

theorem lintegral_le (hx : StepHtLE x h) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ a, g a * (x.step a).height ≤ .ofReal h * ∫⁻ a, g a ∂x.law := by
  have := lintegral_mono' hx.2 (le_refl g)
  rw [heightMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_height_step x) hg, mul_comm] at this
  simpa using this

protected theorem translate (hx : StepHtLE x h) (c : ℝ) : StepHtLE (x.translate c) h := by
  refine ⟨hx.1, Measure.le_iff.2 fun s hs => ?_⟩
  rw [heightMeasure_apply, law_translate, Measure.smul_apply, Measure.map_apply (by fun_prop) hs,
    ← (measurePreserving_add_right volume c).setLIntegral_comp_preimage hs (measurable_height_step _)]
  simpa [step_translate, heightMeasure_apply] using hx.2 ((· + c) ⁻¹' s)

protected theorem smul [E.IsNeutral] (hx : StepHtLE x h) (c : ℝ≥0) : StepHtLE (c • x) (c * h) := by
  rcases eq_or_ne c 0 with rfl | ne
  · simpa [RealFiltration.zero_smul] using stepHtLE_zero_iff.2 (htLE_zero (E := E))
  refine ⟨mul_nonneg c.2 hx.1, Measure.le_iff.2 fun s hs => ?_⟩
  rw [heightMeasure_apply, law_smul, Measure.smul_apply, Measure.map_apply (by fun_prop) hs,
    ← Real.smul_map_volume_mul_left (a := c) (by simpa), setLIntegral_smul_measure,
    setLIntegral_map hs (measurable_height_step _) (by fun_prop), ENNReal.ofReal_mul c.coe_nonneg, mul_smul, NNReal.abs_eq]
  exact mul_le_mul_right (by simpa [step_smul ne, ne, heightMeasure_apply] using hx.2 ((fun a : ℝ => c * a) ⁻¹' s)) _

protected theorem filt (hx : StepHtLE x h) (e : Embedding E F) : StepHtLE (e.filt x) h :=
  ⟨hx.1, e.law_filt x ▸ (withDensity_mono (.of_forall fun _ => e.height_sub_le _)).trans hx.2⟩

end StepHtLE

namespace Tensor

variable [E.IsNeutral] [F.IsNeutral] (t : Tensor E F P)

theorem heightMeasure_sum_le (hx : HtLE x h) (hy : HtLE y k) :
    heightMeasure (t.sum x y) ≤ (heightMeasure x).conv y.law + x.law.conv (heightMeasure y) := by
  have := finite_heightMeasure hx
  have := finite_heightMeasure hy
  rw [Measure.conv_comm x.law]
  refine (withDensity_mono ?_).trans (Measure.withDensity_rnDeriv_le _ volume)
  filter_upwards [(IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_rnDeriv
    ((heightMeasure x).conv y.law + (heightMeasure y).conv x.law)] with c lim
  refine Pairing.Stairs.height_le_of_tendsto (lim.comp (Real.tendsto_Icc_vitaliFamily_left c))
    (tendsto_iff_dist_tendsto_zero.1 ((t.sum x y).tendsto_step_nhdsLT c)) ?_
  filter_upwards [self_mem_nhdsWithin] with c' (lt : c' < c)
  obtain ⟨V, ge, le, low⟩ := Pairing.Stairs.exists_between_steps t hx.ne_top hy.ne_top lt
  refine ⟨V, ?_, low.trans ?_⟩
  · rw [dist_comm, dist_of_le ge, dist_comm, dist_of_le (ge.trans le)]
    exact sub_le_sub_right (val_mono le) _
  · rw [← conv_Ico x y lt.le, ← conv_Ico y x lt.le, ← Measure.add_apply, ← Real.volume_Icc]
    exact ENNReal.div_le_div_right (measure_mono Ico_subset_Icc_self) _

theorem height_along_le (hy : HtLE y 0) {S : ℝ → E.Sub} (hS : Monotone S) :
    (t.along y S).height ≤ ∫⁻ b, (S b).height ∂y.law := by
  refine Pairing.Stairs.height_le_of_tendsto (l := 𝓝[>] (0 : ℝ)) (r := fun ε => ε * y.law.real univ) tendsto_const_nhds
    (((continuous_mul_const _).tendsto' 0 0 (zero_mul _)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with ε pos
  obtain ⟨S', mono, near, low⟩ := Pairing.Stairs.exists_near_along t hy hS pos
  refine ⟨_, ?_, low⟩
  rw [t.dist_along _ mono hS]
  exact (Real.le_norm_self _).trans (norm_integral_le_of_norm_le_const (.of_forall fun b => by simpa using near b))

theorem stepHtLE_sum (hx : StepHtLE x h) (hy : StepHtLE y k) : StepHtLE (t.sum x y) (h + k) := by
  have := finite_heightMeasure hy.htLE
  refine ⟨add_nonneg hx.1 hy.1, (t.heightMeasure_sum_le hx.htLE hy.htLE).trans ?_⟩
  rw [t.law_sum, ENNReal.ofReal_add hx.1 hy.1, add_smul, ← Measure.conv_smul_left, ← Measure.conv_smul_right]
  exact add_le_add (Measure.map_mono (Measure.prod_mono hx.2 le_rfl) measurable_add)
    (Measure.map_mono (Measure.prod_mono le_rfl hy.2) measurable_add)

end Tensor

namespace Ground

variable {ι : Type*} [Countable ι] {G : Ground Λ}

theorem FiltOn.stepHtLE_coneAdd {s : Set ι} {x y : RealFiltration G.Sub} (on : G.FiltOn s x)
    (off : G.FiltOn sᶜ y) (hx : StepHtLE x h) (hy : StepHtLE y k) : StepHtLE (x ∔ y) (h + k) :=
  Pairing.Sum.split_sum_eq on off ▸ Tensor.stepHtLE_sum _ hx hy

variable (G)

theorem stepHtLE_copySum {s : Finset ι} {x : ι → RealFiltration G.Sub} {h : ι → ℝ}
    (hx : ∀ i ∈ s, StepHtLE (x i) (h i)) : StepHtLE (G.copySum s x) (∑ i ∈ s, h i) :=
  Pairing.Sum.copySum_rec G s x x (fun u X _ => StepHtLE X (∑ i ∈ u, h i)) (stepHtLE_zero_iff.2 htLE_zero)
    fun i mem _ _ _ _ t le => by simpa using t.stepHtLE_sum (hx i mem) le

end Ground

end FontaineMazurTheory
