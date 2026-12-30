import Gln.GaussianModel.QuaternionForms.Position.Theorems
import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.Defs

noncomputable section
namespace QuaternionForms.Cone
open MeasureTheory Set Filter Topology
open GaussianFoundations.Laurent (haarLaw CGroup)
open scoped ENNReal
variable {D X : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] (Y : Shape D) {σ : D}

instance cGroup_inertia : CGroup (inertia D) :=
  { second := inferInstanceAs (SecondCountableTopology (inertia D : Set D)), borel := inferInstanceAs (BorelSpace (inertia D : Set D)) }

@[simp high] theorem pos_coset (σ : D) (τ : inertia D) : pos (σ * τ) = pos σ := by rw [pos_mul, mem_inertia.1 τ.2, add_zero]

theorem measurable_pos : Measurable (pos : D → ℝ) := continuous_pos.measurable

theorem preserving_coset : MeasurePreserving (fun x : D × inertia D => x.1 * x.2) ((haar D).prod (haarLaw _)) (haar D) :=
  (measurePreserving_snd.comp ((MeasurePreserving.id (haarLaw (inertia D))).skew_product (g := fun τ σ => σ * τ.1) (by fun_prop)
    (.of_forall fun τ => map_mul_right_eq_self (haar D) τ.1))).comp Measure.measurePreserving_swap

theorem exists_factor [MeasurableSpace X] [Nonempty X] {f : D → X} (m : Measurable f) (i : ∀ σ (τ : inertia D), f (σ * τ) = f σ) :
    ∃ g : ℝ → X, Measurable g ∧ ∀ σ, g (pos σ) = f σ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have e := Function.FactorsThrough.extend_apply (g := f) (f := pos) (fun σ τ e => by simpa using i τ ⟨τ⁻¹ * σ, by simp [pos_mul, e]⟩) fun _ => x
  refine ⟨_, measurable_of_restrict_of_restrict_compl (isProperMap_pos (D := D)).isClosed_range.measurableSet
    (measurable_pos.measurable_comp_iff_restrict.1 (by simpa only [Function.comp_def, e])) ?_, e⟩
  convert measurable_const (a := x) with t
  exact Function.extend_apply' _ _ _ t.2

theorem ae_coset {f : D → ℂ} (m : Measurable f) (i : ∀ a b, 0 < a → IntegrableOn f (pos ⁻¹' Icc a b) (haar D))
    (z : ∀ a b, 0 < a → ∀ s ⊆ Icc a b, MeasurableSet s → ∫ σ in pos ⁻¹' s, f σ ∂haar D = 0) :
    ∀ᵐ σ ∂haar D, 0 < pos σ → ∫ τ, f (σ * τ) ∂haarLaw (inertia D) = 0 := by
  obtain ⟨g, mg, e⟩ := exists_factor (f := fun σ => ∫ τ, f (σ * τ) ∂haarLaw (inertia D))
    (m.comp preserving_coset.measurable).stronglyMeasurable.integral_prod_right'.measurable
    fun σ τ => by simpa [mul_assoc] using integral_mul_left_eq_self (μ := haarLaw _) (fun τ : inertia D => f (σ * τ)) τ
  have key {s} (ms : MeasurableSet s) (i : IntegrableOn f (pos ⁻¹' s) (haar D)) :
      IntegrableOn g s ((haar D).map pos) ∧ ∫ t in s, g t ∂(haar D).map pos = ∫ σ in pos ⁻¹' s, f σ ∂haar D := by
    have P := (preserving_coset (D := D)).restrict_preimage (measurable_pos ms)
    rw [show (fun x : D × inertia D => x.1 * x.2) ⁻¹' (pos ⁻¹' s) = (pos ⁻¹' s) ×ˢ univ by ext; simp [-pos_mul], ← Measure.restrict_prod_eq_prod_univ] at P
    have j := P.integrable_comp_of_integrable i
    rw [IntegrableOn, Measure.restrict_map measurable_pos ms, integrable_map_measure mg.aestronglyMeasurable (by fun_prop),
      integral_map (by fun_prop) mg.aestronglyMeasurable]
    simp only [Function.comp_def, e]
    exact ⟨j.integral_prod_left, (integral_prod _ j).symm.trans ((integral_map P.aemeasurable m.aestronglyMeasurable).symm.trans (by rw [P.map_eq]))⟩
  have (a b : ℚ) (p : 0 < (a : ℝ)) := (ae_restrict_iff' measurableSet_Icc).1 <|
    (key measurableSet_Icc (i a b p)).1.ae_eq_zero_of_forall_setIntegral_eq_zero fun s ms _ => by
      rw [Measure.restrict_restrict ms, (key (ms.inter measurableSet_Icc) ((i a b p).mono_set inter_subset_right)).2,
        z a b p _ inter_subset_right (ms.inter measurableSet_Icc)]
  simp only [← eventually_imp_distrib_left, ← ae_all_iff] at this
  filter_upwards [ae_of_ae_map measurable_pos.aemeasurable this] with σ h p
  obtain ⟨a, p, l⟩ := exists_rat_btwn p
  obtain ⟨b, u⟩ := exists_rat_gt (pos σ)
  exact (e σ).symm.trans (h a b p ⟨l.le, u.le⟩)

instance : IsClosed (Y.image (inertia D) : Set S3) := Y.isClosed_image isCompact_inertia

def baseDensity (σ : D) : ℝ≥0∞ := newton (Y.image (inertia D)) 1 (Real.exp (-pos σ / 2) • (Y.rot σ).1)

theorem lintegral_density (σ : D) : ∫⁻ τ, Y.density 1 1 (σ * τ) ∂haarLaw (inertia D) = baseDensity Y σ := by
  simp only [Y.density_eq, pos_coset]
  rw [Y.lintegral_newton_left', smul_one_mul, newton_one_inv, baseDensity]

theorem baseDensity_eq {q} (m : (σ, q) ∈ Y.graph) : baseDensity Y σ = newton (Y.image (inertia D)) 1 (Real.exp (-pos σ / 2) • q.1) := by
  rw [baseDensity, ← newton_mul_mem_right (Y.H_le_image (inertia D) (Y.mem_graph.1 m)), smul_mul_assoc, ← Metric.unitSphere.coe_mul, mul_inv_cancel_left]

theorem continuous_baseDensity : Continuous (baseDensity Y) :=
  Y.continuous_comp_rot (f := fun σ q => newton (Y.image (inertia D)) 1 (Real.exp (-pos σ / 2) • q.1)) (by fun_prop) continuous_id
    fun _ _ m => (baseDensity_eq Y m).symm

theorem exists_base : ∃ ρ : ℝ → ℝ≥0∞, Measurable ρ ∧ (∀ σ, ρ (pos σ) = baseDensity Y σ) ∧ (Y.measure 1 1).map pos = ((haar D).map pos).withDensity ρ := by
  obtain ⟨ρ, m, e⟩ := exists_factor (continuous_baseDensity Y).measurable fun σ τ => by
    simpa [← lintegral_density, mul_assoc] using lintegral_mul_left_eq_self (μ := haarLaw _) (fun τ : inertia D => Y.density 1 1 (σ * τ)) τ
  refine ⟨ρ, m, e, Measure.ext_of_lintegral _ fun f k => ?_⟩
  have d : Measurable (Y.density 1 1) := Continuous.measurable (by fun_prop)
  rw [lintegral_withDensity_eq_lintegral_mul _ m k, lintegral_map k measurable_pos, lintegral_map (m.mul k) measurable_pos, Shape.measure,
    lintegral_withDensity_eq_lintegral_mul _ d (by fun_prop), ← preserving_coset.lintegral_comp (by fun_prop), lintegral_prod _ (by fun_prop)]
  simp only [Pi.mul_apply, pos_coset, e, ← lintegral_density]
  exact lintegral_congr fun σ => lintegral_mul_const _ (by fun_prop)

end QuaternionForms.Cone
