import Gln.GaussianModel.RankTwo.Automorphic.Measure.Defs
import Gln.GaussianModel.Foundations.Ideles.SiteEquidistribution
import Gln.GaussianModel.MaassForms.Adelic.Measure.FundamentalDomain

noncomputable section
namespace Automorphic
open NumberField MeasureTheory Topology Filter Set Function GaussianFoundations.Ideles Maass.Adelic.AdelicHaarMeasure
open scoped ENNReal Pointwise
variable {F : Type} [Field F] [NumberField F] {E : Type*}

instance countable_units : Countable Fˣ := have := countable F; Units.val_injective.countable

theorem finite_diag {K : Set (Idele F)} (c : IsCompact K) : (diag ⁻¹' K).Finite :=
  ((finite_of_isCompact (c.image Units.continuous_val)).preimage Units.val_injective.injOn).subset fun _ m => ⟨_, m, rfl⟩

instance discrete_principal : DiscreteTopology (IdeleGroup.principalSubgroup (𝓞 F) F) := by
  obtain ⟨K, c, n⟩ := exists_compact_mem_nhds (1 : Idele F)
  refine discreteTopology_of_isOpen_singleton_one (isOpen_singleton_of_finite_mem_nhds _ (continuousAt_subtype_val.preimage_mem_nhds n)
    ((((finite_diag c).image diag).preimage Subtype.val_injective.injOn).subset ?_))
  rintro ⟨_, a, rfl⟩ m; exact ⟨a, m, rfl⟩

variable (F) in
theorem exists_rep : ∃ σ : Class F → Idele F, Measurable σ ∧ ∀ c, (σ c : Class F) = c := by
  have : PolishSpace (Idele F) := polish
  have : Countable (IdeleGroup.principalSubgroup (𝓞 F) F) := (countable_range diag).to_subtype
  obtain ⟨s, t⟩ := exists_transversal (IdeleGroup.principalSubgroup (𝓞 F) F)
  obtain ⟨σ, m, e, -⟩ := t.exists_section
  exact ⟨σ, m.mono (CosetSpace.borelSpace (N := IdeleGroup.principalSubgroup (𝓞 F) F)).1.le le_rfl, e⟩

def classRep : Class F → Idele F := (exists_rep F).choose
@[fun_prop] theorem measurable_classRep : Measurable (classRep (F := F)) := (exists_rep F).choose_spec.1
@[simp] theorem mk_classRep (c : Class F) : (classRep c : Class F) = c := (exists_rep F).choose_spec.2 c
@[simp] theorem mk_diag (a : Fˣ) : (diag a : Class F) = 1 := (QuotientGroup.eq_one_iff _).2 ⟨a, rfl⟩

def classSum [AddCommMonoid E] [TopologicalSpace E] (H : Idele F → E) (c : Class F) : E := ∑' a : Fˣ, H (diag a * classRep c)

theorem classSum_mk [AddCommMonoid E] [TopologicalSpace E] (H : Idele F → E) (y : Idele F) : classSum H y = ∑' a : Fˣ, H (diag a * y) := by
  obtain ⟨b, (e : diag b = _)⟩ := QuotientGroup.eq_iff_div_mem.1 (mk_classRep (y : Class F))
  rw [← (Equiv.mulRight b).tsum_eq]
  simp only [classSum, Equiv.coe_mulRight, map_mul, mul_assoc, e, div_mul_cancel]

variable (F) in
irreducible_def ideleHaar : Measure (Idele F) := .sum fun a : Fˣ => volume.map fun c => diag a * classRep c

instance (priority := high) instMeasureSpaceIdele : MeasureSpace (Idele F) := ⟨ideleHaar F⟩

theorem volume_idele : volume = .sum fun a : Fˣ => volume.map fun c => diag a * classRep c := ideleHaar_def F

theorem lintegral_classSum {H : Idele F → ℝ≥0∞} (m : Measurable H) : ∫⁻ c, classSum H c = ∫⁻ y, H y := by
  rw [volume_idele, lintegral_sum_measure]
  exact (lintegral_tsum fun _ => by fun_prop).trans (tsum_congr fun _ => (lintegral_map m (by fun_prop)).symm)

instance instIsMulLeftInvariantIdeleVolume : (volume : Measure (Idele F)).IsMulLeftInvariant := ⟨fun x => Measure.ext_of_lintegral _ fun H m => by
  rw [lintegral_map m (by fun_prop), ← lintegral_classSum m, ← lintegral_classSum (by fun_prop), ← lintegral_mul_left_eq_self (classSum H) x]
  refine lintegral_congr (QuotientGroup.mk_surjective.forall.2 fun y => ?_)
  simp only [← QuotientGroup.mk_mul, classSum_mk, mul_left_comm]⟩

theorem classSum_indicator {K : Set (Idele F)} (y : Idele F) (H : Class F → ℝ≥0∞) :
    classSum (K.indicator fun y => H y) y = {a | diag a * y ∈ K}.encard * H y := by
  classical
  rw [classSum_mk, ← ENNReal.tsum_set_const, tsum_subtype _ fun _ => H y]
  exact tsum_congr fun a => by simp only [indicator_apply, mem_ofPred_eq, QuotientGroup.mk_mul, mk_diag, one_mul]

instance instIsFiniteMeasureOnCompactsIdeleVolume : IsFiniteMeasureOnCompacts (volume : Measure (Idele F)) := ⟨fun K k => by
  have c : IsCompact ((↑) '' K : Set (Class F)) := k.image continuous_quot_mk
  rw [← lintegral_indicator_one k.measurableSet, ← lintegral_classSum (measurable_one.indicator k.measurableSet)]
  refine ((lintegral_mono (QuotientGroup.mk_surjective.forall.2 fun y => (classSum_indicator y 1).trans_le ?_)).trans_eq
    (lintegral_indicator_const c.measurableSet (diag ⁻¹' (K * K⁻¹)).encard)).trans_lt (ENNReal.mul_lt_top (by simpa using finite_diag (k.mul k.inv)) c.measure_lt_top)
  obtain e | ⟨b, m⟩ := {a | diag a * y ∈ K}.eq_empty_or_nonempty
  · simp [e]
  rw [indicator_of_mem (s := _ '' K) ⟨_, m, by rw [QuotientGroup.mk_mul, mk_diag, one_mul]⟩, Pi.one_apply, mul_one, ENat.toENNReal_le]
  exact encard_le_encard_of_injOn (fun a n => ⟨_, n, _, inv_mem_inv.2 m.out, by simp only [← div_eq_mul_inv, mul_div_mul_right_eq_div, map_div]⟩) (div_left_injective (b := b)).injOn⟩

instance instNeZeroMeasureIdeleVolume : NeZero (volume : Measure (Idele F)) := ⟨fun h => by simpa [h, classSum, NeZero.ne] using lintegral_classSum (F := F) (measurable_const (a := 1))⟩
instance instIsHaarMeasureIdeleVolume : (volume : Measure (Idele F)).IsHaarMeasure := ⟨⟩
instance instIsMulRightInvariantIdeleVolume : (volume : Measure (Idele F)).IsMulRightInvariant := inferInstance
instance instIsInvInvariantIdeleVolume : (volume : Measure (Idele F)).IsInvInvariant := invInvariant _
instance instIsMulRightInvariantClassVolume : (volume : Measure (Class F)).IsMulRightInvariant := ⟨fun g => by simpa only [mul_comm] using map_mul_left_eq_self volume g⟩
instance instIsInvInvariantClassVolume : (volume : Measure (Class F)).IsInvInvariant := invInvariant _

theorem integral_classSum [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Idele F → E} (h : Integrable H) :
    Integrable (classSum H) ∧ ∫ c, classSum H c = ∫ y, H y := by
  rw [volume_idele] at h ⊢
  have m (a : Fˣ) : AEMeasurable fun c => diag a * classRep c := by fun_prop
  have i := aestronglyMeasurable_sum_measure_iff.1 h.1
  have a (a : Fˣ) : AEStronglyMeasurable fun c => H (diag a * classRep c) := (i a).comp_aemeasurable (m a)
  have t := h.2
  simp only [HasFiniteIntegral, lintegral_sum_measure, lintegral_map' (i _).enorm (m _)] at t
  exact ⟨⟨.tsum a, (lintegral_mono fun _ => enorm_tsum_le_tsum_enorm).trans_lt ((lintegral_tsum fun γ => (a γ).enorm).trans_lt t)⟩,
    (integral_tsum a t.ne).trans ((integral_sum_measure h).trans (tsum_congr fun a => integral_map (m a) (i a))).symm⟩

end Automorphic
