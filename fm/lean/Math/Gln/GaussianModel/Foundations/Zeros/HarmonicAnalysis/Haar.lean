import Gln.GaussianModel.Foundations.Flow.HaarVolume

noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Measure Filter Topology Set
variable (Z : Flow)

def haar : Measure Z.ker := haarMeasure ⊤

instance : IsHaarMeasure (haar Z) := isHaarMeasure_haarMeasure _
instance : IsProbabilityMeasure (haar Z) := ⟨haarMeasure_self⟩

instance : IsMulRightInvariant (haar Z) := ⟨fun g => by
  have : IsProbabilityMeasure ((haar Z).map (· * g)) := ⟨by rw [map_apply (by fun_prop) .univ]; simp⟩
  exact isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

instance : IsInvInvariant (haar Z) := ⟨by
  rw [haarMeasure_unique (haar Z).inv ⊤]
  change _ • haar Z = _
  simp⟩

def toKer : Z →* Z.ker := Z.phase.codRestrict _ Z.pos_phase

@[fun_prop] theorem continuous_toKer : Continuous (toKer Z) := Z.continuous_phase.subtype_mk _
theorem coe_toKer (z : Z) : (toKer Z z : Z) = Z.phase z := rfl
@[simp] theorem pos_coe_ker (g : Z.ker) : Z.pos g = 0 := g.2
@[simp] theorem toKer_coe (g : Z.ker) : toKer Z g = g := by ext; simp [coe_toKer, Z.phase_apply]
@[simp] theorem toKer_real (t : ℝ) : toKer Z (Z.real t) = 1 := by ext; simp [coe_toKer, Z.phase_apply, Z.real_neg]

def split : ℝ × Z.ker ≃ₜ Z where
  toFun p := Z.real p.1 * p.2
  invFun z := (Z.pos z, toKer Z z)
  left_inv _ := by simp
  right_inv := Z.real_mul_phase

@[simp] theorem split_apply (p) : split Z p = Z.real p.1 * p.2 := rfl

theorem measurePreserving_split : MeasurePreserving (split Z) (volume.prod (haar Z)) volume := by
  have m : MeasurePreserving (split Z) (volume.prod (haar Z)) _ := ⟨(split Z).measurable, rfl⟩
  have : IsMulLeftInvariant ((volume.prod (haar Z)).map (split Z)) := ⟨(split Z).surjective.forall.2 fun p =>
    (m.of_semiconj ((measurePreserving_add_left volume p.1).prod (measurePreserving_mul_left (haar Z) p.2)) (fun q => by
      change Z.real (p.1 + q.1) * (p.2 * q.2) = Z.real p.1 * p.2 * (Z.real q.1 * q.2)
      simp only [Z.real_add, mul_assoc, Z.real_comm q.1]) (by fun_prop)).map_eq⟩
  refine ⟨m.1, Z.eq_volume _ ⟨Z.measurable_pos, ?_⟩⟩
  simp [Measure.map_map Z.measurable_pos m.1, Function.comp_def]

variable {Z} {E : Type*} [NormedAddCommGroup E]

theorem integrable_haar {c : Z.ker → E} (h : Continuous c) : Integrable c (haar Z) := h.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integrable_split {f : Z → E} : Integrable (fun p : ℝ × Z.ker => f (Z.real p.1 * p.2)) (volume.prod (haar Z)) ↔ Integrable f :=
  (measurePreserving_split Z).integrable_comp_emb (split Z).measurableEmbedding

theorem lintegral_split {f : Z → ENNReal} (m : Measurable f) : ∫⁻ z, f z = ∫⁻ ξ, ∫⁻ g, f (Z.real ξ * g) ∂haar Z := by
  rw [← (measurePreserving_split Z).lintegral_comp m]; exact lintegral_prod _ (m.comp (split Z).measurable).aemeasurable

theorem integrable_comp_pos {φ : ℝ → E} (h : Integrable φ) : Integrable fun z => φ (Z.pos z) :=
  Z.measurePreserving_pos.integrable_comp_of_integrable h

theorem hasCompactSupport_comp_pos {φ : ℝ → E} (h : HasCompactSupport φ) : HasCompactSupport fun z => φ (Z.pos z) :=
  .intro (Z.isCompact_preimage_pos h) fun _ => image_eq_zero_of_notMem_tsupport (f := φ)

variable [NormedSpace ℝ E]

theorem integral_eq_prod (f : Z → E) : ∫ z, f z = ∫ p : ℝ × Z.ker, f (Z.real p.1 * p.2) ∂volume.prod (haar Z) :=
  ((measurePreserving_split Z).integral_comp (split Z).measurableEmbedding f).symm

theorem integral_split {f : Z → E} (h : Integrable f) : ∫ z, f z = ∫ ξ, ∫ g, f (Z.real ξ * g) ∂haar Z := by
  rw [integral_eq_prod, integral_prod _ (integrable_split.2 h)]

theorem integral_split' {f : Z → E} (h : Integrable f) : ∫ z, f z = ∫ g, (∫ ξ, f (Z.real ξ * g)) ∂haar Z := by
  rw [integral_eq_prod, integral_prod_symm _ (integrable_split.2 h)]

theorem integral_pos_mul {𝕜 : Type*} [RCLike 𝕜] (φ : ℝ → 𝕜) {c : Z → 𝕜} (h : ∀ t z, c (Z.real t * z) = c z) :
    ∫ z, φ (Z.pos z) * c z = (∫ ξ, φ ξ) * ∫ g, c g ∂haar Z := by
  rw [integral_eq_prod, ← integral_prod_mul]; simp [h]

theorem integral_comp_pos (φ : ℝ → E) : ∫ z, φ (Z.pos z) = ∫ ξ, φ ξ := by simp [integral_eq_prod, integral_fun_fst]

theorem continuous_mean {X : Type*} [TopologicalSpace X] {f : X → Z.ker → E} (h : Continuous fun p : X × Z.ker => f p.1 p.2) :
    Continuous fun x => ∫ g, f x g ∂haar Z :=
  continuousOn_univ.1 (continuousOn_integral_of_compact_support isCompact_univ h.continuousOn (by simp))

end GaussianFoundations.Zeros
