import Gln.GaussianModel.QuaternionForms.Position.UnitQuaternions.Shape
import Gln.GaussianModel.QuaternionForms.Position.UnitQuaternions.NewtonianPotential

noncomputable section
namespace QuaternionForms.Shape
open MeasureTheory Quaternion Set Filter Topology Function Spin
open scoped ENNReal
variable {D : Type*} [Group D] [TopologicalSpace D] (S : Shape D) {N : Subgroup D}

theorem continuous_newton {X : Type*} [TopologicalSpace X] {a b : X → ℍ} {σ : X → D} (ca : Continuous a) (cb : Continuous b) (cσ : Continuous σ) :
    Continuous fun x => newton S.H (a x) (b x * (S.rot (σ x)).1⁻¹) :=
  S.continuous_comp_rot (f := fun x q => newton S.H (a x) (b x * q⁻¹.1))
    (QuaternionForms.continuous_newton ca.fst' (cb.fst'.mul continuous_snd.inv.subtype_val)) cσ fun _ _ m => (S.newton_rot m _ _).symm

variable [MeasurableSpace D]

theorem measurable_newton [OpensMeasurableSpace D] {X : Type*} [MeasurableSpace X] {a b : X → ℍ} {σ : X → D}
    (ma : Measurable a) (mb : Measurable b) (mσ : Measurable σ) : Measurable fun x => newton S.H (a x) (b x * (S.rot (σ x)).1⁻¹) :=
  have := (S.continuous_newton (X := (ℍ × ℍ) × D) continuous_fst.fst continuous_fst.snd continuous_snd).measurable.comp ((ma.prodMk mb).prodMk mσ)
  this

theorem measurable_mul_rot [OpensMeasurableSpace D] {Y : Type*} [MeasurableSpace Y] {f : S3 → Y} (m : Measurable f)
    (i : ∀ q, ∀ h ∈ S.H, f (q * h) = f q) : Measurable fun x : S3 × D => f (x.1 * S.rot x.2) := by
  let F : S3 ⧸ S.H → Y := Quotient.lift f fun p q h => by simpa using (i p _ (QuotientGroup.leftRel_apply.1 h)).symm
  have c : Continuous fun x : S3 × D => x.1 • (S.rot x.2 : S3 ⧸ S.H) := continuous_fst.smul S.continuous_rot.snd'
  exact (show Measurable F from measurable_from_quotient.2 m).comp c.measurable

theorem measurable_comp_rot [OpensMeasurableSpace D] {Y : Type*} [MeasurableSpace Y] {f : S3 → Y} (m : Measurable f)
    (i : ∀ q, ∀ h ∈ S.H, f (q * h) = f q) : Measurable fun σ => f (S.rot σ) := by
  simpa [comp_def] using (S.measurable_mul_rot m i).comp (measurable_prodMk_left (x := 1))

variable [IsTopologicalGroup D] [BorelSpace D]

section
variable {μ : Measure D} [IsProbabilityMeasure μ] (c : IsCompact (N : Set D)) (mem : ∀ᵐ τ ∂μ, τ ∈ N) (inv : ∀ τ ∈ N, μ.map (τ * ·) = μ)
include c mem inv

theorem lintegral_rot {f : S3 → ℝ≥0∞} (m : Measurable f) (i : ∀ q, ∀ h ∈ S.H, f (q * h) = f q) :
    ∫⁻ τ, f (S.rot τ) ∂μ = ∫⁻ q, f q ∂haarOn (S.image N) := by
  have := S.isClosed_image c
  refine (lintegral_const_on (K := S.image N) fun q k => ?_).symm.trans
    ((lintegral_lintegral_swap (ν := μ) (f := fun q τ => f (q * S.rot τ)) (S.measurable_mul_rot m i).aemeasurable).trans ?_)
  · obtain ⟨σ, n, k⟩ := S.mem_image.1 k
    conv_rhs => rw [← inv σ n, (measurableEmbedding_mulLeft σ).lintegral_map]
    exact lintegral_congr fun τ => by simpa using i (S.rot (σ * τ)) _ (S.mem_graph.1 (S.graph.mul_mem k (S.rot_mem τ)))
  · exact (lintegral_congr_ae (mem.mono fun τ n => lintegral_haarOn_mul_right (S.rot_mem_image n) f)).trans (by simp)

theorem integral_rot {f : S3 → ℝ} (m : Measurable f) (i : ∀ q, ∀ h ∈ S.H, f (q * h) = f q) :
    ∫ τ, f (S.rot τ) ∂μ = ∫ q, f q ∂haarOn (S.image N) := by
  have k := S.measurable_comp_rot m i
  refine (integral_map k.aemeasurable aestronglyMeasurable_id).symm.trans (.trans ?_ (integral_map m.aemeasurable aestronglyMeasurable_id))
  congr 1
  refine Measure.ext_of_lintegral _ fun F n => ?_
  rw [lintegral_map n k, lintegral_map n m]; exact S.lintegral_rot c mem inv (n.comp m) fun q h k => congrArg F (i q h k)

theorem lintegral_newton (a b : ℍ) : ∫⁻ τ, newton S.H a (b * (S.rot τ).1⁻¹) ∂μ = newton (S.image N) a b := by
  have := S.isClosed_image c
  rw [newton_comm, ← QuaternionForms.lintegral_newton (S.H_le_image N), ← S.lintegral_rot c mem inv (by fun_prop) fun q h m => by
    simp [← mul_assoc, newton_mul_mem_right m]]
  simp only [newton_rot_left, newton_comm S.H b]

theorem lintegral_newton_right (σ : D) (a b : ℍ) :
    ∫⁻ τ, newton S.H a (b * (S.rot (τ * σ)).1⁻¹) ∂μ = newton (S.image N) a (b * (S.rot σ).1⁻¹) := by
  simp only [newton_rot_mul, S.lintegral_newton c mem inv]

theorem lintegral_newton_left [N.Normal] (σ : D) (a b : ℍ) :
    ∫⁻ τ, newton S.H a (b * (S.rot (σ * τ)).1⁻¹) ∂μ = newton (S.image N) a (b * (S.rot σ).1⁻¹) := by
  have := S.isClosed_image c
  simp only [newton_rot_mul, S.newton_rot_left σ, S.lintegral_newton c mem inv, newton_mul_inv (S.mem_normalizer_image (N := N) (S.rot_mem σ))]

end

variable [cN : CompactSpace N] (μ : Measure N) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

theorem lintegral_rot' {f : S3 → ℝ≥0∞} (m : Measurable f) (i : ∀ q, ∀ h ∈ S.H, f (q * h) = f q) :
    ∫⁻ τ, f (S.rot τ.1) ∂μ = ∫⁻ q, f q ∂haarOn (S.image N) := by
  have := (S.comap N.subtype continuous_subtype_val).lintegral_rot (N := ⊤) (μ := μ) isCompact_univ (by simp) (fun τ _ => map_mul_left_eq_self μ τ) m i
  rwa [S.comap_image N.subtype continuous_subtype_val, ← MonoidHom.range_eq_map, N.range_subtype] at this

theorem lintegral_newton' (a b : ℍ) : ∫⁻ τ, newton S.H a (b * (S.rot τ.1).1⁻¹) ∂μ = newton (S.image N) a b := by
  have := (S.comap N.subtype continuous_subtype_val).lintegral_newton (N := ⊤) (μ := μ) isCompact_univ (by simp) (fun τ _ => map_mul_left_eq_self μ τ) a b
  rwa [S.comap_image N.subtype continuous_subtype_val, ← MonoidHom.range_eq_map, N.range_subtype] at this

theorem lintegral_newton_right' (σ : D) (a b : ℍ) :
    ∫⁻ τ, newton S.H a (b * (S.rot (τ.1 * σ)).1⁻¹) ∂μ = newton (S.image N) a (b * (S.rot σ).1⁻¹) := by
  simp only [newton_rot_mul, S.lintegral_newton']

theorem lintegral_newton_left' [N.Normal] (σ : D) (a b : ℍ) :
    ∫⁻ τ, newton S.H a (b * (S.rot (σ * τ.1)).1⁻¹) ∂μ = newton (S.image N) a (b * (S.rot σ).1⁻¹) := by
  simp only [newton_rot_mul, S.newton_rot_left σ, S.lintegral_newton', newton_mul_inv (S.mem_normalizer_image (N := N) (S.rot_mem σ))]

end QuaternionForms.Shape
