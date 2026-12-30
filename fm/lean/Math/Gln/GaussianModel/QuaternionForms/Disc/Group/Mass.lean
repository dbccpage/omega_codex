import Gln.GaussianModel.QuaternionForms.Disc.Group.Homomorphisms

noncomputable section
namespace QuaternionForms
open Set Function Filter Topology MeasureTheory
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false

variable {D D' : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D'] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {σ τ : D} {a b c ℓ ε : ℝ} {K U V : Set D} {μ ν : Measure D} {A B B' C C' P P' Q Q' : Profile D}

namespace Profile

theorem exists_bound (P : Profile D) : ∃ c > 0, ∀ σ, P σ ≤ c :=
  let ⟨c, h⟩ := P.continuous.bddAbove_range_of_hasCompactSupport P.compact
  ⟨max c 1, by simp, fun σ => le_max_of_le_left (h ⟨σ, rfl⟩)⟩

theorem integrable (P : Profile D) (μ : Measure D) [IsFiniteMeasureOnCompacts μ] : Integrable P μ := P.continuous.integrable_of_hasCompactSupport P.compact
@[simp] theorem mass_add (P Q : Profile D) : (P + Q).mass = P.mass + Q.mass := integral_add (P.integrable _) (Q.integrable _)

@[simp] theorem mass_sum {ι : Type*} (s : Finset ι) (P : ι → Profile D) : (∑ i ∈ s, P i).mass = ∑ i ∈ s, (P i).mass :=
  map_sum (⟨⟨mass, mass_zero⟩, mass_add⟩ : Profile D →+ ℝ) P s

@[simp] theorem mass_smul (c : ℝ) (P : Profile D) : (c • P).mass = max c 0 * P.mass := integral_const_mul ..
@[simp] theorem mass_shift (P : Profile D) (τ : D) : (P.shift τ).mass = P.mass := integral_mul_right_eq_self P τ⁻¹
@[simp] theorem mass_sharp (P : Profile D) (τ : D) : (P.sharp τ).mass = expo τ * P.mass := by simp [mass, integral_const_mul, integral_mul_left_eq_self]
theorem mass_adj (P : Profile D) : P.adj.mass = ∫ σ, expo σ * P σ ∂haar D := by rw [mass, ← integral_inv_eq_self]; simp
@[gcongr] theorem mass_mono (h : P ≤ Q) : P.mass ≤ Q.mass := integral_mono (P.integrable _) (Q.integrable _) h

theorem mass_adj_le (h : ∀ σ ∈ tsupport P, expo σ ≤ c) : P.adj.mass ≤ c * P.mass := by
  rw [mass, mass, ← integral_inv_eq_self, ← integral_const_mul]
  refine integral_mono (P.adj.integrable _).comp_inv ((P.integrable _).const_mul c) fun σ => ?_
  by_cases m : σ ∈ tsupport P
  exacts [by simpa using mul_le_mul_of_nonneg_right (h σ m) (P.nonneg σ), by simp [eq_zero_of_notMem m]]

theorem le_mass_adj (h : ∀ σ ∈ tsupport P, c ≤ expo σ) : c * P.mass ≤ P.adj.mass := by
  rw [mass, mass, ← integral_inv_eq_self P.adj, ← integral_const_mul]
  refine integral_mono ((P.integrable _).const_mul c) (P.adj.integrable _).comp_inv fun σ => ?_
  by_cases m : σ ∈ tsupport P
  exacts [by simpa using mul_le_mul_of_nonneg_right (h σ m) (P.nonneg σ), by simp [eq_zero_of_notMem m]]

theorem mass_comap (P : Profile D) {π : ScaledHom D' D} (h : Surjective π) : (P.comap π).mass = P.mass := by
  rw [mass, mass, ← π.map_haar h, integral_map (by fun_prop) (by fun_prop)]; rfl

@[simp] theorem mass_pos : 0 < P.mass ↔ P ≠ 0 := ⟨by rintro h rfl; simp at h, fun h => let ⟨_, k⟩ := ne_zero_iff.1 h
  P.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero P.compact P.nonneg k.ne'⟩

@[simp] theorem mass_eq_zero : P.mass = 0 ↔ P = 0 := by rw [← not_iff_not]; exact P.mass_nonneg.lt_iff_ne'.symm.trans mass_pos

theorem mass_sup_add_inf (P Q : Profile D) : (P ⊔ Q).mass + (P ⊓ Q).mass = P.mass + Q.mass := by
  rw [← mass_add, ← mass_add]; congr 1; ext; simp

theorem mass_sub (P Q : Profile D) : (P - Q).mass = (P ⊔ Q).mass - Q.mass := by rw [eq_sub_iff_add_eq, ← mass_add]; congr 1; ext; simp [max_add]

theorem lintegral_haar (P : Profile D) : ∫⁻ σ, .ofReal (P σ) ∂haar D = .ofReal P.mass :=
  (ofReal_integral_eq_lintegral_ofReal (P.integrable _) (.of_forall P.nonneg)).symm

theorem measure_le_lintegral (μ : Measure D) (h : ∀ σ ∈ K, P σ = 1) : μ K ≤ ∫⁻ σ, .ofReal (P σ) ∂μ :=
  meas_le_lintegral₀ (by fun_prop) fun σ m => by simp [h σ m]

theorem lintegral_le_measure (μ : Measure D) (s : tsupport P ⊆ U) (h : ∀ σ, P σ ≤ c) : ∫⁻ σ, .ofReal (P σ) ∂μ ≤ .ofReal c * μ U :=
  (lintegral_mono (le_indicator (fun σ _ => ENNReal.ofReal_le_ofReal (h σ)) fun σ n => by simp [eq_zero_of_notMem (mt (@s σ) n)])).trans
    (lintegral_indicator_const_le ..)

theorem lintegral_lt_top (h : μ (tsupport P) < ⊤) : ∫⁻ σ, .ofReal (P σ) ∂μ < ⊤ :=
  let ⟨_, _, k⟩ := P.exists_bound
  (lintegral_le_measure μ le_rfl k).trans_lt (ENNReal.mul_lt_top (by simp) h)

@[simp] theorem measure_univ (P : Profile D) : P.measure univ = .ofReal P.mass := by simp [measure, lintegral_haar]
@[simp] theorem measure_real_univ (P : Profile D) : P.measure.real univ = P.mass := by simp [Measure.real]
instance isFiniteMeasure (P : Profile D) : IsFiniteMeasure P.measure := ⟨by simp⟩

theorem lintegral_measure (P : Profile D) (f : D → ℝ≥0∞) : ∫⁻ σ, f σ ∂P.measure = ∫⁻ σ, .ofReal (P σ) * f σ ∂haar D :=
  lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop) (by simp) f

theorem integral_measure (P : Profile D) (f : D → E) : ∫ σ, f σ ∂P.measure = ∫ σ, P σ • f σ ∂haar D := by
  rw [measure, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]; simp

theorem ae_pos (P : Profile D) : ∀ᵐ σ ∂P.measure, 0 < P σ := (ae_withDensity_iff (by fun_prop)).2 (by simp)

theorem restrict_measure (P : Profile D) : P.measure.restrict (tsupport P) = P.measure :=
  Measure.restrict_eq_self_of_ae_mem (P.ae_pos.mono fun _ => mem_tsupport)

theorem integrable_measure (P : Profile D) {f : D → E} (h : ContinuousOn f (tsupport P)) : Integrable f P.measure :=
  P.restrict_measure ▸ h.integrableOn_compact P.compact

@[simp] theorem measure_zero : (0 : Profile D).measure = 0 := by simp [measure]

@[simp] theorem measure_add (P Q : Profile D) : (P + Q).measure = P.measure + Q.measure := by
  rw [measure, measure, measure, ← withDensity_add_left (by fun_prop)]; congr 1; ext; simp [ENNReal.ofReal_add]

@[simp] theorem measure_smul (c : ℝ) (P : Profile D) : (c • P).measure = ENNReal.ofReal c • P.measure := by
  rw [measure, measure, ← withDensity_smul _ (by fun_prop)]; congr 1; ext; simp [ENNReal.ofReal_mul]

theorem lintegral_shift (P : Profile D) (τ : D) (f : D → ℝ≥0∞) : ∫⁻ σ, f σ ∂(P.shift τ).measure = ∫⁻ σ, f (σ * τ) ∂P.measure := by
  rw [lintegral_measure, lintegral_measure, ← lintegral_mul_right_eq_self _ τ]; simp

theorem integral_shift (P : Profile D) (τ : D) (f : D → E) : ∫ σ, f σ ∂(P.shift τ).measure = ∫ σ, f (σ * τ) ∂P.measure := by
  rw [integral_measure, integral_measure, ← integral_mul_right_eq_self _ τ]; simp

theorem measure_shift (P : Profile D) (τ : D) : (P.shift τ).measure = P.measure.map (· * τ) :=
  Measure.ext_of_lintegral _ fun f h => by rw [lintegral_map h (by fun_prop), lintegral_shift]

theorem measure_sharp (P : Profile D) (τ : D) : (P.sharp τ).measure = ENNReal.ofReal (expo τ) • P.measure.map (τ⁻¹ * ·) :=
  Measure.ext_of_lintegral _ fun f h => by
    rw [lintegral_smul_measure, lintegral_map h (by fun_prop), lintegral_measure, lintegral_measure, ← lintegral_mul_left_eq_self _ τ⁻¹]
    simp [ENNReal.ofReal_mul, mul_assoc, lintegral_const_mul']

theorem lintegral_adj (P : Profile D) (f : D → ℝ≥0∞) : ∫⁻ σ, f σ ∂P.adj.measure = ∫⁻ σ, .ofReal (expo σ) * f σ⁻¹ ∂P.measure := by
  rw [lintegral_measure, lintegral_measure, ← lintegral_inv_eq_self]; simp [ENNReal.ofReal_mul, mul_assoc, mul_left_comm]

theorem integral_adj (P : Profile D) (f : D → E) : ∫ σ, f σ ∂P.adj.measure = ∫ σ, expo σ • f σ⁻¹ ∂P.measure := by
  rw [integral_measure, integral_measure, ← integral_inv_eq_self]; simp [smul_smul, mul_comm]

theorem map_measure_comap (P : Profile D) {π : ScaledHom D' D} (h : Surjective π) : (P.comap π).measure.map π = P.measure :=
  Measure.ext_of_lintegral _ fun f k => by
    rw [lintegral_map k π.measurable, lintegral_measure, lintegral_measure, ← (π.measurePreserving h).lintegral_comp (by fun_prop)]; rfl

@[gcongr] theorem measure_mono (h : P ≤ Q) : P.measure ≤ Q.measure := withDensity_mono (.of_forall fun σ => ENNReal.ofReal_le_ofReal (h σ))

theorem measure_le_iff : P.measure ≤ Q.measure ↔ P ≤ Q := by
  refine ⟨fun h σ => ?_, measure_mono⟩
  have k : (fun σ => ENNReal.ofReal (P σ)) ≤ᵐ[haar D] fun σ => .ofReal (Q σ) :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (by fun_prop) fun s m _ => by simpa [measure, m] using h s
  exact closure_minimal (t := {σ | P σ ≤ Q σ}) (by simp) (isClosed_le P.continuous Q.continuous) (Measure.dense_of_ae k σ)

theorem measure_injective : Injective (measure : Profile D → _) := fun _ _ h => (measure_le_iff.1 h.le).antisymm (measure_le_iff.1 h.ge)

@[simp] theorem support_measure (P : Profile D) : P.measure.support = tsupport P := by
  refine (Measure.support_subset_of_isClosed (isClosed_tsupport _) (P.ae_pos.mono fun _ => mem_tsupport)).antisymm
    (closure_minimal (fun σ h => by_contra fun n => ?_) Measure.isClosed_support)
  have k := (withDensity_apply_eq_zero (by fun_prop)).1 P.measure.measure_compl_support
  exact ((isOpen_ne_fun (ENNReal.continuous_ofReal.comp P.continuous) continuous_const).inter Measure.isOpen_compl_support).measure_ne_zero (haar D)
    ⟨σ, by simpa using pos_iff.2 h, n⟩ k

end Profile
end QuaternionForms
