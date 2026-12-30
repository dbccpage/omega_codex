import Gln.GaussianModel.QuaternionForms.Disc.Group.Topology

noncomputable section
namespace QuaternionForms
open Set Function Filter Topology MeasureTheory
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false

variable {D D' : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D'] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {σ τ : D} {a b c ℓ ε : ℝ} {K U V : Set D} {μ ν : Measure D} {A B B' C C' P P' Q Q' : Profile D}

namespace Profile

theorem conv_apply (B C : Profile D) (σ : D) : B.conv C σ = ∫ τ, B (σ * τ⁻¹) * C τ ∂haar D := by
  rw [conv, of_apply, max_eq_left (integral_nonneg fun _ => mul_nonneg (by simp) (by simp))]
  · exact continuous_integral (continuous_const (y := C)) (by fun_prop) fun _ _ h => by simp [h]
  · refine .intro (B.isCompact_tsupport.mul C.isCompact_tsupport) fun σ n => integral_eq_zero_of_ae (.of_forall fun τ => by_contra fun h => ?_)
    exact n ⟨_, subset_tsupport _ (left_ne_zero_of_mul h), τ, subset_tsupport _ (right_ne_zero_of_mul h), by simp⟩

theorem conv_apply' (B C : Profile D) (σ : D) : B.conv C σ = ∫ τ, B τ * C (τ⁻¹ * σ) ∂haar D := by
  rw [conv_apply, ← integral_mul_right_eq_self _ σ, ← integral_inv_eq_self]; simp

theorem adj_conv_apply (B P : Profile D) (τ : D) : B.adj.conv P τ = ∫ σ, expo σ * B σ * P (σ * τ) ∂haar D := by
  rw [conv_apply', ← integral_inv_eq_self]; simp

theorem conv_eq (B C : Profile D) (σ : D) : B.conv C σ = ∫ τ, B.shift τ σ ∂C.measure := by simp [conv_apply, integral_measure, mul_comm]

theorem adj_conv_eq (B C : Profile D) (σ : D) : B.adj.conv C σ = ∫ τ, C.sharp τ σ ∂B.measure := by
  simp [adj_conv_apply, integral_measure, mul_assoc, mul_left_comm]

@[simp] theorem adj_conv (B C : Profile D) : (B.conv C).adj = C.adj.conv B.adj := by
  ext σ
  rw [adj_conv_apply, adj_apply, conv_apply, ← integral_const_mul]
  congr 1; ext τ; simp [field]

@[simp] theorem zero_conv (C : Profile D) : conv 0 C = 0 := by ext; simp [conv_apply]
@[simp] theorem conv_zero (B : Profile D) : B.conv 0 = 0 := by ext; simp [conv_apply]

theorem add_conv (A B C : Profile D) : (A + B).conv C = A.conv C + B.conv C := by
  ext; simp only [conv_eq, shift_add, add_apply]; apply integral_add <;> exact C.integrable_measure (by fun_prop)

theorem conv_add (A B C : Profile D) : A.conv (B + C) = A.conv B + A.conv C := by simpa using congrArg adj (add_conv B.adj C.adj A.adj)
@[simp] theorem smul_conv (c : ℝ) (B C : Profile D) : (c • B).conv C = c • B.conv C := by ext; simp [conv_eq, integral_const_mul]
@[simp] theorem conv_smul (c : ℝ) (B C : Profile D) : B.conv (c • C) = c • B.conv C := by ext; simp [conv_apply, mul_left_comm _ (max c 0), integral_const_mul]
theorem conv_shift (B C : Profile D) (τ : D) : B.conv (C.shift τ) = (B.conv C).shift τ := by ext; simp [conv_apply', mul_assoc]
theorem sharp_conv (B C : Profile D) (τ : D) : (B.sharp τ).conv C = (B.conv C).sharp τ := by ext; simp [conv_eq, mul_assoc, integral_const_mul]

theorem shift_conv_sharp (B C : Profile D) (τ : D) : (B.shift τ).conv (C.sharp τ) = expo τ • B.conv C := by
  ext
  rw [conv_apply, ← integral_mul_left_eq_self _ τ⁻¹]
  simp [conv_apply, mul_assoc, mul_left_comm _ (expo τ), integral_const_mul]

@[gcongr] theorem conv_mono (h : B ≤ B') (k : C ≤ C') : B.conv C ≤ B'.conv C' := by
  obtain ⟨B', rfl⟩ := exists_add_of_le h
  obtain ⟨C', rfl⟩ := exists_add_of_le k
  simp [add_conv, conv_add, add_assoc]

theorem conv_pos (h : 0 < B σ) (k : τ ∈ tsupport C) : 0 < B.conv C (σ * τ) := by
  obtain ⟨ρ, p, n⟩ := mem_closure_iff.1 k {ρ | 0 < B (σ * τ * ρ⁻¹)} (isOpen_lt continuous_const (by fun_prop)) (by simpa)
  rw [conv_apply]
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := ρ) (by fun_prop) C.compact.mul_left
    (fun _ => mul_nonneg (by simp) (by simp)) (mul_ne_zero (ne_of_gt p) n)

theorem tsupport_conv (B C : Profile D) : tsupport (B.conv C) = tsupport B * tsupport C := by
  refine (closure_minimal (fun σ h => ?_) (B.isCompact_tsupport.mul C.isCompact_tsupport).isClosed).antisymm (mul_subset_iff.2 fun σ m τ n =>
    map_mem_closure (f := (· * τ)) (by fun_prop) m fun σ m => (conv_pos (pos_iff.2 m) n).ne')
  obtain ⟨τ, h⟩ := exists_ne_zero_of_integral_ne_zero ((conv_apply B C σ).symm.trans_ne h)
  exact ⟨_, subset_tsupport _ (left_ne_zero_of_mul h), τ, subset_tsupport _ (right_ne_zero_of_mul h), by simp⟩

@[fun_prop] theorem continuous_conv {X : Type*} [TopologicalSpace X] {B C : X → Profile D} (h : Continuous B) (k : Continuous C) :
    Continuous fun x => (B x).conv (C x) := by
  refine continuous_of ?_ fun U o => ?_
  · simp only [conv_apply]; exact continuous_integral k.fst' (by fun_prop) fun _ _ h => by simp [h]
  · simp only [tsupport_conv, mul_subset_iff]
    exact isOpen_forall h (isOpen_forall k.fst' (o.preimage (f := fun z : (X × D) × D => z.1.2 * z.2) (by fun_prop)))

theorem exists_sFinite (μ : Measure D) : ∃ ν : Measure D, SFinite ν ∧ ∀ V, IsOpen V → μ V = ν V := by
  obtain ⟨T, c, f, e⟩ := TopologicalSpace.isOpen_sUnion_countable {V | IsOpen V ∧ μ V < ⊤} fun _ => And.left
  obtain ⟨S, s, d, t⟩ := (TopologicalSpace.IsSeparable.of_separableSpace (⋃₀ T)ᶜ).exists_countable_dense_subset
  have := c.to_subtype
  have := d.to_subtype
  have (V : T) : Fact (μ V < ⊤) := ⟨(f V.2).2⟩
  have : SFinite (μ.restrict (⋃₀ T)) := sUnion_eq_iUnion ▸ sFinite_of_absolutelyContinuous Measure.restrict_iUnion_le.absolutelyContinuous
  refine ⟨μ.restrict (⋃₀ T) + (⊤ : ℝ≥0∞) • Measure.sum fun σ : S => .dirac σ.1, inferInstance, fun V o => ?_⟩
  by_cases h : V ⊆ ⋃₀ T
  · have (σ : S) : σ.1 ∉ V := fun m => s σ.2 (h m)
    simp [μ.restrict_eq_self h, this, o.measurableSet]
  obtain ⟨σ, m, n⟩ := not_subset.1 h
  obtain ⟨τ, a, b⟩ := mem_closure_iff.1 (t n) V o m
  rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul, ENNReal.top_mul (by simpa using ⟨τ, b, a⟩), add_top]
  exact by_contra fun k => n (e ▸ ⟨V, ⟨o, Ne.lt_top k⟩, m⟩)

theorem lintegral_mean {F : D → Profile D} (c : Continuous F) (h : ∀ σ, P σ = ∫ τ, F τ σ ∂C.measure) (μ : Measure D) :
    ∫⁻ σ, .ofReal (P σ) ∂μ = ∫⁻ τ, ∫⁻ σ, .ofReal (F τ σ) ∂μ ∂C.measure := by
  obtain ⟨ν, _, k⟩ := exists_sFinite μ
  have e (Q : Profile D) : ∫⁻ σ, .ofReal (Q σ) ∂μ = ∫⁻ σ, .ofReal (Q σ) ∂ν := by
    simp only [lintegral_eq_lintegral_meas_lt _ (.of_forall Q.nonneg) Q.measurable.aemeasurable]
    exact lintegral_congr fun _ => k _ (isOpen_lt continuous_const Q.continuous)
  simp only [e]
  rw [← lintegral_lintegral_swap (Continuous.aemeasurable (f := fun z : D × D => F z.2 z.1) (by fun_prop)).ennreal_ofReal]
  exact lintegral_congr fun σ => h σ ▸ ofReal_integral_eq_lintegral_ofReal (C.integrable_measure (by fun_prop)) (.of_forall (by simp))

theorem lintegral_conv (B C : Profile D) (μ : Measure D) :
    ∫⁻ σ, .ofReal (B.conv C σ) ∂μ = ∫⁻ τ, ∫⁻ σ, .ofReal (B.shift τ σ) ∂μ ∂C.measure := lintegral_mean (by fun_prop) (conv_eq B C) μ

theorem lintegral_adj_conv (B P : Profile D) (μ : Measure D) :
    ∫⁻ σ, .ofReal (B.adj.conv P σ) ∂μ = ∫⁻ τ, ∫⁻ σ, .ofReal (P.sharp τ σ) ∂μ ∂B.measure := lintegral_mean (by fun_prop) (adj_conv_eq B P) μ

theorem measure_conv (B C : Profile D) : (B.conv C).measure = (B.measure.prod C.measure).map fun p => p.1 * p.2 := by
  ext s m
  have e (Q : Profile D) : Q.measure s = ∫⁻ σ in s, .ofReal (Q σ) ∂haar D := withDensity_apply _ m
  rw [e, lintegral_conv, Measure.map_apply measurable_mul m, Measure.prod_apply_symm (measurable_mul m)]
  exact lintegral_congr fun τ => by rw [← e, measure_shift, Measure.map_apply (by fun_prop) m]; rfl

@[simp] theorem mass_conv (B C : Profile D) : (B.conv C).mass = B.mass * C.mass := by
  simpa [Measure.real, Measure.map_apply measurable_mul, Measure.prod_apply, mul_comm] using congrArg (·.real univ) (measure_conv B C)

theorem conv_assoc (A B C : Profile D) : (A.conv B).conv C = A.conv (B.conv C) :=
  measure_injective (by simp only [measure_conv]; exact Measure.mconv_assoc ..)

theorem lintegral_measure_conv (B C : Profile D) {f : D → ℝ≥0∞} (h : Measurable f) :
    ∫⁻ σ, f σ ∂(B.conv C).measure = ∫⁻ σ, ∫⁻ τ, f (σ * τ) ∂C.measure ∂B.measure :=
  measure_conv B C ▸ Measure.lintegral_mconv h

theorem integral_measure_conv (B C : Profile D) {f : D → E} (h : ContinuousOn f (tsupport B * tsupport C)) :
    ∫ σ, f σ ∂(B.conv C).measure = ∫ σ, ∫ τ, f (σ * τ) ∂C.measure ∂B.measure := by
  have i := (B.conv C).integrable_measure (tsupport_conv B C ▸ h)
  rw [measure_conv] at i ⊢
  exact integral_mconv i

end Profile
end QuaternionForms
