import Gln.Reciprocity.FontaineMazur.Local.Parameters.Defs
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.Degree
import Gln.Reciprocity.FontaineMazur.Local.Towers.CompactGroups

noncomputable section

open NumberField Filter Topology MeasureTheory
open scoped Pointwise

namespace FontaineMazurTheory.Local.Parameters

variable {Ω : Type} [Field Ω] [CharZero Ω] {p : Nat.Primes} {𝔓 : PrimeAbove Ω p} {i j : ℕ} {φ ψ : 𝔓.group}

attribute [instance] PrimeAbove.isMaximal

theorem hasDegree_iff : HasDegree j φ ↔ IsFrobeniusPow 𝔓.ideal p j φ.val := Iff.rfl

theorem hasDegree_one : HasDegree 0 (1 : 𝔓.group) := isFrobeniusPow_zero.2 (one_mem _)

theorem HasDegree.mul (h : HasDegree i φ) (k : HasDegree j ψ) : HasDegree (i + j) (φ * ψ) := IsFrobeniusPow.mul h k

theorem HasDegree.pow (h : HasDegree j φ) (n : ℕ) : HasDegree (j * n) (φ ^ n) := IsFrobeniusPow.pow h n

theorem HasDegree.inv_mul (h : HasDegree i φ) (k : HasDegree (i + j) ψ) : HasDegree j (φ⁻¹ * ψ) :=
  IsFrobeniusPow.of_mul h (by simpa [hasDegree_iff] using k)

theorem HasDegree.conj (h : HasDegree j φ) (x : 𝔓.group) : HasDegree j (x⁻¹ * φ * x) := fun y => by
  have := Ideal.smul_mem_pointwise_smul x⁻¹.val _ _ (h (x.val • y))
  rw [show x⁻¹.val • 𝔓.ideal = 𝔓.ideal from x⁻¹.2] at this
  simpa [smul_sub, mul_smul] using this

def fixedCount (H : Subgroup Gal(Ω/ℚ)) (g : Gal(Ω/ℚ)) : ℕ := Nat.card {x : Gal(Ω/ℚ) ⧸ H // g • x = x}

namespace PrimeAbove

variable (𝔓)

theorem mem_group_iff {g : Gal(Ω/ℚ)} : g ∈ 𝔓.group ↔ ∀ x : 𝓞 Ω, g⁻¹ • x ∈ 𝔓.ideal ↔ x ∈ 𝔓.ideal := by
  simp only [group, MulAction.mem_stabilizer_iff, Ideal.ext_iff, Ideal.mem_pointwise_smul_iff_inv_smul_mem]

theorem mem_group {g : Gal(Ω/ℚ)} (h : IsFrobeniusPow 𝔓.ideal p j g) : g ∈ 𝔓.group :=
  𝔓.mem_group_iff.2 fun x => by rw [← h.smul_mem_iff p.2.pos, smul_inv_smul]

def inertia : Subgroup 𝔓.group := (𝔓.ideal.inertia Gal(Ω/ℚ)).subgroupOf 𝔓.group

theorem mem_inertia : φ ∈ 𝔓.inertia ↔ HasDegree 0 φ := isFrobeniusPow_zero.symm

variable [IsGalois ℚ Ω]

theorem isClosed_setOf (A : 𝓞 Ω → 𝓞 Ω → Prop) : IsClosed {g : Gal(Ω/ℚ) | ∀ x, A x (g⁻¹ • x)} := by
  rw [Set.setOf_forall]
  refine isClosed_iInter fun x => ?_
  have : IsLocallyConstant fun g : Gal(Ω/ℚ) => g • x := (IsLocallyConstant.iff_eventually_eq _).2 fun g => by
    filter_upwards [((continuous_const_mul g⁻¹).tendsto' g 1 (inv_mul_cancel g)).eventually
      ((stabilizer_isOpen_of_isIntegral (K := ℚ) (x : Ω)).eventually_mem (Subgroup.one_mem _))] with k (e : _ • _ = _)
    rw [mul_smul, inv_smul_eq_iff] at e
    exact RingOfIntegers.ext e
  exact ⟨this.comp_continuous continuous_inv {y | ¬A x y}⟩

theorem isClosed_degree (j : ℕ) : IsClosed {φ : 𝔓.group | HasDegree j φ} :=
  (isClosed_setOf fun x y => y - x ^ (p : ℕ) ^ j ∈ 𝔓.ideal).preimage continuous_subtype_val

instance : CompactSpace 𝔓.group := isCompact_iff_compactSpace.1 <| IsClosed.isCompact (s := (𝔓.group : Set Gal(Ω/ℚ))) <| by
  convert isClosed_setOf fun x y => y ∈ 𝔓.ideal ↔ x ∈ 𝔓.ideal
  exact Set.ext fun _ => 𝔓.mem_group_iff

instance : CompactSpace 𝔓.inertia := isCompact_iff_compactSpace.1 <| IsClosed.isCompact (s := (𝔓.inertia : Set 𝔓.group)) <| by
  convert 𝔓.isClosed_degree 0
  exact Set.ext fun _ => 𝔓.mem_inertia

instance (priority := high) : MeasurableSpace 𝔓.group := borel _

instance : BorelSpace 𝔓.group := ⟨rfl⟩

theorem exists_degree (j : ℕ) : ∃ φ : 𝔓.group, HasDegree j φ := by
  obtain ⟨g, h⟩ := Primes.exists_inv_smul_sub_pow_mem p.2 𝔓.ideal 𝔓.mem
  have : IsFrobeniusPow 𝔓.ideal p 1 g := by simpa [IsFrobeniusPow] using h
  exact ⟨_, one_mul j ▸ HasDegree.pow (φ := ⟨g, 𝔓.mem_group this⟩) this j⟩

def measure (j : ℕ) : Measure 𝔓.group := (Measure.haarMeasure ⊤).map fun ι : 𝔓.inertia => (𝔓.exists_degree j).choose * ι

omit [IsGalois ℚ Ω] in
theorem continuous_coset (φ : 𝔓.group) : Continuous fun ι : 𝔓.inertia => φ * ι := by fun_prop

variable {𝔓} in
theorem measure_eq (h : HasDegree j φ) : 𝔓.measure j = (Measure.haarMeasure ⊤).map fun ι : 𝔓.inertia => φ * ι := by
  let κ : 𝔓.inertia := ⟨_, 𝔓.mem_inertia.2 (h.inv_mul (j := 0) (𝔓.exists_degree j).choose_spec)⟩
  rw [← map_mul_left_eq_self (Measure.haarMeasure ⊤) κ, Measure.map_map (𝔓.continuous_coset φ).measurable (measurable_const_mul κ)]
  simp [measure, κ, Function.comp_def, mul_assoc]

instance (j : ℕ) : IsProbabilityMeasure (𝔓.measure j) :=
  ⟨(Measure.map_apply (𝔓.continuous_coset _).measurable .univ).trans Measure.haarMeasure_self⟩

theorem ae_degree (j : ℕ) : ∀ᵐ φ ∂𝔓.measure j, HasDegree j φ :=
  (ae_map_iff (𝔓.continuous_coset _).aemeasurable (𝔓.isClosed_degree j).measurableSet).2 <|
    .of_forall fun ι => (𝔓.exists_degree j).choose_spec.mul (𝔓.mem_inertia.1 ι.2)

variable {𝔓}

theorem measure_ne_zero (h : HasDegree j φ) {U : Set 𝔓.group} (hU : IsOpen U) (m : φ ∈ U) : 𝔓.measure j U ≠ 0 := by
  rw [measure_eq h, Measure.map_apply (𝔓.continuous_coset φ).measurable hU.measurableSet]
  exact (hU.preimage (𝔓.continuous_coset φ)).measure_ne_zero _ ⟨1, by simpa⟩

theorem measurePreserving (h : HasDegree i φ) (j : ℕ) : MeasurePreserving (φ * ·) (𝔓.measure j) (𝔓.measure (i + j)) := by
  obtain ⟨ψ, k⟩ := 𝔓.exists_degree j
  refine ⟨measurable_const_mul φ, ?_⟩
  rw [measure_eq k, measure_eq (h.mul k), Measure.map_map (measurable_const_mul φ) (𝔓.continuous_coset ψ).measurable]
  simp [Function.comp_def, mul_assoc]

variable {E : Type*} [NormedAddCommGroup E] {f g : 𝔓.group → E}

theorem integrable (h : Continuous f) : Integrable f (𝔓.measure j) := h.integrable_of_hasCompactSupport (.of_compactSpace _)

variable [NormedSpace ℝ E]

theorem integral_mul_left (h : HasDegree i φ) (j : ℕ) (f : 𝔓.group → E) :
    ∫ ψ, f (φ * ψ) ∂𝔓.measure j = ∫ ψ, f ψ ∂𝔓.measure (i + j) :=
  (measurePreserving h j).integral_comp (MeasurableEquiv.mulLeft φ).measurableEmbedding f

theorem integral_congr (h : ∀ φ, HasDegree j φ → f φ = g φ) : ∫ φ, f φ ∂𝔓.measure j = ∫ φ, g φ ∂𝔓.measure j :=
  integral_congr_ae ((𝔓.ae_degree j).mono h)

end PrimeAbove

end FontaineMazurTheory.Local.Parameters
