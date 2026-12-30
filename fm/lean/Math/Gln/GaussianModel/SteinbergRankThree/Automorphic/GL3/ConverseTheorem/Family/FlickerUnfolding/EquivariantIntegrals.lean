import Mathlib

noncomputable section
namespace AutomorphicGLn.Family.FlickerUnfolding
open MeasureTheory Set
open scoped ENNReal NNReal

section
variable {Γ Y : Type*} [Group Γ] [Countable Γ] [MulAction Γ Y] [MeasurableSpace Y] {μ : Measure Y}

theorem lintegral_weight (hμ : ∀ γ : Γ, MeasurePreserving (γ • ·) μ μ) {β β' f : Y → ℝ≥0∞} (m : Measurable β)
    (m' : Measurable β') (mf : Measurable f) (h : ∀ y, ∑' γ : Γ, β (γ • y) = 1) (h' : ∀ y, ∑' γ : Γ, β' (γ • y) = 1)
    (hf : ∀ (γ : Γ) y, f (γ • y) = f y) : ∫⁻ y, β y * f y ∂μ = ∫⁻ y, β' y * f y ∂μ := by
  have key {β β' : Y → ℝ≥0∞} (m : Measurable β) (m' : Measurable β') (h' : ∀ y, ∑' γ : Γ, β' (γ • y) = 1) :
      ∫⁻ y, β y * f y ∂μ = ∑' γ : Γ, ∫⁻ y, β' (γ • y) * (β y * f y) ∂μ := by
    rw [← lintegral_tsum fun γ => by have := (hμ γ).measurable; fun_prop]
    simp [ENNReal.tsum_mul_right, h']
  rw [key m m' h', key m' m h, ← (Equiv.inv Γ).tsum_eq]
  refine tsum_congr fun γ => ?_
  rw [← (hμ γ).lintegral_comp (by have := (hμ (Equiv.inv Γ γ)).measurable; fun_prop)]
  simp [hf, mul_left_comm]

end

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} {Γ H : Subgroup G} {β : G → ℝ≥0∞}

structure IsWeight (Γ : Subgroup G) (β : G → ℝ≥0∞) : Prop where
  measurable : Measurable β
  sum (g) : ∑' γ : Γ, β (γ * g) = 1

section
variable [Countable Γ] {X : Type*} [Countable X] [MulAction Γ X] {b : X → G → ℝ≥0∞}

omit [Countable X] in
theorem tsum_lintegral_weight (hμ : ∀ γ ∈ Γ, μ.map (γ * ·) = μ) (hβ : IsWeight Γ β) (mb : ∀ x, Measurable (b x))
    (hb : ∀ x g, ∑' γ : Γ, b (γ • x) (γ * g) = 1) {f : X → G → ℝ≥0∞} (mf : ∀ x, Measurable (f x))
    (hf : ∀ (γ : Γ) x g, f (γ • x) (γ * g) = f x g) :
    ∑' x, ∫⁻ g, f x g ∂μ.withDensity β = ∑' x, ∫⁻ g, f x g ∂μ.withDensity (b x) := by
  have key {b b' : X → G → ℝ≥0∞} (m : ∀ x, Measurable (b x)) (m' : ∀ x, Measurable (b' x))
      (h' : ∀ x g, ∑' γ : Γ, b' (γ • x) (γ * g) = 1) : ∑' x, ∫⁻ g, f x g ∂μ.withDensity (b x) =
      ∑' (γ : Γ) (x), ∫⁻ g, b' (γ • x) (γ * g) * (b x g * f x g) ∂μ := by
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun x => ?_
    rw [← lintegral_tsum fun γ => by fun_prop, lintegral_withDensity_eq_lintegral_mul _ (m x) (mf x)]
    simp [ENNReal.tsum_mul_right, h']
  have mβ := hβ.measurable
  rw [key (b := fun _ => β) (fun _ => mβ) mb hb, key (b' := fun _ => β) mb (fun _ => mβ) fun _ => hβ.sum,
    ← (Equiv.inv Γ).tsum_eq]
  refine tsum_congr fun γ => ?_
  rw [← (MulAction.toPerm γ : X ≃ X).tsum_eq]
  refine tsum_congr fun x => ?_
  rw [← MeasurePreserving.lintegral_comp ⟨by fun_prop, hμ γ γ.2⟩ (by fun_prop)]
  simp [hf, mul_left_comm]

theorem integral_tsum_weight (hμ : ∀ γ ∈ Γ, μ.map (γ * ·) = μ) (hβ : IsWeight Γ β) (mb : ∀ x, Measurable (b x))
    (hb : ∀ x g, ∑' γ : Γ, b (γ • x) (γ * g) = 1) {f : X → G → ℂ} (mf : ∀ x, Measurable (f x))
    (hf : ∀ (γ : Γ) x g, f (γ • x) (γ * g) = f x g) (fin : ∑' x, ∫⁻ g, ‖f x g‖ₑ ∂μ.withDensity β ≠ ∞) :
    ∫ g, ∑' x, f x g ∂μ.withDensity β = ∑' x, ∫ g, f x g ∂μ.withDensity (b x) := by
  have e : (Measure.sum fun x => (μ.withDensity β).map (f x)) = Measure.sum fun x => (μ.withDensity (b x)).map (f x) := by
    refine Measure.ext_of_lintegral _ fun φ hφ => ?_
    simp only [lintegral_sum_measure, lintegral_map hφ (mf _)]
    exact tsum_lintegral_weight hμ hβ mb hb (fun x => hφ.comp (mf x)) (by simp [hf])
  have i : Integrable (fun z : ℂ => z) (Measure.sum fun x => (μ.withDensity β).map (f x)) := ⟨by fun_prop, by
    simpa only [HasFiniteIntegral, lintegral_sum_measure, lintegral_map measurable_enorm (mf _)] using fin.lt_top⟩
  have m (x) (ν : Measure G) : ∫ g, f x g ∂ν = ∫ z, z ∂ν.map (f x) :=
    (integral_map (mf x).aemeasurable aestronglyMeasurable_id).symm
  rw [integral_tsum (fun x => (mf x).aestronglyMeasurable) fin]
  simp only [m]
  rw [← integral_sum_measure i, ← integral_sum_measure (e ▸ i), e]

end

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]

theorem exists_bruhat (hH : IsClosed (H : Set G)) (η : Measure H) [η.IsHaarMeasure] [SFinite η] :
    ∃ α : G → ℝ≥0∞, Measurable α ∧ ∀ g, ∫⁻ h, α (h.1⁻¹ * g) ∂η = 1 := by
  let A (α : G → ℝ≥0∞) (g : G) := ∫⁻ h, α (h.1⁻¹ * g) ∂η
  have mA {α} (m : Measurable α) : Measurable (A α) :=
    Measurable.lintegral_prod_right (f := fun g (h : H) => α (h.1⁻¹ * g)) (by fun_prop)
  have inv (α) (h : H) (g) : A α (h.1⁻¹ * g) = A α g := by
    simp only [A]
    rw [← lintegral_mul_left_eq_self (fun h : H => α (h.1⁻¹ * g)) h]
    simp [mul_assoc]
  have div {α} (m : Measurable α) (g) : A (fun g => α g / A α g) g = A α g / A α g := by
    change ∫⁻ h, α (h.1⁻¹ * g) / A α (h.1⁻¹ * g) ∂η = _
    simp only [inv, div_eq_mul_inv]
    exact lintegral_mul_const _ (by fun_prop)
  let K := CompactExhaustion.choice G
  let a (j : ℕ) : G → ℝ≥0∞ := (K j).indicator 1
  have ma (j) : Measurable (a j) := measurable_one.indicator (K.isCompact j).measurableSet
  have Aa (j g) : A (a j) g = η ((fun h : H => h.1⁻¹ * g) ⁻¹' K j) :=
    lintegral_indicator_one ((K.isCompact j).measurableSet.preimage (f := fun h : H => h.1⁻¹ * g) (by fun_prop))
  have fin (j g) : A (a j) g ≠ ∞ := Aa j g ▸ IsCompact.measure_ne_top
    ((((Homeomorph.inv G).trans (Homeomorph.mulRight g)).isClosedEmbedding.comp
      hH.isClosedEmbedding_subtypeVal).isCompact_preimage (K.isCompact j))
  have mAa (j) := mA (ma j)
  let α (g : G) := ∑' j : ℕ, 2⁻¹ ^ j * (a j g / A (a j) g)
  have mα : Measurable α := Measurable.tsum fun j => by fun_prop
  have Aα (g) : A α g = ∑' j : ℕ, 2⁻¹ ^ j * (A (a j) g / A (a j) g) := by
    refine (lintegral_tsum fun j => by fun_prop).trans (tsum_congr fun j => ?_)
    rw [lintegral_const_mul _ (by fun_prop), ← div (ma j)]
  refine ⟨fun g => α g / A α g, mα.div (mA mα), fun g => (div mα g).trans (ENNReal.div_self ?_ ?_)⟩
  · obtain ⟨j, hj⟩ := K.exists_mem_nhds g
    have : A (a j) g ≠ 0 := Aa j g ▸ (η.measure_pos_of_mem_nhds (x := 1)
      (ContinuousAt.preimage_mem_nhds (by fun_prop) (by simpa using hj))).ne'
    rw [Aα, Ne, ENNReal.tsum_eq_zero]
    exact fun h => by simpa [ENNReal.div_self this (fin j g)] using h j
  · rw [Aα]
    exact ne_top_of_le_ne_top (b := ∑' j : ℕ, 2⁻¹ ^ j) (by simp)
      (ENNReal.tsum_le_tsum fun j => mul_le_of_le_one_right' ENNReal.div_self_le_one)

theorem integral_eq_zero_of_equivariant [SFinite μ] [Countable Γ] (hH : IsClosed (H : Set G)) (le : Γ ≤ H)
    (hμ : ∀ h ∈ H, μ.map (h * ·) = μ) (hβ : IsWeight Γ β) {Φ : G → ℂ} (mΦ : Measurable Φ)
    (inv : ∀ γ ∈ Γ, ∀ g, Φ (γ * g) = Φ g) {t : G} (ht : t ∈ H) {c : ℂ} (norm : ‖c‖ = 1) (ne : c ≠ 1)
    (eq : ∀ h ∈ H, ∀ g, Φ (h * (t * g)) = c * Φ (h * g)) : ∫ g, Φ g ∂μ.withDensity β = 0 := by
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology _
  let η : Measure H := .haar
  obtain ⟨α, mα, hα⟩ := exists_bruhat hH η
  have mβ := hβ.measurable
  have stage {Ψ : G → ℝ≥0∞} (m : Measurable Ψ) : ∫⁻ g, Ψ g ∂μ = ∫⁻ g, α g * ∫⁻ h, Ψ (h.1 * g) ∂η ∂μ := calc
    _ = ∫⁻ g, ∫⁻ h, α (h.1⁻¹ * g) * Ψ g ∂η ∂μ :=
      lintegral_congr fun g => by rw [lintegral_mul_const _ (by fun_prop), hα, one_mul]
    _ = ∫⁻ h, ∫⁻ g, α (h.1⁻¹ * g) * Ψ g ∂μ ∂η := lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))
    _ = ∫⁻ h, ∫⁻ g, α g * Ψ (h.1 * g) ∂μ ∂η := lintegral_congr fun h => by
      rw [← MeasurePreserving.lintegral_comp ⟨by fun_prop, hμ h h.2⟩ (by fun_prop)]; simp
    _ = ∫⁻ g, ∫⁻ h, α g * Ψ (h.1 * g) ∂η ∂μ := lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))
    _ = _ := lintegral_congr fun g => lintegral_const_mul _ (by fun_prop)
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ≥0, η.map (· * ⟨t, ht⟩) = Δ • η := ⟨_, Measure.isMulLeftInvariant_eq_smul _ _⟩
  have law : (μ.withDensity β).map (c * Φ ·) = Δ • (μ.withDensity β).map Φ := by
    refine Measure.ext_of_lintegral _ fun f mf => ?_
    rw [lintegral_smul_measure, lintegral_map mf mΦ, lintegral_map mf (by fun_prop),
      lintegral_withDensity_eq_lintegral_mul _ mβ (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ mβ (by fun_prop),
      stage (by fun_prop), stage (Ψ := β * _) (by fun_prop), ENNReal.smul_def, smul_eq_mul,
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_congr fun g => ?_
    rw [mul_left_comm]
    congr 1
    let _ : MulAction Γ H := .compHom H (Subgroup.inclusion le)
    have smul (γ : Γ) (h : H) : (γ • h).1 = γ * h := rfl
    have := lintegral_weight (Γ := Γ) (μ := η) (fun γ => measurePreserving_mul_left η (Subgroup.inclusion le γ))
      (β := fun h => β (h * g)) (β' := fun h => β (h * (t⁻¹ * g))) (f := fun h => f (Φ (h * g))) (by fun_prop) (by fun_prop)
      (by fun_prop) (by simp [smul, mul_assoc, hβ.sum]) (by simp [smul, mul_assoc, hβ.sum])
      (fun γ h => by rw [smul, mul_assoc, inv γ γ.2])
    simp only [Pi.mul_apply]
    rw [this, ← smul_eq_mul, ← ENNReal.smul_def, ← lintegral_smul_measure, ← hΔ, lintegral_map (by fun_prop) (by fun_prop)]
    exact lintegral_congr fun h => by simp [mul_assoc, eq h h.2]
  have := congrArg (fun ν : Measure ℂ => ∫ z, z ∂ν) law
  simp only [integral_smul_nnreal_measure] at this
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    NNReal.smul_def, Complex.real_smul] at this
  by_contra h
  obtain rfl := mul_right_cancel₀ h this
  exact ne (by simpa using norm)

end AutomorphicGLn.Family.FlickerUnfolding
