import Mathlib

noncomputable section
namespace QuaternionForms.Ram
open MeasureTheory Set Filter Topology Function
open scoped ENNReal

variable {D D' : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [MeasurableSpace D] [BorelSpace D]

open Classical in
def prob (J : Subgroup D) : Measure D :=
  if h : IsCompact (J : Set D) then
    haveI : CompactSpace J := isCompact_iff_compactSpace.1 h
    haveI : BorelSpace J := Subtype.borelSpace _
    (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts J)).map Subtype.val
  else .dirac 1

def spread (L : ℝ → Subgroup D) (S : Set ℝ) : Measure D := (volume.restrict S).bind fun r => prob (L r)

structure Descends {D : Type} [Group D] [TopologicalSpace D] (L : ℝ → Subgroup D) : Prop where
  compact (s) : IsCompact (L s : Set D)
  anti : Antitone L
  left {s σ} : (∀ r < s, σ ∈ L r) → σ ∈ L s

variable {J K : Subgroup D} {σ : D}

instance : IsProbabilityMeasure (prob J) := by
  unfold prob; split_ifs with h
  · have : CompactSpace J := isCompact_iff_compactSpace.1 h
    have : BorelSpace J := Subtype.borelSpace _
    exact ⟨by rw [Measure.map_apply measurable_subtype_coe .univ]; exact Measure.haarMeasure_self (K₀ := ⊤)⟩
  · infer_instance

theorem map_mul_left_prob (h : IsCompact (J : Set D)) (m : σ ∈ J) : (prob J).map (σ * ·) = prob J := by
  have : CompactSpace J := isCompact_iff_compactSpace.1 h
  have : BorelSpace J := Subtype.borelSpace _
  rw [prob, dite_eq_left h]
  conv_rhs => rw [← map_mul_left_eq_self (Measure.haarMeasure _) (⟨σ, m⟩ : J)]
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]; rfl

variable [T2Space D]

theorem ae_prob (h : IsCompact (J : Set D)) : ∀ᵐ σ ∂prob J, σ ∈ J := by
  rw [prob, dite_eq_left h]
  exact (ae_map_iff (by fun_prop) h.measurableSet).2 (ae_of_all _ Subtype.prop)

theorem restrict_prob_self (h : IsCompact (J : Set D)) {S : Set D} (s : ↑J ⊆ S) : (prob J).restrict S = prob J :=
  Measure.restrict_eq_self_of_ae_mem ((ae_prob h).mono fun _ m => s m)

theorem prob_of_subset (h : IsCompact (J : Set D)) {S : Set D} (s : ↑J ⊆ S) : prob J S = 1 := by
  rw [← Measure.restrict_apply_univ, restrict_prob_self h s, measure_univ]

variable {E : Type*} [NormedAddCommGroup E] {f : D → E}

theorem integrable_prob (h : IsCompact (J : Set D)) (c : Continuous f) : Integrable f (prob J) := by
  rw [← restrict_prob_self h subset_rfl]; exact c.continuousOn.integrableOn_compact h

variable [SecondCountableTopology D]

omit [T2Space D] in
theorem eq_of_invariant {μ ν : Measure D} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (a : ∀ᵐ σ ∂ν, μ.map (σ * ·) = μ)
    (b : ∀ᵐ τ ∂μ, ν.map (· * τ) = ν) : μ = ν := by
  refine Measure.ext_of_lintegral _ fun f m => ?_
  calc _ = ∫⁻ σ, ∫⁻ τ, f (σ * τ) ∂μ ∂ν := by
        rw [lintegral_congr_ae (μ := ν) (g := fun _ => ∫⁻ τ, f τ ∂μ) (a.mono fun σ e => by beta_reduce; rw [← lintegral_map m (by fun_prop), e])]; simp
    _ = ∫⁻ τ, ∫⁻ σ, f (σ * τ) ∂ν ∂μ := lintegral_lintegral_swap (m.comp measurable_mul).aemeasurable
    _ = _ := by
        rw [lintegral_congr_ae (μ := μ) (g := fun _ => ∫⁻ τ, f τ ∂ν) (b.mono fun σ e => by beta_reduce; rw [← lintegral_map m (by fun_prop), e])]; simp

theorem eq_map_inv_prob (h : IsCompact (J : Set D)) {μ : Measure D} [IsProbabilityMeasure μ] (a : ∀ᵐ σ ∂μ, σ ∈ J)
    (l : ∀ σ ∈ J, μ.map (σ * ·) = μ) : μ = (prob J).map (·⁻¹) := by
  refine eq_of_invariant (((ae_map_iff (p := (· ∈ J)) (by fun_prop) h.measurableSet).2 ((ae_prob h).mono fun _ => inv_mem)).mono l)
    (a.mono fun τ m => ?_)
  conv_rhs => rw [← map_mul_left_prob h (inv_mem m)]
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  simp [comp_def]

theorem map_inv_prob (h : IsCompact (J : Set D)) : (prob J).map (·⁻¹) = prob J :=
  (eq_map_inv_prob h (ae_prob h) fun _ => map_mul_left_prob h).symm

theorem eq_prob (h : IsCompact (J : Set D)) {μ : Measure D} [IsProbabilityMeasure μ] (a : ∀ᵐ σ ∂μ, σ ∈ J)
    (l : ∀ σ ∈ J, μ.map (σ * ·) = μ) : μ = prob J := (eq_map_inv_prob h a l).trans (map_inv_prob h)

theorem map_mul_right_prob (h : IsCompact (J : Set D)) (m : σ ∈ J) : (prob J).map (· * σ) = prob J := by
  conv_lhs => rw [← map_inv_prob h]
  conv_rhs => rw [← map_inv_prob h, ← map_mul_left_prob h (inv_mem m)]
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  simp [comp_def]

@[simp] theorem prob_bot : prob (⊥ : Subgroup D) = .dirac 1 := (eq_prob (by simp) (by simp) (by simp)).symm

theorem map_prob [Group D'] [TopologicalSpace D'] [IsTopologicalGroup D'] [MeasurableSpace D'] [BorelSpace D'] [T2Space D']
    [SecondCountableTopology D'] (h : IsCompact (J : Set D)) (p : D →* D') (c : Continuous p) : (prob J).map p = prob (J.map p) := by
  have k : IsCompact (J.map p : Set D') := h.image c
  refine eq_prob k ((ae_map_iff (by fun_prop) k.measurableSet).2 ((ae_prob h).mono fun σ m => ⟨σ, m, rfl⟩)) ?_
  rintro _ ⟨σ, m, rfl⟩
  conv_rhs => rw [← map_mul_left_prob h m]
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  simp [comp_def]

omit [SecondCountableTopology D] in
theorem prob_subgroup (h : IsCompact (J : Set D)) (k : IsClosed (K : Set D)) (n : K.relIndex J ≠ 0) : prob J K = (K.relIndex J : ℝ≥0∞)⁻¹ := by
  have : CompactSpace J := isCompact_iff_compactSpace.1 h
  have : BorelSpace J := Subtype.borelSpace _
  have : (K.subgroupOf J).FiniteIndex := ⟨n⟩
  rw [prob, dite_eq_left h, Measure.map_apply measurable_subtype_coe k.measurableSet]
  refine ENNReal.eq_inv_of_mul_eq_one_left ?_
  rw [mul_comm]
  exact ((K.subgroupOf J).index_mul_measure (k.measurableSet.preimage measurable_subtype_coe) _).trans (Measure.haarMeasure_self (K₀ := ⊤))

theorem restrict_prob (h : IsCompact (J : Set D)) (k : IsClosed (K : Set D)) (n : K.relIndex J ≠ 0) :
    (K.relIndex J : ℝ≥0∞) • (prob J).restrict K = prob (K ⊓ J) := by
  have : IsProbabilityMeasure ((K.relIndex J : ℝ≥0∞) • (prob J).restrict K) :=
    ⟨by simpa [prob_subgroup h k n] using ENNReal.mul_inv_cancel (by simpa using n) (by simp)⟩
  refine eq_prob (h.inter_left k) (Measure.ae_smul_measure ((ae_restrict_mem k.measurableSet).and (ae_restrict_of_ae (ae_prob h))) _) fun σ m => ?_
  conv_rhs => rw [← map_mul_left_prob h m.2, Measure.restrict_map (by fun_prop) k.measurableSet]
  rw [Measure.map_smul _ (by fun_prop)]; congr 3
  ext τ; exact (K.mul_mem_cancel_left m.1).symm

omit [SecondCountableTopology D] in
open Classical in
theorem prob_singleton (h : (J : Set D).Finite) (σ : D) : prob J {σ} = if σ ∈ J then (Nat.card J : ℝ≥0∞)⁻¹ else 0 := by
  have : Finite J := h
  split_ifs with m
  · rw [← map_mul_left_prob h.isCompact m, Measure.map_apply (by fun_prop) (by simp)]
    simpa using prob_subgroup (K := ⊥) h.isCompact (by simp) (by simpa using Nat.card_pos.ne')
  · exact measure_mono_null (by simpa) (ae_iff.1 (ae_prob h.isCompact))

variable [NormedSpace ℝ E]

omit [T2Space D] [SecondCountableTopology D] in
theorem integral_prob_mul_left (h : IsCompact (J : Set D)) (m : σ ∈ J) (f : D → E) : ∫ τ, f (σ * τ) ∂prob J = ∫ τ, f τ ∂prob J := by
  rw [← (measurableEmbedding_mulLeft σ).integral_map, map_mul_left_prob h m]

theorem integral_prob_mul_right (h : IsCompact (J : Set D)) (m : σ ∈ J) (f : D → E) : ∫ τ, f (τ * σ) ∂prob J = ∫ τ, f τ ∂prob J := by
  rw [← (measurableEmbedding_mulRight σ).integral_map, map_mul_right_prob h m]

theorem integral_integral_prob [CompleteSpace E] (h : IsCompact (J : Set D)) (k : IsCompact (K : Set D)) (l : K ≤ J) (c : Continuous f) :
    ∫ σ, ∫ τ, f (σ * τ) ∂prob K ∂prob J = ∫ σ, f σ ∂prob J := by
  rw [integral_integral_swap, integral_congr_ae ((ae_prob k).mono fun τ m => integral_prob_mul_right h (l m) f)]
  · simp
  rw [← restrict_prob_self h subset_rfl, ← restrict_prob_self k subset_rfl, Measure.prod_restrict]
  exact (c.comp continuous_mul).continuousOn.integrableOn_compact (h.prod k)

namespace Descends
variable {L : ℝ → Subgroup D} (h : Descends L)
include h

omit [IsTopologicalGroup D] [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D] in
theorem eventually_subset {s} {U : Set D} (o : IsOpen U) (u : ↑(L s) ⊆ U) : ∀ᶠ r in 𝓝 s, ↑(L r) ⊆ U := by
  have : Nonempty (Iio s) := nonempty_Iio_subtype
  obtain ⟨r, e⟩ := exists_subset_nhds_of_isCompact (V := fun r : Iio s => (L r : Set D))
    (directed_of_isDirected_le fun _ _ l => h.anti l) (fun _ => h.compact _) (U := U)
    (o.mem_nhdsSet.2 fun σ m => u (h.left fun r l => mem_iInter.1 m ⟨r, l⟩))
  exact (eventually_gt_nhds r.2).mono fun _ l => Subset.trans (h.anti l.le) e

omit [IsTopologicalGroup D] [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D] in
protected theorem map [Group D'] [TopologicalSpace D'] [T1Space D'] (p : D →* D') (c : Continuous p) : Descends fun s => (L s).map p where
  compact s := (h.compact s).image c
  anti _ _ l := Subgroup.map_mono (h.anti l)
  left {s σ} m := by
    by_contra n
    obtain ⟨r, l, e⟩ := (h.eventually_subset (s := s) (isOpen_compl_singleton.preimage c) fun τ m e => n ⟨τ, m, e⟩).exists_lt
    obtain ⟨τ, m, k⟩ := m r l
    exact e m k

variable [LocallyCompactSpace D]

theorem tendsto [CompleteSpace E] (c : Continuous f) (s : ℝ) : Tendsto (fun r => ∫ σ, f σ ∂prob (L r)) (𝓝[≤] s) (𝓝 (∫ σ, f σ ∂prob (L s))) := by
  have k : Continuous fun σ => ∫ τ, f (σ * τ) ∂prob (L s) := by
    rw [← restrict_prob_self (h.compact s) subset_rfl]
    exact continuous_parametric_integral_of_continuous (f := fun σ τ => f (σ * τ)) (c.comp continuous_mul) (h.compact s)
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h.eventually_subset (s := s)
    ((Metric.isOpen_ball (x := ∫ σ, f σ ∂prob (L s)) (ε := ε)).preimage k) fun σ m => by simpa [integral_prob_mul_left (h.compact s) m])] with r l e
  rw [← integral_integral_prob (h.compact r) (h.compact s) (h.anti l) c]
  exact (convex_closedBall _ _).integral_mem Metric.isClosed_closedBall ((ae_prob (h.compact r)).mono fun σ m => Metric.ball_subset_closedBall (e m))
    (integrable_prob (h.compact r) k)

theorem measurable_integral {f : D → ℝ} (c : Continuous f) : Measurable fun r => ∫ σ, f σ ∂prob (L r) := by
  refine measurable_of_isOpen fun U o => ?_
  rw [← neg_neg (_ ⁻¹' U)]
  refine (MeasurableSet.of_mem_nhdsGT fun s m => ?_).neg
  exact (((h.tendsto c (-s)).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)).comp tendsto_neg_nhdsGT) (o.mem_nhds m)

protected theorem measurable : Measurable fun r => prob (L r) := by
  refine .measure_of_isPiSystem_of_isProbabilityMeasure (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
    fun C (k : IsClosed C) => ?_
  refine ENNReal.measurable_of_tendsto (fun n => ?_) (tendsto_pi_nhds.2 fun r => HasOuterApproxClosed.tendsto_lintegral_apprSeq k (prob (L r)))
  have c : Continuous fun σ => (k.apprSeq n σ : ℝ) := by fun_prop
  simp_rw [lintegral_coe_eq_integral _ (integrable_prob (h.compact _) c)]
  exact (h.measurable_integral c).ennreal_ofReal

theorem lintegral_spread {f : D → ℝ≥0∞} (m : Measurable f) (S : Set ℝ) : ∫⁻ σ, f σ ∂spread L S = ∫⁻ r in S, ∫⁻ σ, f σ ∂prob (L r) :=
  Measure.lintegral_bind h.measurable.aemeasurable m.aemeasurable

theorem spread_apply {A : Set D} (m : MeasurableSet A) (S : Set ℝ) : spread L S A = ∫⁻ r in S, prob (L r) A :=
  Measure.bind_apply m h.measurable.aemeasurable

theorem spread_univ (S : Set ℝ) : spread L S univ = volume S := by simp [h.spread_apply]

theorem spread_union {S T : Set ℝ} (d : Disjoint S T) (m : MeasurableSet T) : spread L (S ∪ T) = spread L S + spread L T := by
  ext A a; simp [h.spread_apply a, lintegral_union m d]

theorem spread_const {S : Set ℝ} (m : MeasurableSet S) (e : ∀ r ∈ S, L r = J) : spread L S = volume S • prob J := by
  ext A a
  rw [h.spread_apply a, setLIntegral_congr_fun m (g := fun _ => prob J A) fun r k => by simp [e r k]]
  simp [mul_comm]

theorem intervalIntegrable {f : D → ℝ} (c : Continuous f) (a b : ℝ) : IntervalIntegrable (fun r => ∫ σ, f σ ∂prob (L r)) volume a b := by
  obtain ⟨C, e⟩ := (h.compact (min a b)).exists_bound_of_continuousOn c.continuousOn
  refine (intervalIntegrable_const (c := C)).mono_fun' (h.measurable_integral c).aestronglyMeasurable ((ae_restrict_mem measurableSet_uIoc).mono fun r m => ?_)
  simpa using norm_integral_le_of_norm_le_const ((ae_prob (h.compact r)).mono fun σ k => e σ (h.anti m.1.le k))

theorem integral_spread {f : D → ℝ} {S : Set ℝ} (i : Integrable f (spread L S)) : ∫ σ, f σ ∂spread L S = ∫ r in S, ∫ σ, f σ ∂prob (L r) := by
  let κ : ProbabilityTheory.Kernel ℝ D := ⟨_, h.measurable⟩
  exact ProbabilityTheory.Kernel.integral_comp (η := κ) (κ := .const Unit (volume.restrict S)) (a := ()) i

end Descends
end QuaternionForms.Ram
