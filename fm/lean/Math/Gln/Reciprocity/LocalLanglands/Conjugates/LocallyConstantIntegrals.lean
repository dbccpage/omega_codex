import Gln.Reciprocity.LocalLanglands.Conjugates.Propositions

set_option autoImplicit false

open MeasureTheory Set Topology

namespace LocalLanglandsTheory.ConjugatesUnderAutComplex

theorem finite_image {X Y : Type} [TopologicalSpace X] {f : X → Y} (h : ∀ y, IsOpen (f ⁻¹' {y})) {C : Set X} (hC : IsCompact C) : (f '' C).Finite := by
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover _ h fun x _ => mem_iUnion.2 ⟨f x, rfl⟩
  refine t.finite_toSet.subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, e⟩ := mem_iUnion₂.1 (ht hx)
  rwa [show f x = y from e]

theorem integral_of_rat {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (h : ∀ C, IsCompact C → IsOpen C → ∃ q : ℚ, μ.real C = q) (γ : ℂ ≃+* ℂ) (f : X → ℂ) (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    ∫ g, γ (f g) ∂μ = γ (∫ g, f g ∂μ) := by
  classical
  let t := (finite_image (fun y => hf {y}) hc.isCompact).toFinset.erase 0
  have hK : ∀ a ∈ t, IsCompact (f ⁻¹' {a}) := fun a ha => hc.isCompact.of_isClosed_subset (hf.isClosed_fiber a) fun x hx =>
    subset_tsupport f (by rw [Function.mem_support, show f x = a from hx]; exact Finset.ne_of_mem_erase ha)
  have key (φ : ℂ → ℂ) (h0 : φ 0 = 0) : ∫ g, φ (f g) ∂μ = ∑ a ∈ t, (μ.real (f ⁻¹' {a}) : ℂ) * φ a := by
    have e (g) : φ (f g) = ∑ a ∈ t, (f ⁻¹' {a}).indicator (fun _ => φ a) g := by
      simp only [indicator, mem_preimage, mem_singleton_iff, Finset.sum_ite_eq]
      split_ifs with hg
      · rfl
      · by_cases h1 : f g = 0
        · rw [h1, h0]
        · exact (hg (Finset.mem_erase.2 ⟨h1, (Finite.mem_toFinset _).2 ⟨g, subset_tsupport f h1, rfl⟩⟩)).elim
    simp only [e]
    rw [integral_finsetSum _ fun a ha => (integrable_indicator_iff (hf {a}).measurableSet).2 (integrableOn_const (hK a ha).measure_lt_top.ne)]
    exact Finset.sum_congr rfl fun a _ => by rw [integral_indicator_const _ (hf {a}).measurableSet, Complex.real_smul]
  rw [key γ (map_zero γ), key (fun a => a) rfl, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨q, hq⟩ := h _ (hK a ha) (hf {a})
  rw [hq, map_mul, Complex.ofReal_ratCast, map_ratCast]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant]

@[to_additive real_eq_nat_mul_add]
theorem real_eq_nat_mul (U : Subgroup G) (hU : IsOpen (U : Set G)) {C : Set G} (hC : IsCompact C) (h : ∀ g ∈ C, ∀ k ∈ U, g * k ∈ C) :
    ∃ n : ℕ, μ.real C = n * μ.real U := by
  have e (q : G ⧸ U) : ∃ g, QuotientGroup.mk ⁻¹' {q} = (g * ·) ⁻¹' (U : Set G) := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨g⁻¹, ext fun x => eq_comm.trans QuotientGroup.eq⟩
  have o (q : G ⧸ U) : IsOpen (QuotientGroup.mk ⁻¹' {q} : Set G) := by
    obtain ⟨g, hg⟩ := e q
    exact hg ▸ hU.preimage (continuous_const.mul continuous_id)
  have hf := finite_image o hC
  have c : C = QuotientGroup.mk ⁻¹' (hf.toFinset : Set (G ⧸ U)) := by
    rw [hf.coe_toFinset]
    refine (subset_preimage_image _ _).antisymm ?_
    rintro x ⟨g, hg, e⟩
    have := h g hg _ (QuotientGroup.eq.1 e)
    rwa [mul_inv_cancel_left] at this
  have m : μ C = hf.toFinset.card • μ U := by
    refine (congrArg μ c).trans ?_
    rw [← sum_measure_preimage_singleton _ fun q _ => (o q).measurableSet, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun q _ => ?_
    obtain ⟨g, hg⟩ := e q
    rw [hg, measure_preimage_mul]
  exact ⟨_, by rw [Measure.real, m, ENNReal.toReal_nsmul, nsmul_eq_mul]; rfl⟩

@[to_additive real_rat_add]
theorem real_rat (K : Subgroup G) (hK : IsCompact (K : Set G)) (hK' : IsOpen (K : Set G)) (h1 : μ K = 1) (C : Set G) (hC : IsCompact C) (hC' : IsOpen C) :
    ∃ q : ℚ, μ.real C = q := by
  let S : Subgroup G :=
    { carrier := {k | ∀ g, g * k ∈ C ↔ g ∈ C}
      one_mem' := fun g => by rw [mul_one]
      mul_mem' := fun ha hb g => by rw [← mul_assoc, hb, ha]
      inv_mem' := fun ha g => by rw [← ha, inv_mul_cancel_right] }
  obtain ⟨V, hV, hCV⟩ := compact_open_separated_mul_right hC hC' subset_rfl
  have hS : IsOpen (S : Set G) := S.isOpen_of_mem_nhds (g := 1) <| Filter.mem_of_superset (Filter.inter_mem hV (inv_mem_nhds_one G hV)) fun k hk g =>
    ⟨fun hg => by
      have := hCV (mul_mem_mul hg (mem_inv.1 hk.2))
      rwa [mul_inv_cancel_right] at this, fun hg => hCV (mul_mem_mul hg hk.1)⟩
  obtain ⟨m, hm⟩ := real_eq_nat_mul μ (K ⊓ S) (hK'.inter hS) hK fun g hg k hk => K.mul_mem hg hk.1
  obtain ⟨n, hn⟩ := real_eq_nat_mul μ (K ⊓ S) (hK'.inter hS) hC fun g hg k hk => (hk.2 g).2 hg
  rw [Measure.real, h1, ENNReal.toReal_one] at hm
  exact ⟨n * (m : ℚ)⁻¹, by rw [hn, eq_inv_of_mul_eq_one_right hm.symm, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_natCast]⟩

theorem integral : St_integral :=
  ⟨fun _ _ _ _ _ _ μ _ K a b c => integral_of_rat μ (real_rat μ K a b c), fun _ _ _ _ _ _ μ _ K a b c => integral_of_rat μ (real_rat_add μ K a b c)⟩

end LocalLanglandsTheory.ConjugatesUnderAutComplex
