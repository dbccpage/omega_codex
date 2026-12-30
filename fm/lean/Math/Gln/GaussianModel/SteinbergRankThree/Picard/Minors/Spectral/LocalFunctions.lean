import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.KernelsCurrents
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.SteinbergFormLemmas

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Vertex Function Filter Topology MeasureTheory Matrix.SpecialLinearGroup
open scoped MatrixGroups Pointwise

variable [Datum] {f f' : G → ℝ} {φ : Γ → ℝ} {C U : Set G} {K : Set SL(3, ℚ_[ℓ])}

namespace Spectral

omit [Datum] in
theorem exists_cosets {ι H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {f : ι → H} (d : DenseRange f) {K : Set H} (k : IsCompact K)
    (L : OpenSubgroup H) : ∃ t : Finset ι, ∀ x ∈ K, ∃ i ∈ t, (f i)⁻¹ * x ∈ L := by
  simpa [Set.subset_def] using k.elim_finite_subcover _ (fun i => L.isOpen.preimage (continuous_const_mul (f i)⁻¹)) fun x _ => by
    simpa using d.exists_mem_open (L.isOpen.preimage (continuous_inv.mul_const x)) ⟨x, by simp⟩

theorem series_eq (f φ g) : series f φ g = ∑ᶠ γ, f ((g 1)⁻¹ * (Γ.toG γ * g 0)) * φ γ := rfl

theorem smul_eq (γ : Γ) (u : Vertex) : γ • u = (Γ.toSL γ).toGL • u := congrArg (· • u) (Units.ext rfl : unitMat γ.1 = (Γ.toSL γ).toGL)

def pointwiseVertexStabilizer (F : Finset Vertex) : OpenSubgroup SL(3, ℚ_[ℓ]) := ⟨⨅ u ∈ F, (MulAction.stabilizer _ u).comap toGL, by
  show IsOpen (SetLike.coe (A := Subgroup _) _)
  simpa [Subgroup.coe_iInf] using! isOpen_biInter_finset (s := F) fun u _ => (isOpen_stabilizer u).preimage continuous_toGL⟩

theorem mem_fixer {F s} : s ∈ pointwiseVertexStabilizer F ↔ ∀ u ∈ F, s.toGL • u = u := by
  simp [← OpenSubgroup.mem_toSubgroup, pointwiseVertexStabilizer, Subgroup.mem_iInf]

theorem isCompact_moves (u w : Vertex) : IsCompact {s : SL(3, ℚ_[ℓ]) | s.toGL • u = w} := by
  obtain e | ⟨r, rfl⟩ := {s : SL(3, ℚ_[ℓ]) | s.toGL • u = w}.eq_empty_or_nonempty
  · exact e ▸ isCompact_empty
  obtain ⟨a, rfl⟩ := exists_smul_origin u
  convert isClosedEmbedding_toGL.isCompact_preimage
    (((Homeomorph.mulRight a).trans (.mulLeft (r.toGL * a)⁻¹)).isCompact_preimage.2 (isCompact_maximalAt (p := ℓ))) using 1
  ext s
  simp [mem_maximalAt_iff_origin, mul_smul, inv_smul_eq_iff, a.det_ne_zero]

theorem exists_card_le (c : IsCompact C) (k : IsCompact K) : ∃ N : ℕ, ∀ g g' : G, {γ | g'⁻¹ * (Γ.toG γ * g) ∈ C ∧ Γ.toSL γ ∈ K}.encard ≤ N := by
  have v := isCompact_moves origin origin
  obtain ⟨B, b, h⟩ := Γ.exists_compact_G (((isOpen_stabilizer origin).preimage continuous_toGL).mem_nhds (by simp))
  have fin := Γ.finite ((b.mul c).mul b.inv) ((v.mul k).mul v.inv)
  refine ⟨fin.toFinset.card, fun g g' => ?_⟩
  obtain ⟨α, p, q⟩ := h g 1
  obtain ⟨β, p', q'⟩ := h g' 1
  refine fin.encard_eq_coe_toFinset_card.le.trans' (Set.encard_le_encard_of_injOn (f := (β * · * α⁻¹)) (fun γ m => ⟨?_, ?_⟩) fun _ _ _ _ => by simp)
  · simpa [mul_assoc] using Set.mul_mem_mul (Set.mul_mem_mul p' m.1) (Set.inv_mem_inv.2 p)
  · simpa using Set.mul_mem_mul (Set.mul_mem_mul q' m.2) (Set.inv_mem_inv.2 q)

theorem exists_abs_le (c : IsCompact C) (k : IsCompact K) : ∃ N : ℕ, ∀ {f φ a b}, support f ⊆ C → support φ ⊆ Γ.toSL ⁻¹' K →
    (∀ u, |f u| ≤ a) → (∀ γ, |φ γ| ≤ b) → ∀ g, |series f φ g| ≤ N * a * b := by
  refine (exists_card_le c k).imp fun N h f φ a b s t p q g => ?_
  obtain ⟨fin, l⟩ := Set.encard_le_coe_iff_finite_ncard_le.1 (h (g 0) (g 1))
  have := (abs_nonneg _).trans (p 1)
  have := (abs_nonneg _).trans (q 1)
  rw [series_eq, finsum_eq_sum_of_support_subset_of_finite _ (fun γ n => by exact ⟨s (left_ne_zero_of_mul n), t (right_ne_zero_of_mul n)⟩) fin]
  grw [Finset.abs_sum_le_sum_abs, Finset.sum_le_card_nsmul _ _ (a * b) fun γ _ => by grw [abs_mul, p, q], ← Set.ncard_eq_toFinset_card _ fin, nsmul_eq_mul, l, mul_assoc]

end Spectral

namespace IsLocal

open Spectral

variable (h : IsLocal φ)
include h

theorem exists_compact : ∃ K, IsCompact K ∧ support φ ⊆ Γ.toSL ⁻¹' K := h.finite.elim fun u k =>
  ⟨_, k.isCompact_biUnion fun w _ => isCompact_moves u w, fun γ m => Set.mem_biUnion ⟨γ, m, rfl⟩ (smul_eq γ u).symm⟩

theorem exists_level : ∃ L : OpenSubgroup SL(3, ℚ_[ℓ]), IsCompact (L : Set SL(3, ℚ_[ℓ])) ∧ ∀ γ δ, Γ.toSL δ ∈ L → φ (γ * δ) = φ γ := h.smooth.elim fun F k =>
  ⟨pointwiseVertexStabilizer (insert origin F), (isCompact_moves origin origin).of_isClosed_subset (OpenSubgroup.isClosed _) fun _ m => mem_fixer.1 m _ (by simp),
    fun γ δ m => k _ _ fun u p => by rw [mul_smul, smul_eq δ, mem_fixer.1 m u (by simp [p])]⟩

theorem bounded : ∃ b, ∀ γ, |φ γ| ≤ b := by
  obtain ⟨K, k, s⟩ := h.exists_compact
  obtain ⟨L, -, e⟩ := h.exists_level
  obtain ⟨t, l⟩ := exists_cosets Γ.denseRange_toSL k L
  refine ⟨∑ γ ∈ t, |φ γ|, fun γ => ?_⟩
  by_cases z : φ γ = 0
  · rw [z, abs_zero]; positivity
  obtain ⟨δ, m, p⟩ := l _ (s z)
  rw [show φ γ = φ δ by simpa using e δ (δ⁻¹ * γ) (by simpa using p)]
  exact Finset.single_le_sum (f := (|φ ·|)) (by simp) m

theorem exists_finset (s : HasCompactSupport f) {S : Set (Fin 2 → G)} (c : IsCompact S) :
    ∃ t : Finset Γ, ∀ g ∈ S, (support fun γ => f ((g 1)⁻¹ * (Γ.toG γ * g 0)) * φ γ) ⊆ t := by
  obtain ⟨K, k, l⟩ := h.exists_compact
  exact ⟨(Γ.finite ((c.prod s).image (f := fun x => x.1 1 * x.2 * (x.1 0)⁻¹) (by fun_prop)) k).toFinset, fun g m γ n =>
    (Set.Finite.mem_toFinset _).2 ⟨⟨(g, _), ⟨m, subset_tsupport f (left_ne_zero_of_mul n)⟩, by simp⟩, l (right_ne_zero_of_mul n)⟩⟩

theorem eventually_eq (s : HasCompactSupport f) (g) : ∃ t : Finset Γ, series f φ =ᶠ[𝓝 g] fun g => ∑ γ ∈ t, f ((g 1)⁻¹ * (Γ.toG γ * g 0)) * φ γ := by
  obtain ⟨S, c, m⟩ := exists_compact_mem_nhds g
  exact (h.exists_finset s c).imp fun t k => eventually_of_mem m fun g m => finsum_eq_sum_of_support_subset _ (k g m)

theorem finite_terms (s : HasCompactSupport f) (g : Fin 2 → G) : (support fun γ => f ((g 1)⁻¹ * (Γ.toG γ * g 0)) * φ γ).Finite :=
  (h.exists_finset s isCompact_singleton).elim fun t k => t.finite_toSet.subset (k g rfl)

theorem continuous_series (c : Continuous f) (s : HasCompactSupport f) : Continuous (series f φ) :=
  continuous_iff_continuousAt.2 fun g => (h.eventually_eq s g).elim fun _ e => .congr (Continuous.continuousAt (by fun_prop)) e.symm

theorem series_sub (s : HasCompactSupport f) (s' : HasCompactSupport f') (a : ℝ) (g) : series (f - a • f') φ g = series f φ g - a * series f' φ g := by
  simp only [series_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc, mul_finsum]
  exact finsum_sub_distrib (h.finite_terms s g) ((h.finite_terms s' g).subset fun _ => right_ne_zero_of_mul)

omit h in
theorem _root_.SteinbergRankThree.Picard.Minors.Spectral.compact_indicator (c : IsCompact (closure U)) : HasCompactSupport (U.indicator (1 : G → ℝ)) :=
  .of_support_subset_isCompact c (Set.support_indicator_subset.trans subset_closure)

theorem exists_card_le {U : Set G} (c : IsCompact (closure U)) : ∃ N : ℕ, ∀ g g' : G, {γ : Γ | g'⁻¹ * γ • g ∈ U ∧ φ γ ≠ 0}.encard ≤ N := by
  obtain ⟨K, k, l⟩ := h.exists_compact
  exact (Spectral.exists_card_le c k).imp fun _ b g g' => (b g g').trans' (Set.encard_mono fun _ m => ⟨subset_closure m.1, l m.2⟩)

theorem exists_abs_le (s : HasCompactSupport f) {a} (p : ∀ u, |f u| ≤ a) : ∃ C, ∀ g, |series f φ g| ≤ C := by
  obtain ⟨K, k, l⟩ := h.exists_compact
  obtain ⟨N, b⟩ := Spectral.exists_abs_le s k
  exact ⟨_, b (subset_tsupport f) l p h.bounded.choose_spec⟩

theorem bounded_series {U : Set G} (c : IsCompact (closure U)) : ∃ C, ∀ g, |series (U.indicator 1) φ g| ≤ C :=
  h.exists_abs_le (compact_indicator c) (a := 1) fun u => by by_cases u ∈ U <;> simp [*]

theorem measurable_series {U : Set G} (c : IsCompact (closure U)) (m : MeasurableSet U) : Measurable (series (U.indicator 1) φ) := by
  have : Measurable (U.indicator (1 : G → ℝ)) := measurable_one.indicator m
  rw [funext (f := series _ φ) fun g => (series_eq ..).trans (tsum_eq_finsum (L := .unconditional Γ) (h.finite_terms (compact_indicator c) g)).symm]
  exact .tsum fun γ => (this.comp (by fun_prop)).mul_const _

end IsLocal

end SteinbergRankThree.Picard.Minors
