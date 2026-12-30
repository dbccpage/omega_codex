import Gln.GaussianModel.QuaternionForms.Disc.Group.Convolution

noncomputable section
namespace QuaternionForms
open Set Function Filter Topology MeasureTheory
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false

variable {D D' : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D'] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {σ τ : D} {a b c ℓ ε : ℝ} {K U V : Set D} {μ ν : Measure D} {A B B' C C' P P' Q Q' : Profile D}

namespace Profile

theorem ind_apply (h : IsCompact V) (k : IsOpen V) (σ : D) : ind V σ = V.indicator 1 σ :=
  (of_apply (IsClopen.continuous_indicator ⟨h.isClosed, k⟩ continuous_one) (.intro h (by simp +contextual))).trans
    (max_eq_left (indicator_nonneg (by simp) _))

theorem tsupport_ind (h : IsCompact V) (k : IsOpen V) : tsupport (ind V) = V :=
  (congrArg closure (by ext; simp [ind_apply h k])).trans h.isClosed.closure_eq

theorem ofReal_ind (h : IsCompact V) (k : IsOpen V) : (fun σ => ENNReal.ofReal (ind V σ)) = V.indicator 1 := by
  ext σ; by_cases m : σ ∈ V <;> simp [ind_apply h k, m]

theorem lintegral_ind (h : IsCompact V) (k : IsOpen V) (μ : Measure D) : ∫⁻ σ, .ofReal (ind V σ) ∂μ = μ V := by
  rw [ofReal_ind h k, lintegral_indicator_one k.measurableSet]

theorem measure_ind (h : IsCompact V) (k : IsOpen V) : (ind V).measure = (haar D).restrict V := by
  rw [measure, ofReal_ind h k, withDensity_indicator_one k.measurableSet]

theorem mass_ind (h : IsCompact V) (k : IsOpen V) : (ind V).mass = (haar D).real V := by
  rw [← measure_real_univ, measure_ind h k]; simp

theorem inside_ind (h : IsCompact V) (k : IsOpen V) (l : a < b) : a • ind V ⋐ b • ind V := by
  obtain p | p := le_or_gt a 0
  · simp [smul_of_nonpos p]
  simp +contextual [Inside, tsupport_smul p, tsupport_ind h k, ind_apply h k, p.le, l]

theorem adj_ind (J : Subgroup D) [CompactSpace J] (h : IsOpen (J : Set D)) : (ind (J : Set D)).adj = ind J := by
  ext σ
  simp only [adj_apply, ind_apply (isCompact_iff_compactSpace.2 ‹_›) h]
  by_cases m : σ ∈ J
  exacts [by simpa [m] using Scaled.le_inertia J m, by simp [m]]

theorem conv_ind (J : Subgroup D) [CompactSpace J] (h : IsOpen (J : Set D)) (k : tsupport B ⊆ J) : B.conv (ind J) = B.mass • ind (J : Set D) := by
  ext σ
  rw [conv_apply', smul_apply_of_nonneg B.mass_nonneg, mass, ← integral_mul_const]
  congr 1; ext τ
  by_cases m : τ ∈ tsupport B
  · by_cases n : σ ∈ J <;> simp [ind_apply (isCompact_iff_compactSpace.2 ‹_›) h, J.mul_mem_cancel_left (J.inv_mem (k m)), n]
  · simp [eq_zero_of_notMem m]

theorem fitsInside_ind (J : Subgroup D) [CompactSpace J] (h : IsOpen (J : Set D)) (l : a + b < c) :
    FitsInside (a • ind (J : Set D)) (b • ind (J : Set D)) (c • ind (J : Set D)) := by
  have k : IsCompact (J : Set D) := isCompact_iff_compactSpace.2 ‹_›
  obtain p | p := le_or_gt a 0
  · simp [smul_of_nonpos p]
  obtain q | q := le_or_gt b 0
  · simp [smul_of_nonpos q]
  rw [FitsInside, tsupport_smul p, tsupport_smul q, tsupport_ind k h]
  intro σ (m : σ ∈ J) τ (n : τ ∈ J)
  simp [ind_apply k h, m, n, J.mul_mem m n, p.le, q.le, l, discExp_eq_one_iff_pos_eq_zero.2 (Scaled.le_inertia J m)]

theorem exists_inside_comap (P : Profile D) (π : ScaledHom D D') : ∃ Q : Profile D', P ⋐ Q.comap π :=
  let ⟨Q, e, _⟩ := exists_bump (P.isCompact_tsupport.image π.continuous) isOpen_univ (subset_univ _)
  let ⟨c, _, i⟩ := exists_inside_smul (P := P) (Q := Q.comap π) fun σ m => by simp [e _ ⟨σ, m, rfl⟩]
  ⟨c • Q, i⟩

theorem exists_eq_comap {π : ScaledHom D D'} (h : Surjective π) (k : ∀ τ, π τ = 1 → P.shift τ = P) : ∃ Q : Profile D', P = Q.comap π := by
  have e (σ : D) : P (surjInv h (π σ)) = P σ := by
    conv_lhs => rw [← k (σ⁻¹ * surjInv h (π σ)) (by simp [surjInv_eq])]
    simp
  refine ⟨⟨P ∘ surjInv h, (π.isOpenQuotientMap h).isQuotientMap.continuous_iff.2 (P.continuous.congr fun σ => (e σ).symm), by simp,
    .intro (P.isCompact_tsupport.image π.continuous) fun σ n => eq_zero_of_notMem (P := P) fun m => n ⟨_, m, surjInv_eq h σ⟩⟩, ext fun σ => (e σ).symm⟩

theorem comap_conv {π : ScaledHom D' D} (h : Surjective π) (B C : Profile D) : (B.conv C).comap π = (B.comap π).conv (C.comap π) := by
  ext
  rw [comap_apply, conv_apply, conv_apply, ← π.map_haar h, integral_map (by fun_prop) (by fun_prop)]
  simp

variable {π : ScaledHom D D'}

theorem extend_apply (e : IsOpenEmbedding π) (P : Profile D) (σ : D) : P.extend π (π σ) = P σ := by
  have c : Continuous (Function.extend π P 0) := continuous_of_tsupport fun σ m => by
    obtain ⟨σ, -, rfl⟩ := P.compact.tsupport_extend_zero_subset π.continuous m
    rw [← e.continuousAt_iff, extend_comp e.injective]
    fun_prop
  simp [extend, of_apply c (P.compact.extend_zero π.continuous), e.injective.extend_apply]

theorem extend_of_notMem (P : Profile D) {σ : D'} (h : σ ∉ range π) : P.extend π σ = 0 := by
  unfold extend of; split_ifs <;> simp [extend_apply' _ _ _ h]

theorem extend_eq (e : IsOpenEmbedding π) {Q : Profile D'} (h : Q.comap π = P) (k : ∀ σ ∉ range π, Q σ = 0) : P.extend π = Q := by
  ext σ
  obtain ⟨σ, rfl⟩ | n := em (σ ∈ range π)
  exacts [by simp [extend_apply e, ← h], by rw [k σ n, P.extend_of_notMem n]]

theorem comap_extend (e : IsOpenEmbedding π) (P : Profile D) : (P.extend π).comap π = P := ext (extend_apply e P)

theorem extend_comap (e : IsOpenEmbedding π) {Q : Profile D'} (h : tsupport Q ⊆ range π) : (Q.comap π).extend π = Q :=
  extend_eq e rfl fun σ n => eq_zero_of_notMem (mt (@h σ) n)

theorem tsupport_extend (e : IsOpenEmbedding π) (P : Profile D) : tsupport (P.extend π) = π '' tsupport P := by
  refine (congrArg closure (Set.ext fun σ => ?_)).trans (π.isProperMap.isClosedMap.closure_image_eq_of_continuous π.continuous _)
  obtain ⟨σ, rfl⟩ | n := em (σ ∈ range π)
  exacts [by simp [extend_apply e, e.injective.eq_iff], iff_of_false (by simp [P.extend_of_notMem n]) fun m => n (image_subset_range _ _ m)]

theorem extend_zero (e : IsOpenEmbedding π) : (0 : Profile D).extend π = 0 := extend_eq e rfl (by simp)

theorem extend_add (e : IsOpenEmbedding π) (P Q : Profile D) : (P + Q).extend π = P.extend π + Q.extend π :=
  extend_eq e (by simp [comap_extend e]) fun _ n => by simp [extend_of_notMem _ n]

theorem extend_sup (e : IsOpenEmbedding π) (P Q : Profile D) : (P ⊔ Q).extend π = P.extend π ⊔ Q.extend π :=
  extend_eq e (by simp [comap_extend e]) fun _ n => by simp [extend_of_notMem _ n]

theorem extend_inf (e : IsOpenEmbedding π) (P Q : Profile D) : (P ⊓ Q).extend π = P.extend π ⊓ Q.extend π :=
  extend_eq e (by simp [comap_extend e]) fun _ n => by simp [extend_of_notMem _ n]

theorem extend_smul (e : IsOpenEmbedding π) (c : ℝ) (P : Profile D) : (c • P).extend π = c • P.extend π :=
  extend_eq e (by simp [comap_extend e]) fun _ n => by simp [extend_of_notMem _ n]

theorem extend_adj (e : IsOpenEmbedding π) (P : Profile D) : P.adj.extend π = (P.extend π).adj :=
  extend_eq e (by simp [comap_extend e]) fun σ n => by simpa using P.extend_of_notMem (π := π) (σ := σ⁻¹) fun ⟨ρ, h⟩ => n ⟨ρ⁻¹, by simp [h]⟩

theorem extend_shift (e : IsOpenEmbedding π) (P : Profile D) (τ : D) : (P.shift τ).extend π = (P.extend π).shift (π τ) :=
  extend_eq e (by simp [comap_extend e]) fun σ n => P.extend_of_notMem fun ⟨ρ, h⟩ => n ⟨ρ * τ, by simp [h]⟩

theorem extend_sharp (e : IsOpenEmbedding π) (P : Profile D) (τ : D) : (P.sharp τ).extend π = (P.extend π).sharp (π τ) := by
  simpa [← extend_adj e] using congrArg adj (extend_shift e P.adj τ)

theorem extend_mono (e : IsOpenEmbedding π) (h : P ≤ Q) : P.extend π ≤ Q.extend π := by
  rw [← sup_eq_right, ← extend_sup e, sup_eq_right.2 h]

theorem Inside.extend (h : P ⋐ Q) (e : IsOpenEmbedding π) : P.extend π ⋐ Q.extend π := by
  simpa [Inside, tsupport_extend e, extend_apply e] using h

theorem Fits.extend (h : Fits B C P) (e : IsOpenEmbedding π) : Fits (B.extend π) (C.extend π) (P.extend π) := fun σ τ m n => by
  obtain ⟨σ, b, rfl⟩ := (tsupport_extend e B).le (mem_tsupport m)
  obtain ⟨τ, c, rfl⟩ := (tsupport_extend e C).le (mem_tsupport n)
  simpa only [← map_mul, extend_apply e, π.discExp_map] using h.le b c

theorem FitsInside.extend (h : FitsInside B C P) (e : IsOpenEmbedding π) : FitsInside (B.extend π) (C.extend π) (P.extend π) := by
  simpa only [FitsInside, tsupport_extend e, forall_mem_image, ← map_mul, extend_apply e, π.discExp_map] using h

theorem lintegral_extend (e : IsOpenEmbedding π) (P : Profile D) (μ : Measure D') :
    ∫⁻ σ, .ofReal (P.extend π σ) ∂μ = ∫⁻ σ, .ofReal (P σ) ∂μ.comap π := by
  rw [← setLIntegral_eq_of_support_subset (s := range π) (support_subset_iff'.2 fun _ n => by simp [P.extend_of_notMem n]),
    ← e.measurableEmbedding.map_comap, e.measurableEmbedding.lintegral_map]
  simp [extend_apply e]

theorem map_measure (e : IsOpenEmbedding π) (P : Profile D) : P.measure.map π = ((π.index : ℝ) • P.extend π).measure :=
  Measure.ext_of_lintegral _ fun f _ => by
    rw [e.measurableEmbedding.lintegral_map, measure_smul, lintegral_smul_measure, lintegral_measure, lintegral_measure,
      ← setLIntegral_eq_of_support_subset (s := range π) (support_subset_iff'.2 fun _ n => by simp [P.extend_of_notMem n]),
      ← lintegral_smul_measure, ENNReal.ofReal_natCast, ← π.map_haar_of_isOpenMap e.isOpenMap, e.measurableEmbedding.lintegral_map]
    simp [extend_apply e]

theorem mass_extend (e : IsOpenEmbedding π) (P : Profile D) : π.index * (P.extend π).mass = P.mass := by
  simpa [map_measureReal_apply π.measurable] using congrArg (·.real univ) (map_measure e P).symm

end Profile
end QuaternionForms
