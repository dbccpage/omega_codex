import Gln.Reciprocity.FontaineMazur.Character.Compact.CauchyEquality
import Gln.ForMathlib.Representation.Brauer

noncomputable section

open MeasureTheory Subgroup
open scoped Pointwise

namespace FontaineMazurTheory.Character.Compact

variable {Q : Type} [Group Q] [Fintype Q]

theorem mean_mem_of_perfect [Nontrivial Q] (perfect : commutator Q = ⊤) {c : Q → ℂ} (conj : ∀ x g, c (x * g * x⁻¹) = c g)
    {A : AddSubgroup ℂ} (h : ∀ T : Subgroup Q, T ≠ ⊤ → (∑ g, res T c g) / Nat.card T ∈ A) : (∑ g, c g) / Nat.card Q ∈ A := by
  classical
  have key (U : Subgroup Q) (n : normalizer (U : Set Q)) : U ⊔ zpowers n.1 = ⊤ ↔ U = ⊤ := by
    refine ⟨fun h => ?_, fun h => by simp [h]⟩
    have normal : U.Normal := normalizer_eq_top_iff.1 (top_unique (h ▸ sup_le le_normalizer (zpowers_le.2 n.2)))
    exact top_unique (perfect ▸ normal.commutator_le_of_self_sup_commutative_eq_top h inferInstance)
  have dress : DressCongruences fun U : Subgroup Q => if U = ⊤ then 0 else 1 :=
    ⟨fun x U => by simp only [smul_eq_iff_eq_inv_smul, ← map_inv, Normal.conj_smul_eq_self], fun U => by
      simp only [key, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, dvd_mul_right]⟩
  let Φ : (Subgroup Q → ℤ) →+ ℂ := .mk' (fun m => (∑ g, m (zpowers g) * c g) / Nat.card Q)
    (by simp [add_mul, Finset.sum_add_distrib, add_div])
  have mem := (AddSubgroup.closure_le (A.comap Φ)).2 ?_
    (dress.mem_closure_mark (S := {U | U ≠ ⊤}) (fun _ _ le ne => ne_top_of_le_ne_top ne le) (by simp))
  · have proper (g : Q) : zpowers g ≠ ⊤ := by simpa using (key ⊥ ⟨g, by rw [normalizer_eq_top]; trivial⟩).not
    simpa [Φ, proper] using mem
  rintro _ ⟨T, hT, rfl⟩
  have inner (x : Q) : ∑ g, (if x⁻¹ * g * x ∈ T then 1 else 0) * c g = ∑ g, res T c g := by
    rw [← (MulAut.conj x).toEquiv.sum_comp]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp [conj, res, Set.indicator_apply, show x⁻¹ * (x * g * x⁻¹) * x = g by group]
  change (∑ g, T.mark (zpowers g) * c g) / Nat.card Q ∈ A
  convert h T hT using 1
  simp only [mark_zpowers, inducedClassFun, Pi.one_apply, dite_eq_ite, mul_assoc (_ : ℂ), ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [inner, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card]
  field_simp

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] {μ : Measure K} [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

theorem integral_conjugate (f : K → ℂ) (x : K) : ∫ k, f (x⁻¹ * k * x) ∂μ = ∫ k, f k ∂μ := by
  have : μ.IsMulRightInvariant := ⟨fun g =>
    have := Measure.isProbabilityMeasure_map (μ := μ) (measurable_mul_const g).aemeasurable
    Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
  rw [integral_mul_left_eq_self fun k => f (k * x), integral_mul_right_eq_self]

theorem integral_mem_of_perfect {π : K →* Q} (onto : Function.Surjective π) (isOpen : IsOpen (π.ker : Set K))
    {S : Subgroup Q} (ne : S ≠ ⊥) (perfect : ⁅S, S⁆ = S) {F : K → ℂ} (hF : Continuous F)
    (conj : ∀ x ∈ S.comap π, ∀ k, F (x⁻¹ * k * x) = F k) {A : AddSubgroup ℂ}
    (h : ∀ T < S, (T.comap π).index * ∫ k, res (T.comap π) F k ∂μ ∈ A) :
    (S.comap π).index * ∫ k, res (S.comap π) F k ∂μ ∈ A := by
  classical
  have := S.nontrivial_iff_ne_bot.2 ne
  have fibre (q : Q) : MeasurableSet {k | π k = q} := by
    obtain ⟨x, rfl⟩ := onto q
    convert (isOpen.preimage (continuous_mul_const x⁻¹)).measurableSet using 1
    ext k; simp [mul_inv_eq_one]
  let c (q : S) := Nat.card Q * ∫ k, {k | π k = q}.indicator F k ∂μ
  have mean (T : Subgroup S) : (∑ g, res T c g) / Nat.card T =
      ((T.map S.subtype).comap π).index * ∫ k, res ((T.map S.subtype).comap π) F k ∂μ := by
    have split k : res ((T.map S.subtype).comap π) F k = ∑ q with q ∈ T, {k | π k = q.1}.indicator F k := by
      rw [← Finset.indicator_biUnion_apply _ (fun q : S => {k | π k = q.1}) fun a _ b _ ne =>
        Set.disjoint_left.2 fun k ha hb => ne (Subtype.ext (Eq.trans (Eq.symm ha) hb)), res]
      congr 1; ext k; simp
    simp only [split]
    rw [integral_finset_sum _ fun q _ => (integrable hF).indicator (fibre _), index_comap_of_surjective _ onto,
      div_eq_iff (by simp), mul_right_comm, ← card_subtype S T, ← Nat.cast_mul, index_mul_card, Finset.mul_sum, Finset.sum_filter]
    simp [res, Set.indicator_apply, c]
  have top : (⊤ : Subgroup S).map S.subtype = S := by rw [← MonoidHom.range_eq_map, range_subtype]
  rw [← top, ← mean, card_top]
  simp only [res_of_mem (mem_top _)]
  refine mean_mem_of_perfect (map_injective S.subtype_injective (by rw [map_subtype_commutator, perfect, top]))
    (fun x g => ?_) fun T hT => mean T ▸ h _ ((map_subtype_lt_map_subtype.2 hT.lt_top).trans_eq top)
  obtain ⟨y, hy⟩ := onto x
  simp only [c]
  rw [← integral_conjugate ({k | π k = g}.indicator F) y]
  congr 2; ext k
  simp [Set.indicator_apply, conj y (by simp [hy]), hy, eq_mul_inv_iff_mul_eq, mul_assoc x.1⁻¹, inv_mul_eq_iff_eq_mul]

end FontaineMazurTheory.Character.Compact
