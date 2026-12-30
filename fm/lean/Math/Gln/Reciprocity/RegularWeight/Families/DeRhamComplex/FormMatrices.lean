import Gln.Reciprocity.RegularWeight.Families.DeRhamComplex.DiagonalRescaling
import Gln.Reciprocity.RegularWeight.Families.DeRhamComplex.WeightedBounds

namespace PhiModuleTheory.O.PartialEulerHomotopy
open ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.O.BasisFormRows Finset

abbrev PartialFormIndex (C ι β : Type) (P : ι → Prop) (n : ℕ) : Type :=
  (C × (ι →₀ ℕ)) × (β × {K : Finset ι // K.card = n ∧ ∀ v ∈ K, P v})

section
variable {B : Type} [CommRing B] {ι : Type} [LinearOrder ι] [Fintype ι] {C β : Type} {P : ι → Prop}

open Classical in
noncomputable def PartialFormOperationMatrix (tgt : C → C) (Rm : Matrix β β B) (Φ : C → (ι →₀ ℕ) → Finset ι → FormCoefficients ι B)
    {n m : ℕ} (j : PartialFormIndex C ι β P n) (l : PartialFormIndex C ι β P m) : B :=
  if tgt l.1.1 = j.1.1 then Rm l.2.1 j.2.1 * Φ l.1.1 j.1.2 j.2.2.1 l.2.2.1 l.1.2 else 0

open Classical in
noncomputable def partialDeRhamMatrix₃ {n : ℕ} (j : PartialFormIndex C ι β P n) (i : PartialFormIndex C ι β P (n + 1)) : B :=
  if i.1.1 = j.1.1 ∧ i.2.1 = j.2.1 then deRhamDifferential₂ (basisCoeffForm (B := B) j.2.2.1 j.1.2) i.2.2.1 i.1.2 else 0

theorem partialDeRhamMatrix_finite_support {n : ℕ} (j : PartialFormIndex C ι β P n) :
    ∃ S : Finset (PartialFormIndex C ι β P (n + 1)), ∀ i ∉ S, partialDeRhamMatrix₃ (B := B) j i = 0 := by
  classical
  obtain ⟨s, hs⟩ := (hasFinitelyManyExponents_bC (B := B) j.2.2.1 j.1.2).deRhamDifferential₃
  refine ⟨(({j.1.1} : Finset C) ×ˢ s) ×ˢ (({j.2.1} : Finset β) ×ˢ Finset.univ), fun i hi => ?_⟩
  unfold partialDeRhamMatrix₃
  split_ifs with h
  · refine hs _ _ fun hm => hi ?_
    obtain ⟨⟨c, mo⟩, ⟨b, K⟩⟩ := i
    simp only at h hm
    obtain ⟨rfl, rfl⟩ := h
    simp [hm]
  · rfl

theorem isNull_partialFormIndex {I : Ideal B} [Finite C] [Finite β] {n : ℕ} {F : PartialFormIndex C ι β P n → B}
    (h : ∀ c b K, IsNull I (fun m => F ((c, m), (b, K)))) : IsNull I F := by
  intro k
  have hsub : {l | F l ∉ I ^ k} ⊆ ⋃ (c : C) (b : β) (K : {K : Finset ι // K.card = n ∧ ∀ v ∈ K, P v}),
      (fun m => ((c, m), (b, K))) '' {m | F ((c, m), (b, K)) ∉ I ^ k} := by
    rintro ⟨⟨c, m⟩, ⟨b, K⟩⟩ hl
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_setOf_eq]
    exact ⟨c, b, K, m, hl, rfl⟩
  exact (Set.finite_iUnion fun c => Set.finite_iUnion fun b => Set.finite_iUnion fun K =>
    ((h c b K) k).image _).subset hsub

theorem isNull_partialFormOperationMatrix_mul {I : Ideal B} [Finite C] [Finite β] (tgt : C → C) (Rm : Matrix β β B)
    (Φ : C → (ι →₀ ℕ) → Finset ι → FormCoefficients ι B) {n m : ℕ} (j : PartialFormIndex C ι β P n)
    (hΦ : ∀ c, IsResF I (Φ c j.1.2 j.2.2.1)) (μ : PartialFormIndex C ι β P m → B) :
    IsNull I (fun l : PartialFormIndex C ι β P m => PartialFormOperationMatrix tgt Rm Φ j l * μ l) := by
  classical
  refine isNull_partialFormIndex fun c b K => (hΦ c K.1).mono fun k x hx => ?_
  simp only [PartialFormOperationMatrix]
  split_ifs
  · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hx)
  · simp

theorem isNull_partialDeRhamMatrix_mul {I : Ideal B} {n : ℕ} (j : PartialFormIndex C ι β P n) (μ : PartialFormIndex C ι β P (n + 1) → B) :
    IsNull I (fun l => partialDeRhamMatrix₃ j l * μ l) := by
  obtain ⟨S, hS⟩ := partialDeRhamMatrix_finite_support (B := B) j
  exact IsNull.of_support S fun l hl => by rw [hS l hl, zero_mul]

theorem dR_basC_of_mem {L : Finset ι} {i : ι} (hi : i ∈ L) (j : ι →₀ ℕ) :
    deRhamDifferential₂ (basisCoeffForm (B := B) (L.erase i) (j + Finsupp.single i 1)) L j = insertionSign₂ i L * ((j i : B) + 1) := by
  classical
  unfold deRhamDifferential₂
  rw [Finset.sum_eq_single i]
  · simp [basisCoeffForm]
  · intro b hb hbi
    have : L.erase b ≠ L.erase i := by
      intro e
      have h1 : i ∈ L.erase b := Finset.mem_erase.mpr ⟨Ne.symm hbi, hi⟩
      rw [e] at h1
      simp at h1
    simp [basisCoeffForm, this]
  · intro h
    exact absurd hi h
end

end PhiModuleTheory.O.PartialEulerHomotopy

namespace PhiModuleTheory.O.PartialEulerHomotopy
open ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.O.BasisFormRows Finset

section
variable {B : Type} [CommRing B] {I : Ideal B} [IsAdicComplete I B] {ι : Type} [LinearOrder ι]
  [Fintype ι] {C β : Type} (P : ι → Prop) [DecidablePred P]

theorem partialHomotopyLinear_apply (Q : ℕ → B) (θ : FormCoefficients ι B) : partialHomotopyLinear P Q θ = partialHomotopy P Q θ := rfl

theorem restrictedForm_agree_sum_basis_partial {k : ℕ} {ω : Finset ι → RestrictedSeriesSubalgebra I ι} (hω : IsDegRes k ω) {s : Finset (ι →₀ ℕ)}
    (hs : ∀ K j, j ∉ s → coeffs ω K j = 0) :
    RestrictedAgreeOnPartial P ω (∑ x ∈ s ×ˢ (Finset.univ : Finset {K : Finset ι // K.card = k ∧ ∀ v ∈ K, P v}),
      coeffs ω x.2.1 x.1 • basisRestrictedForm x.1 x.2.1) := by
  classical
  intro K' hK'
  have hc : coeffs ω K' = coeffs (∑ x ∈ s ×ˢ
      (Finset.univ : Finset {K : Finset ι // K.card = k ∧ ∀ v ∈ K, P v}),
      coeffs ω x.2.1 x.1 • basisRestrictedForm (I := I) x.1 x.2.1) K' := by
    rw [coeffs_sum]
    simp only [coeffs_basisRestrictedForm]
    funext j'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisCoeffForm]
    by_cases hK : K'.card = k
    · by_cases hj : j' ∈ s
      · rw [Finset.sum_eq_single
          (⟨j', ⟨K', hK, hK'⟩⟩ : (ι →₀ ℕ) × {K : Finset ι // K.card = k ∧ ∀ v ∈ K, P v})]
        · simp
        · rintro ⟨j0, K0⟩ _ hne
          by_cases h1 : K' = K0.1
          · by_cases h2 : j' = j0
            · exfalso
              apply hne
              subst h2
              rw [Prod.mk.injEq]
              exact ⟨rfl, Subtype.ext h1.symm⟩
            · simp [h1, h2]
          · simp [h1]
        · intro hn
          exact absurd (Finset.mem_product.mpr ⟨hj, Finset.mem_univ _⟩) hn
      · rw [hs _ _ hj]
        symm
        refine Finset.sum_eq_zero fun x hx => ?_
        have hx1 : x.1 ∈ s := (Finset.mem_product.mp hx).1
        have : j' ≠ x.1 := fun e => hj (e ▸ hx1)
        simp [this]
    · rw [show coeffs ω K' j' = 0 by simp [coeffs, hω K' hK]]
      symm
      refine Finset.sum_eq_zero fun x _ => ?_
      have : K' ≠ x.2.1 := fun e => hK (e ▸ x.2.2.1)
      simp [this]
  apply Subtype.ext
  ext j'
  exact congrFun hc j'

theorem partialDeRhamMatrix_mul_homotopy [Fintype C] [Fintype β] (tgt : C → C) (Rm : Matrix β β B) (aff : C → ι → RestrictedSeriesSubalgebra I ι)
    (hblk : ∀ c k i, ¬(P k ↔ P i) → jac I (aff c) k i = 0) (g : C → RestrictedSeriesSubalgebra I ι)
    (hg : ∀ c l, MvPowerSeries.coeff l (g c : MvPowerSeries ι B) ≠ 0 → ∀ v, l v ≠ 0 → ¬P v)
    (Q : ℕ → B) {n : ℕ} (j' l : PartialFormIndex C ι β P n) :
    adicSum₂ I (fun i : PartialFormIndex C ι β P (n + 1) => partialDeRhamMatrix₃ j' i *
      PartialFormOperationMatrix tgt Rm (fun c m K => partialHomotopy P Q (coeffs (g c • pbR I (aff c) (basisRestrictedForm m K)))) i l) =
    PartialFormOperationMatrix tgt Rm (fun c m K => partialHomotopy P Q (deRhamDifferential₂ (coeffs (g c • pbR I (aff c) (basisRestrictedForm m K))))) j' l := by
  classical
  obtain ⟨s, hs⟩ := (hasFinitelyManyExponents_bC (B := B) j'.2.2.1 j'.1.2).deRhamDifferential₃
  have hdeg : IsDegRes (n + 1) (dRes (basisRestrictedForm (I := I) j'.1.2 j'.2.2.1)) :=
    isDegRes_of_coeffs (by rw [coeffs_dRes, coeffs_basisRestrictedForm]; exact (isDeg_basisForm _ j'.2.2.2.1 _).deRhamDifferential_isDeg_succ)
  have hexp := restrictedForm_agree_sum_basis_partial P hdeg (s := s) (fun K j hj => by rw [coeffs_dRes, coeffs_basisRestrictedForm]; exact hs K j hj)
  rw [adicSum_eq_sum_image _ (s ×ˢ Finset.univ) (fun x => ((j'.1.1, x.1), (j'.2.1, x.2)))]
  · by_cases hc : tgt l.1.1 = j'.1.1
    · have hE : AgreeOnPartialComponents P (deRhamDifferential₂ (coeffs (g l.1.1 • pbR I (aff l.1.1) (basisRestrictedForm j'.1.2 j'.2.2.1))))
          (coeffs (g l.1.1 • pbR I (aff l.1.1) (∑ x ∈ s ×ˢ
            (Finset.univ : Finset {K : Finset ι // K.card = n + 1 ∧ ∀ v ∈ K, P v}),
            coeffs (dRes (basisRestrictedForm (I := I) j'.1.2 j'.2.2.1)) x.2.1 x.1 • basisRestrictedForm (I := I) x.1 x.2.1))) := by
        intro K hK
        have e1 : deRhamDifferential₂ (coeffs (g l.1.1 • pbR I (aff l.1.1) (basisRestrictedForm j'.1.2 j'.2.2.1))) =
            coeffs (dRes (g l.1.1 • pbR I (aff l.1.1) (basisRestrictedForm j'.1.2 j'.2.2.1))) := rfl
        rw [e1, agreeOnPartial_coeffs P (restrictedAgreeOnPartial_dRes_smul (hg l.1.1) _) K hK, dRes_pbR_comm]
        have e2 := restrictedAgreeOnPartial_pbR P (hblk l.1.1) hexp K hK
        funext j
        simp only [coeffs, Pi.smul_apply, e2]
      have key : coeffs (g l.1.1 • pbR I (aff l.1.1) (∑ x ∈ s ×ˢ
            (Finset.univ : Finset {K : Finset ι // K.card = n + 1 ∧ ∀ v ∈ K, P v}),
            coeffs (dRes (basisRestrictedForm (I := I) j'.1.2 j'.2.2.1)) x.2.1 x.1 • basisRestrictedForm (I := I) x.1 x.2.1)) =
          ∑ x ∈ s ×ˢ (Finset.univ : Finset {K : Finset ι // K.card = n + 1 ∧ ∀ v ∈ K, P v}),
          deRhamDifferential₂ (basisCoeffForm (B := B) j'.2.2.1 j'.1.2) x.2.1 x.1 •
            coeffs (g l.1.1 • pbR I (aff l.1.1) (basisRestrictedForm x.1 x.2.1)) := by
        rw [pullback_sum_smul, Finset.smul_sum]
        simp_rw [smul_comm (g l.1.1)]
        rw [coeffs_sum]
        simp only [coeffs_dRes, coeffs_basisRestrictedForm]
      have hk := congrArg (fun θ => partialHomotopyLinear (B := B) P Q θ l.2.2.1 l.1.2) key
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, partialHomotopyLinear_apply] at hk
      have hl := congrFun (agreeOnPartial_partialHomotopy P hE Q l.2.2.1 l.2.2.2.2) l.1.2
      simp only [PartialFormOperationMatrix, partialDeRhamMatrix₃, hc, if_true, and_self]
      rw [hl, hk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    · simp [PartialFormOperationMatrix, hc]
  · intro x _ y _ e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext e.1.2 e.2.2
  · intro i hi
    obtain ⟨⟨c, mo⟩, ⟨b, K⟩⟩ := i
    have h1 : partialDeRhamMatrix₃ j' ((c, mo), (b, K)) ≠ (0 : B) := left_ne_zero_of_mul hi
    unfold partialDeRhamMatrix₃ at h1
    by_cases h : c = j'.1.1 ∧ b = j'.2.1
    · rw [if_pos h] at h1
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨(mo, K), Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
      by_contra hm
      exact h1 (hs _ _ hm)
    · rw [if_neg h] at h1
      exact absurd rfl h1
end

end PhiModuleTheory.O.PartialEulerHomotopy

namespace PhiModuleTheory.O.PartialEulerHomotopy
open ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.O.BasisFormRows Finset

section
variable {B : Type} [CommRing B] {I : Ideal B} [IsAdicComplete I B] {ι : Type} [LinearOrder ι]
  [Fintype ι] {C β : Type} {P : ι → Prop}

theorem operationMatrix_mul_partialDeRhamMatrix (tgt : C → C) (Rm : Matrix β β B) (Φ : C → (ι →₀ ℕ) → Finset ι → FormCoefficients ι B)
    {n : ℕ} (j' l : PartialFormIndex C ι β P (n + 1)) :
    adicSum₂ I (fun m : PartialFormIndex C ι β P n => PartialFormOperationMatrix tgt Rm Φ j' m * partialDeRhamMatrix₃ m l) =
    PartialFormOperationMatrix tgt Rm (fun c m K => deRhamDifferential₂ (Φ c m K)) j' l := by
  classical
  have hcard : ∀ i ∈ l.2.2.1, (l.2.2.1.erase i).card = n := fun i hi => by
    rw [Finset.card_erase_of_mem hi, l.2.2.2.1]
    rfl
  let h : {i // i ∈ l.2.2.1} → PartialFormIndex C ι β P n := fun i =>
    ((l.1.1, l.1.2 + Finsupp.single i.1 1), (l.2.1, ⟨l.2.2.1.erase i.1, hcard i.1 i.2,
      fun v hv => l.2.2.2.2 v (Finset.mem_of_mem_erase hv)⟩))
  rw [adicSum_eq_sum_image _ Finset.univ h]
  · by_cases hc : tgt l.1.1 = j'.1.1
    · have eR : PartialFormOperationMatrix tgt Rm (fun c m K => deRhamDifferential₂ (Φ c m K)) j' l = ∑ i : {i // i ∈ l.2.2.1},
          Rm l.2.1 j'.2.1 * (insertionSign₂ i.1 l.2.2.1 * (((l.1.2 i.1 : B) + 1) *
            Φ l.1.1 j'.1.2 j'.2.2.1 (l.2.2.1.erase i.1) (l.1.2 + Finsupp.single i.1 1))) := by
        simp only [PartialFormOperationMatrix, hc, if_true]
        rw [deRhamDifferential₂, Finset.mul_sum]
        exact (Finset.sum_coe_sort l.2.2.1 (fun i => Rm l.2.1 j'.2.1 * (insertionSign₂ i l.2.2.1 *
          (((l.1.2 i : B) + 1) * Φ l.1.1 j'.1.2 j'.2.2.1 (l.2.2.1.erase i)
            (l.1.2 + Finsupp.single i 1))))).symm
      rw [eR]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [PartialFormOperationMatrix, partialDeRhamMatrix₃, h, hc, if_true, and_self]
      rw [dR_basC_of_mem i.2]
      ring
    · rw [Finset.sum_eq_zero]
      · simp [PartialFormOperationMatrix, hc]
      · intro i _
        simp [PartialFormOperationMatrix, h, hc]
  · intro x _ y _ e
    simp only [h, Prod.mk.injEq] at e
    exact Subtype.ext (Finsupp.single_left_injective one_ne_zero (add_left_cancel e.1.2))
  · intro m hm
    obtain ⟨⟨c, mo⟩, ⟨b, K⟩⟩ := m
    have h2 : partialDeRhamMatrix₃ ((c, mo), (b, K)) l ≠ (0 : B) := right_ne_zero_of_mul hm
    unfold partialDeRhamMatrix₃ at h2
    by_cases hcb : l.1.1 = c ∧ l.2.1 = b
    · rw [if_pos hcb] at h2
      obtain ⟨rfl, rfl⟩ := hcb
      obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
      have h3 : l.2.2.1.erase i = K.1 := by
        by_contra h3
        simp [basisCoeffForm, h3] at hne
      have h4 : l.1.2 + Finsupp.single i 1 = mo := by
        by_contra h4
        simp [basisCoeffForm, h3, h4] at hne
      refine ⟨⟨i, hi⟩, Finset.mem_univ _, ?_⟩
      subst h4
      exact Prod.ext rfl (Prod.ext rfl (Subtype.ext h3))
    · rw [if_neg hcb] at h2
      exact absurd rfl h2
end

end PhiModuleTheory.O.PartialEulerHomotopy
