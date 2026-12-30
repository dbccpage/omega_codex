import Gln.Reciprocity.RegularWeight.Families.Classicality.PoincareStatements
import Gln.Reciprocity.RegularWeight.Families.Distributions.WeightedDivisibility
import Gln.Reciprocity.RegularWeight.Families.DeRhamComplex.ExteriorDerivative
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.DoubleCosetContraction
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

theorem torsDc : DoubleCosetReachable := by
  intro A Δ _ _ Tp _ U 𝔇 t t₀ p c M S R hdc hS hR h0 δ hδ x hx
  obtain ⟨k, k', -, -, rfl⟩ := (hdc δ).1 hδ
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ← map_smul]
  exact hR k _ (h0 _ (hS k' x hx))

end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O.BasisFormCoefficients
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)
  {A : Type} [CommRing A] {B : Type} [CommRing B] [Algebra A B] (ϖ : A)

theorem coeff_bForm_self (m : PositiveRootVariables L S →₀ ℕ) (K : Finset (PositiveRootVariables L S)) :
    MvPowerSeries.coeff m ((bForm L S ϖ m K K : RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) :
      MvPowerSeries (PositiveRootVariables L S) B) = 1 := by
  classical
  unfold bForm
  rw [if_pos rfl]
  show MvPowerSeries.coeff m ((MvPolynomial.monomial m (1 : B) : MvPolynomial (PositiveRootVariables L S) B) :
    MvPowerSeries (PositiveRootVariables L S) B) = 1
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_monomial, if_pos rfl]

theorem coeff_bForm_ne (m n : PositiveRootVariables L S →₀ ℕ) (K K' : Finset (PositiveRootVariables L S)) (h : ¬ (K' = K ∧ n = m)) :
    MvPowerSeries.coeff n ((bForm L S ϖ m K K' : RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) :
      MvPowerSeries (PositiveRootVariables L S) B) = 0 := by
  classical
  unfold bForm
  split_ifs with hK
  · show MvPowerSeries.coeff n ((MvPolynomial.monomial m (1 : B) : MvPolynomial (PositiveRootVariables L S) B) :
      MvPowerSeries (PositiveRootVariables L S) B) = 0
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_monomial, if_neg]
    exact fun e => h ⟨hK, e.symm⟩
  · rfl

variable [LinearOrder (PositiveRootVariables L S)]

theorem exists_erase_of_deRham_coeff_ne_zero (m n : PositiveRootVariables L S →₀ ℕ) (K M : Finset (PositiveRootVariables L S))
    (h : MvPowerSeries.coeff n ((dRes (bForm L S ϖ m K) M :
      RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) : MvPowerSeries (PositiveRootVariables L S) B) ≠ 0) :
    ∃ u ∈ M, M.erase u = K ∧ n + Finsupp.single u 1 = m := by
  rw [coeff_dRes] at h
  obtain ⟨u, hu, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨u, hu, ?_⟩
  by_contra hc
  exact hne (by rw [coeff_bForm_ne L S ϖ m _ K _ hc, mul_zero, mul_zero])

theorem deRham_coeff_eq (n : PositiveRootVariables L S →₀ ℕ) (M : Finset (PositiveRootVariables L S)) (u : PositiveRootVariables L S) (hu : u ∈ M) :
    MvPowerSeries.coeff n ((dRes (bForm L S ϖ (n + Finsupp.single u 1) (M.erase u)) M :
      RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) : MvPowerSeries (PositiveRootVariables L S) B) =
      insertionSign₂ u M * ((n u : B) + 1) := by
  rw [coeff_dRes, Finset.sum_eq_single u]
  · rw [coeff_bForm_self, mul_one]
  · intro v _ hv
    rw [coeff_bForm_ne L S ϖ _ _ _ _ ?_, mul_zero, mul_zero]
    rintro ⟨e, -⟩
    have : u ∈ M.erase v := Finset.mem_erase.mpr ⟨fun h => hv h.symm, hu⟩
    rw [e] at this
    exact Finset.notMem_erase u M this
  · intro h; exact absurd hu h

omit [LinearOrder (PositiveRootVariables L S)] in
theorem wdeg_add_single_one (w : PositiveRootVariables L S → ℕ) (n : PositiveRootVariables L S →₀ ℕ) (u : PositiveRootVariables L S) :
    weightedDegree w (n + Finsupp.single u 1) = weightedDegree w n + w u := by
  unfold weightedDegree
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring),
    Finsupp.sum_single_index (by simp), mul_one]
end

end PhiModuleTheory.O.BasisFormCoefficients
end
end
section

noncomputable section
namespace PhiModuleTheory.O.BasisFormCoefficients
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)
  {A : Type} [CommRing A] {B : Type} [CommRing B] [Algebra A B] (ϖ : A)
  [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] {β : Type}

theorem dMat_ne (k : ℕ) (j : FIx L s S β k) (l : FIx L s S β (k + 1))
    (h : dMat (B := B) L s S ϖ k j l ≠ 0) :
    l.1.1 = j.1.1 ∧ l.2.1 = j.2.1 ∧
      ∃ u ∈ l.2.2.1, l.2.2.1.erase u = j.2.2.1 ∧ l.1.2 + Finsupp.single u 1 = j.1.2 := by
  unfold dMat at h
  split_ifs at h with hc
  · exact ⟨hc.1, hc.2, exists_erase_of_deRham_coeff_ne_zero L S ϖ _ _ _ _ h⟩
  · exact absurd rfl h

theorem dMat_null (k : ℕ) (j : FIx L s S β k) :
    IsNull (Ideal.span {algebraMap A B ϖ}) (dMat (B := B) L s S ϖ k j) := by
  refine isNull_image _ (Finset.univ : Finset {u : PositiveRootVariables L S // u ∉ j.2.2.1})
    (fun u => ((j.1.1, j.1.2 - Finsupp.single u.1 1),
      (j.2.1, ⟨insert u.1 j.2.2.1, by rw [Finset.card_insert_of_notMem u.2, j.2.2.2]⟩))) ?_
  intro l hl
  obtain ⟨h1, h2, u, hu, he, hm⟩ := dMat_ne L s S ϖ k j l hl
  have hK : u ∉ j.2.2.1 := by rw [← he]; exact Finset.notMem_erase u _
  refine ⟨⟨u, hK⟩, Finset.mem_univ _, Prod.ext (Prod.ext h1.symm ?_) (Prod.ext h2.symm (Subtype.ext ?_))⟩
  · show j.1.2 - Finsupp.single u 1 = l.1.2
    rw [← hm, add_tsub_cancel_right]
  · show insert u j.2.2.1 = l.2.2.1
    rw [← he, Finset.insert_erase hu]

theorem dMat_deg (k : ℕ) (j : FIx L s S β k) (l : FIx L s S β (k + 1))
    (h : formMonomialDegree L s S k j ≠ formMonomialDegree L s S (k + 1) l) : dMat (B := B) L s S ϖ k j l = 0 := by
  by_contra hne
  obtain ⟨-, -, u, hu, he, hm⟩ := dMat_ne L s S ϖ k j l hne
  apply h
  unfold formMonomialDegree monomialWeightedDegree₂
  rw [← hm, wdeg_add_single_one, ← he, ← Finset.add_sum_erase l.2.2.1 (wv L S) hu]
  ring
end

end PhiModuleTheory.O.BasisFormCoefficients
end
end
section

noncomputable section
namespace PhiModuleTheory.O.BasisFormCoefficients
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)
  {A : Type} [CommRing A] {B : Type} [CommRing B] [Algebra A B] (ϖ : A)
  [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] {β : Type}

def lowerFormIndex {k : ℕ} (l : FIx L s S β (k + 1)) (u : {u : PositiveRootVariables L S // u ∈ l.2.2.1}) : FIx L s S β k :=
  ((l.1.1, l.1.2 + Finsupp.single u.1 1),
    (l.2.1, ⟨l.2.2.1.erase u.1, by rw [Finset.card_erase_of_mem u.2, l.2.2.2]; rfl⟩))

def upperFormIndex {k : ℕ} (j : FIx L s S β k) (u : {u : PositiveRootVariables L S // u ∉ j.2.2.1}) : FIx L s S β (k + 1) :=
  ((j.1.1, j.1.2 - Finsupp.single u.1 1),
    (j.2.1, ⟨insert u.1 j.2.2.1, by rw [Finset.card_insert_of_notMem u.2, j.2.2.2]⟩))

theorem lowerFormIndex_inj {k : ℕ} (l : FIx L s S β (k + 1)) :
    Set.InjOn (lowerFormIndex L s S l) (Finset.univ : Finset {u : PositiveRootVariables L S // u ∈ l.2.2.1}) :=
  fun a _ b _ e => Subtype.ext (Finsupp.single_left_injective one_ne_zero
    (add_left_cancel (congrArg (fun x : FIx L s S β k => x.1.2) e)))

theorem upperFormIndex_inj {k : ℕ} (j : FIx L s S β k) :
    Set.InjOn (upperFormIndex L s S j) (Finset.univ : Finset {u : PositiveRootVariables L S // u ∉ j.2.2.1}) := by
  intro a _ b _ e
  have e' : insert a.1 j.2.2.1 = insert b.1 j.2.2.1 :=
    congrArg (fun x : FIx L s S β (k + 1) => x.2.2.1) e
  have h := Finset.mem_insert_self a.1 j.2.2.1
  rw [e', Finset.mem_insert] at h
  rcases h with h | h
  · exact Subtype.ext h
  · exact absurd h a.2

theorem dMat_ne_dn {k : ℕ} (j : FIx L s S β k) (l : FIx L s S β (k + 1))
    (h : dMat (B := B) L s S ϖ k j l ≠ 0) : ∃ u, lowerFormIndex L s S l u = j := by
  obtain ⟨h1, h2, u, hu, he, hm⟩ := dMat_ne L s S ϖ k j l h
  exact ⟨⟨u, hu⟩, Prod.ext (Prod.ext h1 hm) (Prod.ext h2 (Subtype.ext he))⟩

theorem dMat_ne_up {k : ℕ} (j : FIx L s S β k) (l : FIx L s S β (k + 1))
    (h : dMat (B := B) L s S ϖ k j l ≠ 0) : ∃ u, upperFormIndex L s S j u = l := by
  obtain ⟨h1, h2, u, hu, he, hm⟩ := dMat_ne L s S ϖ k j l h
  have hK : u ∉ j.2.2.1 := by rw [← he]; exact Finset.notMem_erase u _
  refine ⟨⟨u, hK⟩, Prod.ext (Prod.ext h1.symm ?_) (Prod.ext h2.symm (Subtype.ext ?_))⟩
  · show j.1.2 - Finsupp.single u 1 = l.1.2
    rw [← hm, add_tsub_cancel_right]
  · show insert u j.2.2.1 = l.2.2.1
    rw [← he, Finset.insert_erase hu]

theorem dMat_dn {k : ℕ} (l : FIx L s S β (k + 1)) (u : {u : PositiveRootVariables L S // u ∈ l.2.2.1}) :
    dMat (B := B) L s S ϖ k (lowerFormIndex L s S l u) l = insertionSign₂ u.1 l.2.2.1 * ((l.1.2 u.1 : B) + 1) := by
  unfold dMat
  rw [if_pos ⟨rfl, rfl⟩]
  exact deRham_coeff_eq L S ϖ _ _ u.1 u.2

theorem dMat_up {k : ℕ} (j : FIx L s S β k) (u : {u : PositiveRootVariables L S // u ∉ j.2.2.1}) :
    dMat (B := B) L s S ϖ k j (upperFormIndex L s S j u) =
      MvPowerSeries.coeff (j.1.2 - Finsupp.single u.1 1)
        ((dRes (bForm L S ϖ j.1.2 j.2.2.1) (insert u.1 j.2.2.1) :
          RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) : MvPowerSeries (PositiveRootVariables L S) B) := by
  unfold dMat
  rw [if_pos ⟨rfl, rfl⟩]
  rfl
end

end PhiModuleTheory.O.BasisFormCoefficients
end
end
section

noncomputable section
namespace PhiModuleTheory.O.BasisFormCoefficients
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)
  {A : Type} [CommRing A] {B : Type} [CommRing B] [Algebra A B] (ϖ : A)
  [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] {β : Type}

omit [Fintype (PositiveRootVariables L S)] in
theorem exists_insert_of_deRham_coeff_ne_zero (m n : PositiveRootVariables L S →₀ ℕ) (K M : Finset (PositiveRootVariables L S))
    (h : MvPowerSeries.coeff n ((dRes (bForm L S ϖ m K) M :
      RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) : MvPowerSeries (PositiveRootVariables L S) B) ≠ 0) :
    ∃ u : {u : PositiveRootVariables L S // u ∉ K}, insert u.1 K = M ∧ m - Finsupp.single u.1 1 = n := by
  obtain ⟨u, hu, he, hm⟩ := exists_erase_of_deRham_coeff_ne_zero L S ϖ m n K M h
  have hK : u ∉ K := by rw [← he]; exact Finset.notMem_erase u _
  refine ⟨⟨u, hK⟩, ?_, ?_⟩
  · show insert u K = M
    rw [← he, Finset.insert_erase hu]
  · show m - Finsupp.single u 1 = n
    rw [← hm, add_tsub_cancel_right]

omit [Fintype (PositiveRootVariables L S)] in
theorem insert_sub_inj {K : Finset (PositiveRootVariables L S)} (u v : {u : PositiveRootVariables L S // u ∉ K})
    (h : insert u.1 K = insert v.1 K) : u = v := by
  have hu := Finset.mem_insert_self u.1 K
  rw [h, Finset.mem_insert] at hu
  rcases hu with hu | hu
  · exact Subtype.ext hu
  · exact absurd hu u.2

variable [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B]

theorem dRes_bForm_expand {k : ℕ} (j : FIx L s S β k) :
    dRes (bForm (B := B) L S ϖ j.1.2 j.2.2.1) = ∑ u : {u : PositiveRootVariables L S // u ∉ j.2.2.1},
      dMat (B := B) L s S ϖ k j (upperFormIndex L s S j u) •
        bForm L S ϖ (j.1.2 - Finsupp.single u.1 1) (insert u.1 j.2.2.1) := by
  funext M
  apply Subtype.ext
  refine MvPowerSeries.ext fun n => ?_
  rw [coeff_sum_form]
  by_cases hc0 : MvPowerSeries.coeff n ((dRes (bForm L S ϖ j.1.2 j.2.2.1) M :
      RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) : MvPowerSeries (PositiveRootVariables L S) B) = 0
  · rw [hc0]
    symm
    apply Finset.sum_eq_zero
    intro v _
    by_contra hne
    have h1 := left_ne_zero_of_mul hne
    have h2 := right_ne_zero_of_mul hne
    have hb := not_not.mp (mt (coeff_bForm_ne L S ϖ _ _ _ _) h2)
    rw [dMat_up, ← hb.1, ← hb.2] at h1
    exact h1 hc0
  · obtain ⟨u, hM, hn⟩ := exists_insert_of_deRham_coeff_ne_zero L S ϖ _ _ _ _ hc0
    rw [Finset.sum_eq_single u]
    · rw [dMat_up, hM, hn, coeff_bForm_self, mul_one]
    · intro v _ hv
      rw [coeff_bForm_ne L S ϖ _ _ _ _ ?_, mul_zero]
      rintro ⟨e, -⟩
      exact hv (insert_sub_inj L S v u (e.symm.trans hM.symm))
    · intro h; exact absurd (Finset.mem_univ _) h
end

end PhiModuleTheory.O.BasisFormCoefficients
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D

namespace DeRhamCokernelTorsion

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)
  {A : Type} [CommRing A] {B : Type} [CommRing B] [Algebra A B] [Algebra O B] (ϖ : A)
  [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] {β : Type}

omit [Fintype (PositiveRootVariables L S)] [Algebra O B] in
theorem dRes_lin {X : Type} (T : Finset X) (c : X → B)
    (ω : X → Finset (PositiveRootVariables L S) → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) :
    dRes (∑ x ∈ T, c x • ω x) = ∑ x ∈ T, c x • dRes (ω x) := by
  rw [dRes_eq_dF]
  simp only [dRes_eq_dF]
  funext K
  simp only [dF, Finset.sum_apply, Pi.smul_apply, map_sum, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.map_smul, mul_smul_comm]

variable [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B]

omit [Algebra O B] [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] in
theorem upperFormIndex_injective {k : ℕ} (j : FIx L s S β k) : Function.Injective (BasisFormCoefficients.upperFormIndex L s S j) :=
  fun a b e => BasisFormCoefficients.upperFormIndex_inj L s S j (Finset.mem_coe.2 (Finset.mem_univ a)) (Finset.mem_coe.2 (Finset.mem_univ b)) e

omit [Algebra O B] [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] in
theorem deRhamMatrix_of_not_mem_upperFormIndex (k : ℕ) (j : FIx L s S β k) (m : FIx L s S β (k + 1 + 1)) :
    ∀ l ∉ (Finset.univ : Finset {u : PositiveRootVariables L S // u ∉ j.2.2.1}).map ⟨BasisFormCoefficients.upperFormIndex L s S j, upperFormIndex_injective L s S j⟩,
      dMat (B := B) L s S ϖ k j l * dMat (B := B) L s S ϖ (k + 1) l m = 0 := by
  intro l hl
  by_contra hne
  obtain ⟨u, hu⟩ := BasisFormCoefficients.dMat_ne_up L s S ϖ j l (left_ne_zero_of_mul hne)
  exact hl (Finset.mem_map.2 ⟨u, Finset.mem_univ _, hu⟩)

omit [Algebra O B] in
theorem dMat_dMat (k : ℕ) (j : FIx L s S β k) (m : FIx L s S β (k + 1 + 1)) :
    pair ϖ (dMat (B := B) L s S ϖ k j) (fun l => dMat (B := B) L s S ϖ (k + 1) l m) = 0 := by
  classical
  have hsupp := deRhamMatrix_of_not_mem_upperFormIndex L s S ϖ (B := B) k j m
  unfold pair
  beta_reduce
  rw [nsum_eq_sum_of_support_subset _ hsupp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  by_cases hc : m.1.1 = j.1.1 ∧ m.2.1 = j.2.1
  · have key := congrArg (fun ω : Finset (PositiveRootVariables L S) → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S) =>
      MvPowerSeries.coeff m.1.2 ((ω m.2.2.1 : RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) :
        MvPowerSeries (PositiveRootVariables L S) B)) (dRes_dRes (bForm (B := B) L S ϖ j.1.2 j.2.2.1))
    rw [BasisFormCoefficients.dRes_bForm_expand L s S ϖ (k := k) j, dRes_lin, BasisFormCoefficients.coeff_sum_form, Pi.zero_apply,
      ZeroMemClass.coe_zero, map_zero] at key
    rw [← key]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    unfold dMat
    exact if_pos hc
  · refine Finset.sum_eq_zero fun u _ => ?_
    have : dMat (B := B) L s S ϖ (k + 1) (BasisFormCoefficients.upperFormIndex L s S j u) m = 0 := by
      unfold dMat
      exact if_neg hc
    rw [this, mul_zero]

end

end DeRhamCokernelTorsion
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O.BasisFormCoefficients
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)
  {A : Type} [CommRing A] {B : Type} [CommRing B] [Algebra A B] (ϖ : A)
  [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B]
  {β : Type}

theorem pair_dMat (R : L.IntegralMatrix₂ → Matrix β β B)
    (ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)))
    (k : ℕ) (γ : L.IntegralMatrix₂) (j' : FIx L s S β k) (l : FIx L s S β (k + 1)) :
    pair ϖ (fKer L s S ϖ R ch k γ j') (fun i => dMat L s S ϖ k i l) =
      pair ϖ (dMat L s S ϖ k j') (fun i => fKer L s S ϖ R ch (k + 1) γ i l) := by
  unfold pair
  rw [adicSum_eq_sum_of_support_image _ Finset.univ (lowerFormIndex L s S l) (lowerFormIndex_inj L s S l) ?hz1,
    adicSum_eq_sum_of_support_image _ Finset.univ (upperFormIndex L s S j') (upperFormIndex_inj L s S j') ?hz2]
  case hz1 =>
    intro i hi
    obtain ⟨u, hu⟩ := dMat_ne_dn L s S ϖ i l (right_ne_zero_of_mul hi)
    exact ⟨u, Finset.mem_univ _, hu⟩
  case hz2 =>
    intro i hi
    obtain ⟨u, hu⟩ := dMat_ne_up L s S ϖ j' i (left_ne_zero_of_mul hi)
    exact ⟨u, Finset.mem_univ _, hu⟩
  simp only [dMat_dn]
  by_cases hP : (ch γ l.1.1).1 = j'.1.1
  · have e1 : ∀ u, fKer L s S ϖ R ch k γ j' (lowerFormIndex L s S l u) = R γ l.2.1 j'.2.1 *
        MvPowerSeries.coeff (l.1.2 + Finsupp.single u.1 1)
          ((pbR (Ideal.span {algebraMap A B ϖ}) (ch γ l.1.1).2 (bForm L S ϖ j'.1.2 j'.2.2.1)
            (l.2.2.1.erase u.1) : RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) :
              MvPowerSeries (PositiveRootVariables L S) B) := fun u => by
      unfold fKer; exact if_pos hP
    have e2 : ∀ u, fKer L s S ϖ R ch (k + 1) γ (upperFormIndex L s S j' u) l = R γ l.2.1 j'.2.1 *
        MvPowerSeries.coeff l.1.2
          ((pbR (Ideal.span {algebraMap A B ϖ}) (ch γ l.1.1).2
            (bForm L S ϖ (j'.1.2 - Finsupp.single u.1 1) (insert u.1 j'.2.2.1))
            l.2.2.1 : RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) :
              MvPowerSeries (PositiveRootVariables L S) B) := fun u => by
      unfold fKer; exact if_pos hP
    simp only [e1, e2]
    have key := congrArg (fun ω : Finset (PositiveRootVariables L S) → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S) =>
      R γ l.2.1 j'.2.1 * MvPowerSeries.coeff l.1.2
        ((ω l.2.2.1 : RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) : MvPowerSeries (PositiveRootVariables L S) B))
      (dRes_pbR_comm (I := Ideal.span {algebraMap A B ϖ}) (ch γ l.1.1).2 (bForm L S ϖ j'.1.2 j'.2.2.1))
    rw [coeff_dRes, dRes_bForm_expand L s S ϖ j', formPullback_sum, coeff_sum_form, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_coe_sort l.2.2.1] at key
    convert key using 1
    · exact Finset.sum_congr rfl fun u _ => by ring
    · exact Finset.sum_congr rfl fun u _ => by ring
  · have e1 : ∀ u, fKer L s S ϖ R ch k γ j' (lowerFormIndex L s S l u) = 0 := fun u => by
      unfold fKer; exact if_neg hP
    have e2 : ∀ u, fKer L s S ϖ R ch (k + 1) γ (upperFormIndex L s S j' u) l = 0 := fun u => by
      unfold fKer; exact if_neg hP
    simp only [e1, e2, zero_mul, mul_zero, Finset.sum_const_zero]
end

end PhiModuleTheory.O.BasisFormCoefficients
end
end
section

namespace PhiModuleTheory.O

theorem deRham_hom : DeRhamDifferentialEquivariant := by
  intro F _ O _ L s S _ _ A _ ϖ 𝔪 B _ _ _ _ β _ _ R ch _ k
  exact ⟨fun j' => BasisFormCoefficients.dMat_null L s S ϖ k j',
    fun j' j h => BasisFormCoefficients.dMat_deg L s S ϖ k j' j h,
    fun δ j' l => BasisFormCoefficients.pair_dMat L s S ϖ R ch k δ.1 j' l⟩

end PhiModuleTheory.O
end
