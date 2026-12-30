import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.PoincareLemma
section

namespace PhiModuleTheory.O.BasisFormRows
open ChangeOfWeight.NullFamilyForms

section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {B : Type} [CommRing B]

def HasFinitelyManyExponents (θ : FormCoefficients ι B) : Prop := ∃ s : Finset (ι →₀ ℕ), ∀ K j, j ∉ s → θ K j = 0

open Classical in
noncomputable def basisCoeffForm (K : Finset ι) (l : ι →₀ ℕ) : FormCoefficients ι B :=
  fun K' j => if K' = K then (if j = l then 1 else 0) else 0

theorem HasFinitelyManyExponents.deRhamDifferential₃ {θ : FormCoefficients ι B} (h : HasFinitelyManyExponents θ) : HasFinitelyManyExponents (deRhamDifferential₂ θ) := by
  classical
  obtain ⟨s, hs⟩ := h
  refine ⟨s.biUnion fun j0 => Finset.univ.image fun i => j0 - Finsupp.single i 1, fun K j hj => ?_⟩
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hs _ _ ?_, mul_zero, mul_zero]
  intro hm
  apply hj
  rw [Finset.mem_biUnion]
  exact ⟨_, hm, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp⟩⟩

theorem HasFinitelyManyExponents.iE {θ : FormCoefficients ι B} (h : HasFinitelyManyExponents θ) : HasFinitelyManyExponents (iE θ) := by
  classical
  obtain ⟨s, hs⟩ := h
  refine ⟨s.biUnion fun j0 => Finset.univ.image fun i => j0 + Finsupp.single i 1, fun K j hj => ?_⟩
  refine Finset.sum_eq_zero fun l _ => ?_
  split_ifs with hl
  · rw [hs _ _ ?_, mul_zero]
    intro hm
    apply hj
    rw [Finset.mem_biUnion]
    refine ⟨_, hm, Finset.mem_image.mpr ⟨l, Finset.mem_univ _, ?_⟩⟩
    exact tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hl)
  · rfl

theorem HasFinitelyManyExponents.scale₃ {θ : FormCoefficients ι B} (h : HasFinitelyManyExponents θ) (g : ℕ → B) : HasFinitelyManyExponents (scale₃ g θ) := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, fun K j hj => by simp only [ChangeOfWeight.NullFamilyForms.scale₃]; rw [hs K j hj, mul_zero]⟩

theorem HasFinitelyManyExponents.hmt {θ : FormCoefficients ι B} (h : HasFinitelyManyExponents θ) (Q : ℕ → B) : HasFinitelyManyExponents (hmt Q θ) :=
  (h.scale₃ _).iE

theorem HasFinitelyManyExponents.rho {θ : FormCoefficients ι B} (h : HasFinitelyManyExponents θ) (ϖ : B) : HasFinitelyManyExponents (rho ϖ θ) :=
  h.scale₃ _

theorem hasFinitelyManyExponents_bC (K : Finset ι) (l : ι →₀ ℕ) : HasFinitelyManyExponents (basisCoeffForm (B := B) K l) := by
  classical
  refine ⟨{l}, fun K' j hj => ?_⟩
  have : j ≠ l := fun e => hj (by rw [e]; exact Finset.mem_singleton_self _)
  simp only [basisCoeffForm]
  split_ifs <;> simp_all

theorem dR_add_cForm (θ θ' : FormCoefficients ι B) : deRhamDifferential₂ (θ + θ') = deRhamDifferential₂ θ + deRhamDifferential₂ θ' := by
  funext K j
  simp only [ChangeOfWeight.NullFamilyForms.deRhamDifferential₂, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dR_smul_cForm (c : B) (θ : FormCoefficients ι B) : deRhamDifferential₂ (c • θ) = c • deRhamDifferential₂ θ := by
  funext K j
  simp only [ChangeOfWeight.NullFamilyForms.deRhamDifferential₂, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

noncomputable def exteriorDerivativeLinear : FormCoefficients ι B →ₗ[B] FormCoefficients ι B where
  toFun := ChangeOfWeight.NullFamilyForms.deRhamDifferential₂
  map_add' := dR_add_cForm
  map_smul' := dR_smul_cForm


theorem iE_add_cForm (θ θ' : FormCoefficients ι B) : iE (θ + θ') = iE θ + iE θ' := by
  funext K j
  simp only [ChangeOfWeight.NullFamilyForms.iE, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

theorem iE_smul_cForm (c : B) (θ : FormCoefficients ι B) : iE (c • θ) = c • iE θ := by
  funext K j
  simp only [ChangeOfWeight.NullFamilyForms.iE, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

noncomputable def homotopyLinearMap (Q : ℕ → B) : FormCoefficients ι B →ₗ[B] FormCoefficients ι B where
  toFun := hmt Q
  map_add' θ θ' := by
    unfold hmt
    rw [← iE_add_cForm]
    congr 1
    funext K j
    simp only [ChangeOfWeight.NullFamilyForms.scale₃, Pi.add_apply]
    ring
  map_smul' c θ := by
    unfold hmt
    rw [RingHom.id_apply, ← iE_smul_cForm]
    congr 1
    funext K j
    simp only [ChangeOfWeight.NullFamilyForms.scale₃, Pi.smul_apply, smul_eq_mul]
    ring

theorem homotopy_cartan_formula (Q : ℕ → B) (θ : FormCoefficients ι B) (K : Finset ι) (j : ι →₀ ℕ) :
    deRhamDifferential₂ (hmt Q θ) K j + hmt Q (deRhamDifferential₂ θ) K j = (wt K j : B) * Q (wt K j - 1) * θ K j := by
  have hc := congrFun (congrFun (cartan (scale₃ (fun w => Q (w - 1)) θ)) K) j
  unfold hmt
  rw [← dR_scl_comm]
  simpa only [Pi.add_apply, ChangeOfWeight.NullFamilyForms.scale₃, mul_assoc] using hc

theorem dR_apply_empty (θ : FormCoefficients ι B) (j : ι →₀ ℕ) : deRhamDifferential₂ θ ∅ j = 0 := by
  simp [ChangeOfWeight.NullFamilyForms.deRhamDifferential₂]

theorem expandC {k : ℕ} {η : FormCoefficients ι B} (hη : IsDeg k η) {s : Finset (ι →₀ ℕ)}
    (hs : ∀ K j, j ∉ s → η K j = 0) :
    η = ∑ x ∈ s ×ˢ (Finset.univ : Finset {K : Finset ι // K.card = k}), η x.2.1 x.1 • basisCoeffForm x.2.1 x.1 := by
  classical
  funext K' j'
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisCoeffForm]
  by_cases hK : K'.card = k
  · by_cases hj : j' ∈ s
    · rw [Finset.sum_eq_single (⟨j', ⟨K', hK⟩⟩ : (ι →₀ ℕ) × {K : Finset ι // K.card = k})]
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
  · rw [hη K' hK]
    symm
    refine Finset.sum_eq_zero fun x _ => ?_
    have : K' ≠ x.2.1 := fun e => hK (e ▸ x.2.2)
    simp [this]

theorem dR_eq_sum_dR_basC {k : ℕ} {η : FormCoefficients ι B} (hη : IsDeg k η) {s : Finset (ι →₀ ℕ)}
    (hs : ∀ K j, j ∉ s → η K j = 0) (K : Finset ι) (j : ι →₀ ℕ) :
    deRhamDifferential₂ η K j = ∑ x ∈ s ×ˢ (Finset.univ : Finset {K : Finset ι // K.card = k}),
      η x.2.1 x.1 * deRhamDifferential₂ (basisCoeffForm x.2.1 x.1) K j := by
  have h := congrArg (fun θ => exteriorDerivativeLinear (B := B) θ K j) (expandC hη hs)
  simp only [map_sum, map_smul] at h
  rw [Finset.sum_apply, Finset.sum_apply] at h
  exact h
end

end PhiModuleTheory.O.BasisFormRows
end
section

namespace PhiModuleTheory.O.PartialEulerHomotopy
open ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms Finset

section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {B : Type} [CommRing B] (P : ι → Prop) [DecidablePred P]

def partialFormWeight (K : Finset ι) (j : ι →₀ ℕ) : ℕ := (∑ i ∈ univ.filter P, j i) + (K.filter P).card

noncomputable def partialEulerContraction (ω : FormCoefficients ι B) : FormCoefficients ι B := fun K j =>
  ∑ l ∈ univ \ K, if P l ∧ 0 < j l then
    insertionSign₂ l (insert l K) * ω (insert l K) (j - Finsupp.single l 1) else 0

def scaleByPartialWeight (g : ℕ → B) (ω : FormCoefficients ι B) : FormCoefficients ι B := fun K j => g (partialFormWeight P K j) * ω K j

def rhoP (ϖ : B) (ω : FormCoefficients ι B) : FormCoefficients ι B := scaleByPartialWeight P (fun w => ϖ ^ w) ω

noncomputable def partialHomotopy (Q : ℕ → B) (ω : FormCoefficients ι B) : FormCoefficients ι B :=
  partialEulerContraction P (scaleByPartialWeight P (fun w => Q (w - 1)) ω)

theorem dR_partialEulerContraction_apply (ω : FormCoefficients ι B) (K : Finset ι) (j : ι →₀ ℕ) :
    deRhamDifferential₂ (partialEulerContraction P ω) K j = (∑ i ∈ K, if P i then ((j i : B) + 1) else 0) * ω K j +
      ∑ i ∈ K, ∑ l ∈ univ \ K, insertionSign₂ i K * (((j i : B) + 1) *
        (if P l ∧ 0 < j l then insertionSign₂ l (insert l (K.erase i)) *
          ω (insert l (K.erase i)) (j + Finsupp.single i 1 - Finsupp.single l 1) else 0)) := by
  unfold deRhamDifferential₂ partialEulerContraction
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [sdiff_erase_eq hi, Finset.sum_insert (by simp [hi])]
  have hsum : ∑ l ∈ univ \ K, (if P l ∧ 0 < (j + Finsupp.single i 1 : ι →₀ ℕ) l then
      insertionSign₂ l (insert l (K.erase i)) * ω (insert l (K.erase i))
        (j + Finsupp.single i 1 - Finsupp.single l 1) else (0 : B)) =
      ∑ l ∈ univ \ K, (if P l ∧ 0 < j l then
      insertionSign₂ l (insert l (K.erase i)) * ω (insert l (K.erase i))
        (j + Finsupp.single i 1 - Finsupp.single l 1) else 0) := by
    refine Finset.sum_congr rfl fun l hl => ?_
    have hli : i ≠ l := by
      rintro rfl
      simp [hi] at hl
    rw [add_single_apply_ne j hli]
  rw [hsum]
  by_cases hP : P i
  · rw [if_pos ⟨hP, by simp⟩, if_pos hP, Finset.insert_erase hi, add_tsub_cancel_right,
      mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    linear_combination ((j i : B) + 1) * ω K j * insertionSign₂_mul_self (A := B) i K
  · rw [if_neg (fun h => hP h.1), if_neg hP, zero_add, zero_mul, zero_add, Finset.mul_sum,
      Finset.mul_sum]

theorem partialEulerContraction_exteriorDerivative_eq (ω : FormCoefficients ι B) (K : Finset ι) (j : ι →₀ ℕ) :
    partialEulerContraction P (deRhamDifferential₂ ω) K j = (∑ l ∈ univ \ K, if P l then (j l : B) else 0) * ω K j +
      ∑ l ∈ univ \ K, ∑ i ∈ K, (if P l ∧ 0 < j l then insertionSign₂ l (insert l K) *
        (insertionSign₂ i (insert l K) * (((j i : B) + 1) *
          ω ((insert l K).erase i) (j - Finsupp.single l 1 + Finsupp.single i 1))) else 0) := by
  unfold deRhamDifferential₂ partialEulerContraction
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hlK : l ∉ K := (Finset.mem_sdiff.mp hl).2
  by_cases h : P l ∧ 0 < j l
  · simp only [if_pos h, if_pos h.1]
    rw [Finset.sum_insert hlK, Finset.erase_insert hlK,
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h.2)]
    have e : ((j - Finsupp.single l 1 : ι →₀ ℕ) l : B) + 1 = (j l : B) := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same, ← Nat.cast_succ]
      congr 1
      omega
    rw [e, mul_add, Finset.mul_sum]
    congr 1
    · linear_combination (j l : B) * ω K j * insertionSign₂_mul_self (A := B) l (insert l K)
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hli : l ≠ i := by
        rintro rfl
        exact hlK hi
      rw [sub_single_apply_ne j hli]
  · have h0 : (if P l then (j l : B) else 0) = 0 := by
      split_ifs with hp
      · have : j l = 0 := by
          by_contra hne
          exact h ⟨hp, Nat.pos_of_ne_zero hne⟩
        simp [this]
      · rfl
    simp only [if_neg h, h0, zero_mul, Finset.sum_const_zero, add_zero]

theorem cross_cancelP (ω : FormCoefficients ι B) (K : Finset ι) (j : ι →₀ ℕ) :
    (∑ i ∈ K, ∑ l ∈ univ \ K, insertionSign₂ i K * (((j i : B) + 1) *
        (if P l ∧ 0 < j l then insertionSign₂ l (insert l (K.erase i)) *
          ω (insert l (K.erase i)) (j + Finsupp.single i 1 - Finsupp.single l 1) else 0))) +
      (∑ l ∈ univ \ K, ∑ i ∈ K, (if P l ∧ 0 < j l then insertionSign₂ l (insert l K) *
        (insertionSign₂ i (insert l K) * (((j i : B) + 1) *
          ω ((insert l K).erase i) (j - Finsupp.single l 1 + Finsupp.single i 1))) else 0)) = 0 := by
  rw [Finset.sum_comm (s := K) (t := univ \ K), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun l hl => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hlK : l ∉ K := (Finset.mem_sdiff.mp hl).2
  have hil : i ≠ l := by
    rintro rfl
    exact hlK hi
  by_cases h : P l ∧ 0 < j l
  · simp only [if_pos h]
    rw [Finset.erase_insert_of_ne hil.symm, add_sub_single_comm j hil]
    linear_combination ((j i : B) + 1) *
      ω (insert l (K.erase i)) (j - Finsupp.single l 1 + Finsupp.single i 1) *
      insertionSign₂_swap_insert (A := B) hi hlK
  · simp only [if_neg h, mul_zero, add_zero]

theorem cartanP (ω : FormCoefficients ι B) (K : Finset ι) (j : ι →₀ ℕ) :
    deRhamDifferential₂ (partialEulerContraction P ω) K j + partialEulerContraction P (deRhamDifferential₂ ω) K j = (partialFormWeight P K j : B) * ω K j := by
  rw [dR_partialEulerContraction_apply, partialEulerContraction_exteriorDerivative_eq]
  have hc := cross_cancelP P ω K j
  have hs := Finset.sum_sdiff (f := fun i => if P i then (j i : B) else 0) (Finset.subset_univ K)
  have h1 : (∑ i ∈ K, if P i then ((j i : B) + 1) else 0) =
      (∑ i ∈ K, if P i then (j i : B) else 0) + ((K.filter P).card : B) := by
    rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hw : (∑ i ∈ K, if P i then ((j i : B) + 1) else 0) +
      (∑ l ∈ univ \ K, if P l then (j l : B) else 0) = (partialFormWeight P K j : B) := by
    unfold partialFormWeight
    rw [Nat.cast_add, Nat.cast_sum, Finset.sum_filter, h1]
    linear_combination hs
  linear_combination ω K j * hw + hc

theorem partialFormWeight_erase_add {K : Finset ι} {i : ι} (hi : i ∈ K) (j : ι →₀ ℕ) :
    partialFormWeight P (K.erase i) (j + Finsupp.single i 1) = partialFormWeight P K j := by
  unfold partialFormWeight
  rw [Finset.filter_erase]
  simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply, Finset.sum_ite_eq,
    Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hP : P i
  · have h1 := Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hi, hP⟩)
    have h2 : 0 < (K.filter P).card := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hP⟩⟩
    simp only [hP, if_true]
    omega
  · rw [Finset.erase_eq_of_notMem (fun h => hP (Finset.mem_filter.mp h).2)]
    simp [hP]

theorem partialFormWeight_insert_sub {K : Finset ι} {l : ι} (hl : l ∉ K) {j : ι →₀ ℕ} (h : 0 < j l) :
    partialFormWeight P (insert l K) (j - Finsupp.single l 1) = partialFormWeight P K j := by
  have := partialFormWeight_erase_add P (Finset.mem_insert_self l K) (j - Finsupp.single l 1)
  rwa [Finset.erase_insert hl, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h), eq_comm] at this

end

end PhiModuleTheory.O.PartialEulerHomotopy

namespace PhiModuleTheory.O.PartialEulerHomotopy
open ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms Finset

section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {B : Type} [CommRing B] (P : ι → Prop) [DecidablePred P]

theorem dR_sclP_comm (g : ℕ → B) (ω : FormCoefficients ι B) : deRhamDifferential₂ (scaleByPartialWeight P g ω) = scaleByPartialWeight P g (deRhamDifferential₂ ω) := by
  funext K j
  simp only [deRhamDifferential₂, scaleByPartialWeight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [partialFormWeight_erase_add P hi]
  ring

theorem partialEulerContraction_sclP (g : ℕ → B) (ω : FormCoefficients ι B) : partialEulerContraction P (scaleByPartialWeight P g ω) = scaleByPartialWeight P g (partialEulerContraction P ω) := by
  funext K j
  simp only [partialEulerContraction, scaleByPartialWeight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  split_ifs with h
  · rw [partialFormWeight_insert_sub P (Finset.mem_sdiff.mp hl).2 h.2]
    ring
  · simp

theorem partialHomotopy_cartan (Q : ℕ → B) (θ : FormCoefficients ι B) (K : Finset ι) (j : ι →₀ ℕ) :
    deRhamDifferential₂ (partialHomotopy P Q θ) K j + partialHomotopy P Q (deRhamDifferential₂ θ) K j = (partialFormWeight P K j : B) * Q (partialFormWeight P K j - 1) * θ K j := by
  have hc := cartanP P (scaleByPartialWeight P (fun w => Q (w - 1)) θ) K j
  unfold partialHomotopy
  rw [← dR_sclP_comm]
  simpa only [scaleByPartialWeight, mul_assoc] using hc

theorem cartan_partialHomotopy_dR_add_dR_of_weight_pos {Q : ℕ → B} {ϖ pc : B} (hQ : ∀ m : ℕ, ((m : B) + 1) * Q m = ϖ ^ (m + 1) * pc)
    (θ : FormCoefficients ι B) (K : Finset ι) (j : ι →₀ ℕ) (h : 0 < partialFormWeight P K j) :
    partialHomotopy P Q (deRhamDifferential₂ θ) K j + deRhamDifferential₂ (partialHomotopy P Q θ) K j = pc * rhoP P ϖ θ K j := by
  rw [add_comm, partialHomotopy_cartan]
  obtain ⟨m, hm⟩ : ∃ m, partialFormWeight P K j = m + 1 := ⟨partialFormWeight P K j - 1, by omega⟩
  simp only [rhoP, scaleByPartialWeight]
  rw [hm, Nat.add_sub_cancel]
  push_cast
  linear_combination θ K j * hQ m

theorem partialEulerContraction_add (θ θ' : FormCoefficients ι B) : partialEulerContraction P (θ + θ') = partialEulerContraction P θ + partialEulerContraction P θ' := by
  funext K j
  simp only [partialEulerContraction, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

theorem partialEulerContraction_smul (c : B) (θ : FormCoefficients ι B) : partialEulerContraction P (c • θ) = c • partialEulerContraction P θ := by
  funext K j
  simp only [partialEulerContraction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

noncomputable def partialHomotopyLinear (Q : ℕ → B) : FormCoefficients ι B →ₗ[B] FormCoefficients ι B where
  toFun := partialHomotopy P Q
  map_add' θ θ' := by
    unfold partialHomotopy
    rw [← partialEulerContraction_add]
    congr 1
    funext K j
    simp only [scaleByPartialWeight, Pi.add_apply]
    ring
  map_smul' c θ := by
    unfold partialHomotopy
    rw [RingHom.id_apply, ← partialEulerContraction_smul]
    congr 1
    funext K j
    simp only [scaleByPartialWeight, Pi.smul_apply, smul_eq_mul]
    ring

def AgreeOnPartialComponents (θ θ' : FormCoefficients ι B) : Prop := ∀ K : Finset ι, (∀ v ∈ K, P v) → θ K = θ' K

theorem agreeOnPartial_exteriorDerivative {θ θ' : FormCoefficients ι B} (h : AgreeOnPartialComponents P θ θ') : AgreeOnPartialComponents P (deRhamDifferential₂ θ) (deRhamDifferential₂ θ') := by
  intro K hK
  funext j
  simp only [ChangeOfWeight.NullFamilyForms.deRhamDifferential₂]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h (K.erase i) fun v hv => hK v (Finset.mem_of_mem_erase hv)]

theorem agreeOnPartial_partialEulerContraction {θ θ' : FormCoefficients ι B} (h : AgreeOnPartialComponents P θ θ') : AgreeOnPartialComponents P (partialEulerContraction P θ) (partialEulerContraction P θ') := by
  intro K hK
  funext j
  simp only [partialEulerContraction]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with hl
  · rw [h (insert l K) fun v hv => ?_]
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hl.1
    · exact hK v hv
  · rfl

theorem agreeOnPartialComponents_sclP {θ θ' : FormCoefficients ι B} (h : AgreeOnPartialComponents P θ θ') (g : ℕ → B) :
    AgreeOnPartialComponents P (scaleByPartialWeight P g θ) (scaleByPartialWeight P g θ') := by
  intro K hK
  funext j
  simp only [scaleByPartialWeight, h K hK]

theorem agreeOnPartial_partialHomotopy {θ θ' : FormCoefficients ι B} (h : AgreeOnPartialComponents P θ θ') (Q : ℕ → B) :
    AgreeOnPartialComponents P (partialHomotopy P Q θ) (partialHomotopy P Q θ') :=
  agreeOnPartial_partialEulerContraction P (agreeOnPartialComponents_sclP P h _)

theorem isRestrictedForm_partialEulerContraction {I : Ideal B} {ω : FormCoefficients ι B} (h : IsResF I ω) : IsResF I (partialEulerContraction P ω) := by
  intro K
  unfold partialEulerContraction
  refine isNull_sum _ fun l _ => isNull_of_unshift (h (insert l K)) l fun k j hj => ?_
  split_ifs at hj with h1
  · exact ⟨h1.2, fun h2 => hj (Ideal.mul_mem_left _ _ h2)⟩
  · exact absurd (Submodule.zero_mem _) hj

theorem isResF_sclP_of_isResF {I : Ideal B} {ω : FormCoefficients ι B} (h : IsResF I ω) (g : ℕ → B) :
    IsResF I (scaleByPartialWeight P g ω) :=
  fun K => (h K).mono fun _ _ hj => Ideal.mul_mem_left _ _ hj

theorem isResF_partialHomotopy {I : Ideal B} {ω : FormCoefficients ι B} (h : IsResF I ω) (Q : ℕ → B) :
    IsResF I (partialHomotopy P Q ω) :=
  isRestrictedForm_partialEulerContraction P (isResF_sclP_of_isResF P h _)

theorem isRestrictedForm_partialRescaling {I : Ideal B} {ω : FormCoefficients ι B} (h : IsResF I ω) (ϖ : B) :
    IsResF I (rhoP P ϖ ω) :=
  isResF_sclP_of_isResF P h _

end

end PhiModuleTheory.O.PartialEulerHomotopy
end
