import Gln.Reciprocity.RegularWeight.Families.Classicality.ChangeOfCoefficients
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.TriangularModMaximalIdeal
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.UnipotentRadical
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.LocalDatum
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.TranslationRepresentation
section

open NumberField IsDedekindDomain Module
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (cP)
open scoped Classical

noncomputable section
namespace PhiModuleTheory
namespace HalfPlacesProductBasis

variable {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E]

theorem finrank_prod (LA : Classicality.LocalDataAtPrime l O E) (S : Set LA.V) :
    finrank ℚ_[l] (∀ v : S, LA.K v) = ∑ v : S, LA.d v := by
  rw [(LocalCoordinateSurjectivity.coordE LA S).finrank_eq, Module.finrank_pi_fintype]
  simp

theorem le_of_surj (LA : Classicality.LocalDataAtPrime l O E) (S : Set LA.V) {n : ℕ}
    (φ : (Fin n → ℚ_[l]) →ₗ[ℚ_[l]] (∀ v : S, LA.K v)) (h : Function.Surjective φ) :
    ∑ v : S, LA.d v ≤ n := by
  rw [← finrank_prod LA S, ← finrank_top ℚ_[l], ← LinearMap.range_eq_top.2 h]
  exact (LinearMap.finrank_range_le φ).trans (by simp)

theorem sum_split (LA : Classicality.LocalDataAtPrime l O E) (S : Set LA.V) :
    ∑ v : S, LA.d v + ∑ v : (Sᶜ : Set LA.V), LA.d v = ∑ v, LA.d v :=
  Fintype.sum_subtype_add_sum_subtype (· ∈ S) LA.d

theorem split_eq (LA : Classicality.LocalDataAtPrime l O E) (S : Set LA.V) {n : ℕ} (h1 : ∑ v : S, LA.d v ≤ n)
    (h2 : ∑ v : (Sᶜ : Set LA.V), LA.d v ≤ n) (h3 : 2 * n ≤ ∑ v, LA.d v) : ∑ v : S, LA.d v = n := by
  have := sum_split LA S
  omega

theorem realSubfield_tensor_padic_eq_prod_halfPlaces : Classicality.T.TensorEqProdCompletions := by
  intro l _ L _ _ O E _ _ _ _ LA pa κa hA S hS
  obtain ⟨b, hbs, hbu⟩ := FixedSubfieldRank.exists_basis L
  have hb : ∀ x : L, star x = x → ∃ q : Fin (Fintype.card (AutomorphicRepresentationsGL.CP L)) → ℚ, x = ∑ i, (q i : L) * b i := by
    intro x hx
    obtain ⟨c, hc, -⟩ := hbu x hx
    exact ⟨c, by rw [hc]; simp only [Algebra.smul_def, eq_ratCast]⟩
  have hint := hA.int
  have hinj := hA.inj
  have hmem : ∀ w : Pl L, (l : 𝓞 L) ∈ w.asIdeal → ∃ v, w = pa v := fun w hw => (hA.mem w).1 hw
  have hsep1 : ∀ u u' : S, cP (pa u) ≠ pa u' := fun u u' h => ((hS u u' h.symm).1 u.2) u'.2
  have hsep2 : ∀ u u' : (Sᶜ : Set LA.V), cP (pa u) ≠ pa u' :=
    fun u u' h => u.2 ((hS u u' h.symm).2 u'.2)
  have s1 := LocalCoordinateSurjectivity.surj LA pa κa hint S b hinj hsep1 hb
  have s2 := LocalCoordinateSurjectivity.surj LA pa κa hint Sᶜ b hinj hsep2 hb
  have d1 := le_of_surj LA S _ s1
  have d2 := le_of_surj LA Sᶜ _ s2
  have d3 := ReductionKernelRankBound.finrank_le LA pa κa hint hmem
  rw [FixedSubfieldRank.finrank_eq] at d3
  have d5 := split_eq LA S d1 (by convert d2) d3
  have : ∀ v, FiniteDimensional ℚ_[l] (LA.K v) := fun v => Module.Finite.of_basis (LA.bs v)
  have heq : finrank ℚ_[l] (Fin (Fintype.card (AutomorphicRepresentationsGL.CP L)) → ℚ_[l]) = finrank ℚ_[l] (∀ v : S, LA.K v) := by
    rw [finrank_prod, Module.finrank_fin_fun, d5]
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).2 s1
  refine ⟨b, hbs, hbu, fun y => ?_⟩
  obtain ⟨c, hc⟩ := s1 y
  refine ⟨c, ?_, fun c' hc' => inj ?_⟩
  · rw [← hc, LocalCoordinateSurjectivity.localProductCombination_apply]; rfl
  · rw [LocalCoordinateSurjectivity.localProductCombination_apply, hc]; exact hc'.symm

end HalfPlacesProductBasis
end PhiModuleTheory

namespace Classicality

theorem halfPlaces_product_decomposition : T.TensorEqProdCompletions := PhiModuleTheory.HalfPlacesProductBasis.realSubfield_tensor_padic_eq_prod_halfPlaces

end Classicality
end
end
section

open NumberField IsDedekindDomain WeilDeligneTheory.F AutomorphyLiftingStatement PhiModuleTheory.PadicCompletionRank PhiModuleTheory.ConjugatePlaceRepresentative
open scoped Classical

noncomputable section
namespace PhiModuleTheory
namespace HalfPlacesLocalDatum
variable {l : ℕ} [Fact l.Prime] {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L]

abbrev PlacesAbovePrime (l : ℕ) [Fact l.Prime] (L : CharactersWithLocalConditions.Fld) [NumberField L] : Finset (AdelicSymplecticBasics.Pl L) := PlacesOverHom (algebraMap ℚ L) (ratPlaceAt l)

omit [IsCMField L] in
lemma natCast_mem_placesAbovePrime (v : PlacesAbovePrime l L) : (l : 𝓞 L) ∈ v.1.asIdeal := LocalDegreeSum.mem_T.1 v.2

def placeUniformizer (w : AdelicSymplecticBasics.Pl L) : (FinitePlaceCompletion w)ˣ := (ex_pi w).choose

omit [IsCMField L] in
lemma od_placeUniformizer (w : AdelicSymplecticBasics.Pl L) : od (placeUniformizer w) = 1 := (ex_pi w).choose_spec

variable (E : LocalLiftingRing.Cf l) [Algebra (LocalLiftingRing.OE E) E] (hc : ∀ o : LocalLiftingRing.OE E, ((algebraMap (LocalLiftingRing.OE E) E o : E) : Ql l) = o)
  (hE : ∀ (σ : L →+* Ql l) x, σ x ∈ E) (w₀ : AdelicSymplecticBasics.Pl L)

def AllPlacesDatum : Classicality.LocalDataAtPrime l (LocalLiftingRing.OE E) E :=
  LocalDatumConstruction.mkLoc E hc hE (V := PlacesAbovePrime l L) Subtype.val natCast_mem_placesAbovePrime (fun v => conjCompatibleUniformizer placeUniformizer w₀ v.1) (fun v => od_uniW_eq_one placeUniformizer od_placeUniformizer w₀ v.1)

def ChosenHalfPlaces : Set (PlacesAbovePrime l L) := {v | representativePlace w₀ v.1 = v.1}

def HalfPlacesDatum : Classicality.LocalDataAtPrime l (LocalLiftingRing.OE E) E :=
  LocalDatumConstruction.mkLoc E hc hE (V := ChosenHalfPlaces w₀) (fun v => v.1.1) (fun v => natCast_mem_placesAbovePrime v.1) (fun v => conjCompatibleUniformizer placeUniformizer w₀ v.1.1)
    (fun v => od_uniW_eq_one placeUniformizer od_placeUniformizer w₀ v.1.1)

variable (hs : ∀ w ∈ UnitaryTraceFormula.ovP L l, UnitaryLift.cP w ≠ w)
include hs

lemma allPlacesDatum_isLocalization : Classicality.IsLocA (AllPlacesDatum E hc hE w₀) Subtype.val (fun _ => RingEquiv.refl _) where
  inj := Subtype.val_injective
  mem w := ⟨fun hw => ⟨⟨w, LocalDegreeSum.mem_T.2 hw⟩, rfl⟩, fun ⟨v, hv⟩ => hv ▸ natCast_mem_placesAbovePrime v⟩
  spl v := hs v.1 (natCast_mem_placesAbovePrime v)
  int _ _ := Valuation.mem_valuationSubring_iff _ _
  cj v v' h := conjCompatibleUniformizer_conjugatePlace placeUniformizer w₀ v.1 v'.1 (hs v.1 (natCast_mem_placesAbovePrime v)) h

omit [Algebra (LocalLiftingRing.OE E) E] in
lemma sh_cond (v v' : PlacesAbovePrime l L) (e : v'.1 = UnitaryLift.cP v.1) : (v ∈ ChosenHalfPlaces w₀ ↔ v' ∉ ChosenHalfPlaces w₀) := by
  have hv := hs v.1 (natCast_mem_placesAbovePrime v)
  simp only [ChosenHalfPlaces, Set.mem_ofPred_eq, e, representativePlace_conjugatePlace]
  rcases rep_mem w₀ v.1 with h | h
  · rw [h]; exact ⟨fun _ e' => hv e'.symm, fun _ => rfl⟩
  · rw [h]; exact ⟨fun e' => absurd e' hv, fun h' => absurd rfl h'⟩

theorem halfPlacesDatum_isLocalization (hB : Classicality.T.TensorEqProdCompletions) : Classicality.IsLoc (HalfPlacesDatum E hc hE w₀) (fun v => v.1.1) (fun _ => RingEquiv.refl _) where
  inj a b e := Subtype.ext (Subtype.ext e)
  mem w := by
    constructor
    · intro hw
      have hr : (l : 𝓞 L) ∈ (representativePlace w₀ w).asIdeal := by
        rcases rep_mem w₀ w with h | h
        · rw [h]; exact hw
        · rw [h]; exact ConjugatePlaceRank.natCast_mem_conjugatePlace hw
      refine ⟨⟨⟨representativePlace w₀ w, LocalDegreeSum.mem_T.2 hr⟩, rep_rep w₀ w⟩, ?_⟩
      rcases rep_mem w₀ w with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by show w = UnitaryLift.cP (representativePlace w₀ w); rw [h, UnitaryLift.conjPlace_conjPlace₆])
    · rintro ⟨v, hv | hv⟩
      · rw [hv]; exact natCast_mem_placesAbovePrime v.1
      · rw [hv]; exact ConjugatePlaceRank.natCast_mem_conjugatePlace (natCast_mem_placesAbovePrime v.1)
  sep v v' e := by
    have h1 : representativePlace w₀ v'.1.1 = v'.1.1 := v'.2
    have h2 : representativePlace w₀ v.1.1 = v.1.1 := v.2
    rw [← e, representativePlace_conjugatePlace, h2] at h1
    exact hs v.1.1 (natCast_mem_placesAbovePrime v.1) h1.symm
  int _ _ := Valuation.mem_valuationSubring_iff _ _
  bas := by
    obtain ⟨b, h1, h2, h3⟩ := hB l L (LocalLiftingRing.OE E) E (AllPlacesDatum E hc hE w₀) Subtype.val (fun _ => RingEquiv.refl _)
      (allPlacesDatum_isLocalization E hc hE w₀ hs) (ChosenHalfPlaces w₀) fun v v' e => sh_cond w₀ hs v v' e
    exact ⟨b, h1, h2, h3⟩

end HalfPlacesLocalDatum
end PhiModuleTheory
end
end
section

open NumberField IsDedekindDomain WeilDeligneTheory.F AutomorphyLiftingStatement PhiModuleTheory.PadicCompletionRank PhiModuleTheory.ConjugatePlaceRepresentative PhiModuleTheory.HalfPlacesLocalDatum
open scoped Classical

noncomputable section
namespace PhiModuleTheory
namespace ConjugatePlacesDegreeSum
variable {l : ℕ} [Fact l.Prime] {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] (w₀ : AdelicSymplecticBasics.Pl L)
  (hs : ∀ w ∈ UnitaryTraceFormula.ovP L l, UnitaryLift.cP w ≠ w)
include hs

def conjHalfPlacesEquiv : ChosenHalfPlaces (l := l) w₀ ≃ {v : PlacesAbovePrime l L // v ∉ ChosenHalfPlaces w₀} where
  toFun v := ⟨⟨UnitaryLift.cP v.1.1, LocalDegreeSum.mem_T.2 (ConjugatePlaceRank.natCast_mem_conjugatePlace (natCast_mem_placesAbovePrime v.1))⟩,
    (sh_cond w₀ hs v.1 _ rfl).1 v.2⟩
  invFun v := ⟨⟨UnitaryLift.cP v.1.1, LocalDegreeSum.mem_T.2 (ConjugatePlaceRank.natCast_mem_conjugatePlace (natCast_mem_placesAbovePrime v.1))⟩,
    by_contra fun h => v.2 ((sh_cond w₀ hs v.1 _ rfl).2 h)⟩
  left_inv _ := Subtype.ext (Subtype.ext (UnitaryLift.conjPlace_conjPlace₆ _))
  right_inv _ := Subtype.ext (Subtype.ext (UnitaryLift.conjPlace_conjPlace₆ _))

lemma card_S0 : Fintype.card (PlacesAbovePrime l L) = 2 * Fintype.card (ChosenHalfPlaces (l := l) w₀) := by
  have h1 : Fintype.card (ChosenHalfPlaces (l := l) w₀) = Fintype.card {v : PlacesAbovePrime l L // v ∉ ChosenHalfPlaces w₀} :=
    Fintype.card_congr (conjHalfPlacesEquiv w₀ hs)
  have h2 := Fintype.card_subtype_compl (fun v : PlacesAbovePrime l L => v ∈ ChosenHalfPlaces w₀)
  have h3 : Fintype.card {v : PlacesAbovePrime l L // v ∈ ChosenHalfPlaces w₀} = Fintype.card (ChosenHalfPlaces (l := l) w₀) := rfl
  have h4 := Fintype.card_subtype_le (fun v : PlacesAbovePrime l L => v ∈ ChosenHalfPlaces w₀)
  omega

omit hs [IsCMField L] in
lemma ncard_placesAbovePrime_eq_card : (UnitaryTraceFormula.ovP L l).ncard = Fintype.card (PlacesAbovePrime l L) := by
  have e : UnitaryTraceFormula.ovP L l = ↑(PlacesAbovePrime l L) := Set.ext fun w => LocalDegreeSum.mem_T.symm
  rw [e, Set.ncard_coe_finset, Fintype.card_coe]

omit hs in
def localDegreeAbovePrime (u : PlacesAbovePrime l L) : ℕ := letI := completionPadicAlgebra (natCast_mem_placesAbovePrime u); Module.finrank ℚ_[l] (FinitePlaceCompletion u.1)

omit hs [IsCMField L] in
lemma sum_localDegreeAbovePrime_eq_finrank : ∑ u : PlacesAbovePrime l L, localDegreeAbovePrime u = Module.finrank ℚ L := LocalDegreeSum.sum_rank

lemma sum_d : ∑ v : ChosenHalfPlaces (l := l) w₀, localDegreeAbovePrime v.1 = Fintype.card (AutomorphicRepresentationsGL.CP L) := by
  have h1 := sum_localDegreeAbovePrime_eq_finrank (l := l) (L := L)
  rw [← Fintype.sum_subtype_add_sum_subtype (fun v : PlacesAbovePrime l L => v ∈ ChosenHalfPlaces w₀)] at h1
  have h2 : ∑ v : {v : PlacesAbovePrime l L // v ∉ ChosenHalfPlaces w₀}, localDegreeAbovePrime v.1 = ∑ v : ChosenHalfPlaces (l := l) w₀, localDegreeAbovePrime v.1 :=
    Fintype.sum_equiv (conjHalfPlacesEquiv w₀ hs).symm _ _ fun v => ConjugatePlaceRank.finrank_conjugatePlace (natCast_mem_placesAbovePrime v.1)
  have h3 : ∑ v : {v : PlacesAbovePrime l L // v ∈ ChosenHalfPlaces w₀}, localDegreeAbovePrime v.1 = ∑ v : ChosenHalfPlaces (l := l) w₀, localDegreeAbovePrime v.1 := rfl
  have h4 := IsTotallyComplex.finrank (K := L)
  have h5 : InfinitePlace.nrComplexPlaces L = Fintype.card (AutomorphicRepresentationsGL.CP L) := by
    rw [InfinitePlace.nrComplexPlaces, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
  omega

end ConjugatePlacesDegreeSum
end PhiModuleTheory
end
end
section

open NumberField IsDedekindDomain WeilDeligneTheory.F AutomorphyLiftingStatement PhiModuleTheory.PadicCompletionRank PhiModuleTheory.ConjugatePlaceRepresentative PhiModuleTheory.HalfPlacesLocalDatum
open scoped Classical

noncomputable section
namespace PhiModuleTheory
namespace DoubledDatumEmbeddings
variable {l : ℕ} [Fact l.Prime] {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L]
  (E : LocalLiftingRing.Cf l) [Algebra (LocalLiftingRing.OE E) E] (hc : ∀ o : LocalLiftingRing.OE E, ((algebraMap (LocalLiftingRing.OE E) E o : E) : Ql l) = o)
  (hE : ∀ (σ : L →+* Ql l) x, σ x ∈ E) (w₀ : AdelicSymplecticBasics.Pl L)

def doubledDatumEmbedding (p : (HalfPlacesDatum E hc hE w₀).Emb × Bool) : L →+* Ql l :=
  ((E.val : E →+* Ql l).comp (((HalfPlacesDatum E hc hE w₀).τ p.1 : (HalfPlacesDatum E hc hE w₀).K ((HalfPlacesDatum E hc hE w₀).pl p.1) →+* E).comp
    ((RingEquiv.refl _ : (HalfPlacesDatum E hc hE w₀).K ((HalfPlacesDatum E hc hE w₀).pl p.1) ≃+* AdelicSymplecticBasics.Fv L ((HalfPlacesDatum E hc hE w₀).pl p.1).1.1).symm.toRingHom.comp
      (algebraMap L (AdelicSymplecticBasics.Fv L ((HalfPlacesDatum E hc hE w₀).pl p.1).1.1))))).comp
    (if p.2 then starRingEnd L else RingHom.id L)

lemma doubledDatumEmbedding_false (e : (HalfPlacesDatum E hc hE w₀).Emb) (x : L) : doubledDatumEmbedding E hc hE w₀ (e, false) x =
    ((HalfPlacesDatum E hc hE w₀).τ e ((RingEquiv.refl _ : (HalfPlacesDatum E hc hE w₀).K ((HalfPlacesDatum E hc hE w₀).pl e) ≃+*
      AdelicSymplecticBasics.Fv L ((HalfPlacesDatum E hc hE w₀).pl e).1.1).symm (algebraMap L (AdelicSymplecticBasics.Fv L ((HalfPlacesDatum E hc hE w₀).pl e).1.1) x)) : Ql l) :=
  rfl

lemma doubledDatumEmbedding_true (e : (HalfPlacesDatum E hc hE w₀).Emb) (x : L) : doubledDatumEmbedding E hc hE w₀ (e, true) x = doubledDatumEmbedding E hc hE w₀ (e, false) (star x) :=
  rfl

lemma doubledDatumEmbedding_true_star (e : (HalfPlacesDatum E hc hE w₀).Emb) (x : L) :
    doubledDatumEmbedding E hc hE w₀ (e, true) (star x) = doubledDatumEmbedding E hc hE w₀ (e, false) x := by
  rw [doubledDatumEmbedding_true, star_star]

variable (hs : ∀ w ∈ UnitaryTraceFormula.ovP L l, UnitaryLift.cP w ≠ w)
include hs

omit [Algebra (LocalLiftingRing.OE E) E] in
lemma chosenHalfPlaces_not_conjugate (v v' : ChosenHalfPlaces (l := l) w₀) : v.1.1 ≠ UnitaryLift.cP v'.1.1 := by
  intro e
  have h1 : representativePlace w₀ v'.1.1 = v'.1.1 := v'.2
  have h2 : representativePlace w₀ v.1.1 = v.1.1 := v.2
  rw [e, representativePlace_conjugatePlace, h1] at h2
  exact hs v'.1.1 (natCast_mem_placesAbovePrime v'.1) h2.symm

lemma doubledDatumEmbedding_injective : Function.Injective (doubledDatumEmbedding E hc hE w₀) := by
  rintro ⟨⟨v, τ⟩, b⟩ ⟨⟨v', τ'⟩, b'⟩ e
  have e' : ∀ x, doubledDatumEmbedding E hc hE w₀ (⟨v, τ⟩, b) x = doubledDatumEmbedding E hc hE w₀ (⟨v', τ'⟩, b') x := fun x => RingHom.congr_fun e x
  let _ := completionPadicAlgebra (natCast_mem_placesAbovePrime v.1)
  let _ := completionPadicAlgebra (natCast_mem_placesAbovePrime v'.1)
  have same : (∀ x : L, (E.val.comp τ) (algebraMap L (FinitePlaceCompletion v.1.1) x) = (E.val.comp τ') (algebraMap L (FinitePlaceCompletion v'.1.1) x)) →
      (⟨⟨v, τ⟩, b⟩ : (HalfPlacesDatum E hc hE w₀).Emb × Bool) = ⟨⟨v', τ'⟩, b⟩ := fun hx => by
    have hv : v = v' := Subtype.ext (Subtype.ext (ConjugatePlaceRank.place_eq_of_embedding (natCast_mem_placesAbovePrime v.1) (natCast_mem_placesAbovePrime v'.1) _ _ hx))
    subst hv
    have := CompletionNormExtension.ext_L (natCast_mem_placesAbovePrime v.1) τ τ' fun x => Subtype.ext (hx x)
    subst this
    rfl
  cases b <;> cases b'
  · exact same e'
  · exact absurd (ConjugatePlaceRank.place_star (natCast_mem_placesAbovePrime v.1) (natCast_mem_placesAbovePrime v'.1) (E.val.comp τ) (E.val.comp τ') e') (chosenHalfPlaces_not_conjugate w₀ hs v v')
  · exact absurd (ConjugatePlaceRank.place_star (natCast_mem_placesAbovePrime v'.1) (natCast_mem_placesAbovePrime v.1) (E.val.comp τ') (E.val.comp τ) fun x => (e' x).symm)
      (chosenHalfPlaces_not_conjugate w₀ hs v' v)
  · refine same fun x => ?_
    exact (doubledDatumEmbedding_true_star E hc hE w₀ ⟨v, τ⟩ x).symm.trans ((e' (star x)).trans (doubledDatumEmbedding_true_star E hc hE w₀ ⟨v', τ'⟩ x))

lemma card_Emb : Fintype.card (HalfPlacesDatum E hc hE w₀).Emb = Fintype.card (AutomorphicRepresentationsGL.CP L) := by
  rw [← ConjugatePlacesDegreeSum.sum_d w₀ hs, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := (HalfPlacesDatum E hc hE w₀).pl) (t := Finset.univ) fun _ _ => Finset.mem_univ _]
  exact Finset.sum_congr rfl fun v _ => LocalDatumConstruction.mk_card E hc hE _ _ _ _ v

lemma card_eq : Fintype.card ((HalfPlacesDatum E hc hE w₀).Emb × Bool) = Fintype.card (L →+* Ql l) := by
  rw [Fintype.card_prod, Fintype.card_bool, card_Emb E hc hE w₀ hs]
  have h1 := NumberField.Embeddings.card L (Ql l)
  have h2 := IsTotallyComplex.finrank (K := L)
  have h3 : InfinitePlace.nrComplexPlaces L = Fintype.card (AutomorphicRepresentationsGL.CP L) := by
    rw [InfinitePlace.nrComplexPlaces, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
  have h4 : Fintype.card (L →+* Ql l) = Nat.card (L →+* Ql l) := Fintype.card_eq_nat_card
  rw [h4, ← Fintype.card_eq_nat_card, h1]
  omega

def doubledDatumEmbeddingEquiv : (HalfPlacesDatum E hc hE w₀).dbl.Emb ≃ (L →+* Ql l) :=
  Equiv.ofBijective (doubledDatumEmbedding E hc hE w₀)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨doubledDatumEmbedding_injective E hc hE w₀ hs, card_eq E hc hE w₀ hs⟩)

end DoubledDatumEmbeddings
end PhiModuleTheory
end
end
section

open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement PhiModuleTheory.ConjugatePlaceRepresentative PhiModuleTheory.HalfPlacesLocalDatum PhiModuleTheory.DoubledDatumEmbeddings
open scoped Classical

namespace Classicality

theorem exists_localDatum_of_halfPlaces_decomposition (hB : T.TensorEqProdCompletions) : T.LocEx := by
  intro l _ L _ _ w₀ hw₀ hs E _ _ hc hz fd hE
  have hd := PhiModuleTheory.CoefficientIntegersDVR.isDiscreteValuationRing_coeffIntegers₂ E fd
  refine ⟨hd, IsDiscreteValuationRing.exists_irreducible _, fun ϖ hϖ => PhiModuleTheory.CoefficientIntegersDVR.coeffIntegers_admissible_of_irreducible E hc hz fd ϖ hϖ,
    HalfPlacesDatum E hc hE w₀, fun v => v.1.1, fun _ => RingEquiv.refl _, ⟨⟨w₀, PhiModuleTheory.LocalDegreeSum.mem_T.2 hw₀⟩, rep_self w₀⟩,
    doubledDatumEmbeddingEquiv E hc hE w₀ hs, halfPlacesDatum_isLocalization E hc hE w₀ hs hB, rfl, ?_, ?_, fun v x => map_ratCast (PhiModuleTheory.PadicCompletionRank.padicToCompletion₂ (natCast_mem_placesAbovePrime v.1)) x,
    fun _ => rfl, fun e x => ⟨rfl, rfl⟩, fun v => PhiModuleTheory.LocalDatumConstruction.mk_card E hc hE _ _ _ _ v⟩
  · rw [PhiModuleTheory.ConjugatePlacesDegreeSum.ncard_placesAbovePrime_eq_card, PhiModuleTheory.ConjugatePlacesDegreeSum.card_S0 w₀ hs]
    rfl
  · exact PhiModuleTheory.ConjugatePlacesDegreeSum.sum_d w₀ hs

end Classicality
end
section

namespace Classicality
theorem locEx_holds : T.LocEx := exists_localDatum_of_halfPlaces_decomposition halfPlaces_product_decomposition
end Classicality
end
