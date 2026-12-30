import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.FullSymmetricFunctions
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SphericalRelations.Descent
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.IwahoriEigenvectors
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.AllPlaces
import Gln.Reciprocity.RegularWeight.RepresentationTheory.Weights.KroneckerProducts
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.UnipotentElements
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld Qb)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical Matrix

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NearbyCycles
namespace ComplexEmbeddingsOverPlace
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L]
  {Lc : Classicality.LocalDataAtPrime l (OE E) E} {pv : Lc.V → Pl L} (κ : ∀ v, Lc.K v ≃+* Fv L (pv v)) (ι : Ql l ≃+* ℂ)

def complexEmbeddingOfLocal (e : Lc.Emb) : L →+* ℂ :=
  ((ι : Ql l →+* ℂ).comp (algebraMap E (Ql l))).comp ((Lc.τ e : Lc.K (Lc.pl e) →+* E).comp
    (((κ (Lc.pl e)).symm : Fv L (pv (Lc.pl e)) →+* Lc.K (Lc.pl e)).comp (algebraMap L (Fv L (pv (Lc.pl e))))))

variable {κ ι} {v₀ : Lc.V} {j : Qb →+* Ql l} {em : PadicHodge.Γ l → Lc.Emb} {T : Finset (PadicHodge.Γ l)}

theorem complexEmbeddingOfLocal_apply_galois (hM : Classicality.PlaceEmbeddingRepresentatives κ v₀ j em T) (δ : PadicHodge.Γ l) (x : L) : complexEmbeddingOfLocal κ ι (em δ) x = ι (δ (j (algebraMap L Qb x))) := by
  exact congrArg ι (hM.val δ x)

theorem emb_eq (hM : Classicality.PlaceEmbeddingRepresentatives κ v₀ j em T) (δ : PadicHodge.Γ l) : NonPolarizableAndCovers.emb ι L ((δ : Ql l →+* Ql l).comp j) = complexEmbeddingOfLocal κ ι (em δ) := by
  ext x
  rw [complexEmbeddingOfLocal_apply_galois hM]
  rfl

theorem complexEmbeddingOfLocal_inj (hloc : Classicality.IsLoc Lc pv κ) (V₀ : UnitarySimilitudeShimura.Over L (pv v₀)) (hj : PadicHodge.Ind j V₀.P) (hM : Classicality.PlaceEmbeddingRepresentatives κ v₀ j em T)
    {e e' : Lc.Emb} (he : Lc.pl e = v₀) (he' : Lc.pl e' = v₀) (h : complexEmbeddingOfLocal κ ι e = complexEmbeddingOfLocal κ ι e') : e = e' := by
  obtain ⟨δ, -, rfl⟩ := hM.bij.surjOn he
  obtain ⟨δ', -, rfl⟩ := hM.bij.surjOn he'
  obtain ⟨e0, σ₀, hc, he0, h3, hσ⟩ := NonPolarizableAndCovers.CompletionEmbeddingExistence.exists_completion_embedding_extension hloc v₀ V₀ hj
  have hσ₀ : ∀ x : L, σ₀ ((κ v₀).symm (algebraMap L _ x)) = j (algebraMap L Qb x) := fun x => by
    rw [hσ, RingEquiv.apply_symm_apply, he0]
  refine NonPolarizableAndCovers.EmbeddingOfField.emb_of_L hloc hM σ₀ hσ₀ fun x => ι.injective ?_
  rw [← complexEmbeddingOfLocal_apply_galois hM, ← complexEmbeddingOfLocal_apply_galois hM, h]

theorem complexEmbeddingOfLocal_over_place (V₀ : UnitarySimilitudeShimura.Over L (pv v₀)) (hj : PadicHodge.Ind j V₀.P) (hM : Classicality.PlaceEmbeddingRepresentatives κ v₀ j em T) {e : Lc.Emb}
    (he : Lc.pl e = v₀) : NonPolarizableAndCovers.OvT ι (complexEmbeddingOfLocal κ ι e) (pv v₀) := by
  obtain ⟨δ, -, rfl⟩ := hM.bij.surjOn he
  have : complexEmbeddingOfLocal κ ι (em δ) = NonPolarizableAndCovers.SurjectiveEmbeddingMap.eT ι j L δ := by
    ext x
    rw [complexEmbeddingOfLocal_apply_galois hM, NonPolarizableAndCovers.SurjectiveEmbeddingMap.eT_apply]
  rw [this]
  exact NonPolarizableAndCovers.SurjectiveEmbeddingMap.embedding_liesOver ι j V₀ hj δ

theorem complexEmbeddingOfLocal_ne_conjugate (hloc : Classicality.IsLoc Lc pv κ) (V₀ : UnitarySimilitudeShimura.Over L (pv v₀)) (hj : PadicHodge.Ind j V₀.P) (hM : Classicality.PlaceEmbeddingRepresentatives κ v₀ j em T)
    {e e' : Lc.Emb} (he : Lc.pl e = v₀) (he' : Lc.pl e' = v₀) :
    complexEmbeddingOfLocal κ ι e ≠ ComplexEmbedding.conjugate (complexEmbeddingOfLocal κ ι e') := fun h => by
  have h1 := NonPolarizableAndCovers.InverseTransposeAtComplexPlaces.over_conjugate (complexEmbeddingOfLocal_over_place (ι := ι) V₀ hj hM he')
  rw [← h] at h1
  exact hloc.sep v₀ v₀ (NonPolarizableAndCovers.InverseTransposeAtComplexPlaces.place_unique_of_over (ι := ι) h1 (complexEmbeddingOfLocal_over_place (ι := ι) V₀ hj hM he))
end

section cls
open ComplexEmbedding (conjugate)
variable {K : Type} [Field K] {Ix : Type} (sg : Ix → (K →+* ℂ))

def classifyComplexEmbedding (τ : K →+* ℂ) : Option (Ix × Bool) :=
  if h : ∃ e, sg e = τ then some (h.choose, false)
  else if h' : ∃ e, conjugate (sg e) = τ then some (h'.choose, true) else none

structure Good : Prop where
  inj : Function.Injective sg
  nc : ∀ e e', sg e ≠ conjugate (sg e')

theorem conj_conj (τ : K →+* ℂ) : conjugate (conjugate τ) = τ := by
  ext x; simp

variable {sg} (hG : Good sg)
include hG

theorem classifyComplexEmbedding_self (e : Ix) : classifyComplexEmbedding sg (sg e) = some (e, false) := by
  have h : ∃ e', sg e' = sg e := ⟨e, rfl⟩
  rw [classifyComplexEmbedding, dif_pos h, hG.inj h.choose_spec]

theorem cls_conj (e : Ix) : classifyComplexEmbedding sg (conjugate (sg e)) = some (e, true) := by
  have h0 : ¬ ∃ e', sg e' = conjugate (sg e) := fun ⟨e', h⟩ => hG.nc e' e h
  have h : ∃ e', conjugate (sg e') = conjugate (sg e) := ⟨e, rfl⟩
  rw [classifyComplexEmbedding, dif_neg h0, dif_pos h]
  have h2 : sg h.choose = sg e := by rw [← conj_conj (sg h.choose), h.choose_spec, conj_conj]
  rw [hG.inj h2]

omit hG in
theorem cls_some {τ : K →+* ℂ} {e : Ix} {b : Bool} (h : classifyComplexEmbedding sg τ = some (e, b)) :
    τ = if b then conjugate (sg e) else sg e := by
  by_cases h1 : ∃ e, sg e = τ
  · rw [classifyComplexEmbedding, dif_pos h1] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simpa using h1.choose_spec.symm
  by_cases h2 : ∃ e, conjugate (sg e) = τ
  · rw [classifyComplexEmbedding, dif_neg h1, dif_pos h2] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simpa using h2.choose_spec.symm
  rw [classifyComplexEmbedding, dif_neg h1, dif_neg h2] at h
  exact absurd h (by simp)

omit hG in
theorem cls_none {τ : K →+* ℂ} (h : classifyComplexEmbedding sg τ = none) (e : Ix) : sg e ≠ τ ∧ conjugate (sg e) ≠ τ := by
  by_cases h1 : ∃ e, sg e = τ
  · rw [classifyComplexEmbedding, dif_pos h1] at h; exact absurd h (by simp)
  by_cases h2 : ∃ e, conjugate (sg e) = τ
  · rw [classifyComplexEmbedding, dif_neg h1, dif_pos h2] at h; exact absurd h (by simp)
  exact ⟨fun h' => h1 ⟨e, h'⟩, fun h' => h2 ⟨e, h'⟩⟩

theorem cls_flip (τ : K →+* ℂ) : classifyComplexEmbedding sg (conjugate τ) = (classifyComplexEmbedding sg τ).map fun p => (p.1, !p.2) := by
  rcases Option.eq_none_or_eq_some (classifyComplexEmbedding sg τ) with h | ⟨⟨e, b⟩, h⟩
  · rw [h]
    have hn := cls_none h
    have n1 : ¬ ∃ e, sg e = conjugate τ := fun ⟨e, he⟩ => (hn e).2 (by rw [he, conj_conj])
    have n2 : ¬ ∃ e, conjugate (sg e) = conjugate τ := fun ⟨e, he⟩ =>
      (hn e).1 (by rw [← conj_conj (sg e), he, conj_conj])
    rw [classifyComplexEmbedding, dif_neg n1, dif_neg n2]
    rfl
  · have h1 := cls_some h
    rw [h]
    cases b
    · simp only [Bool.false_eq_true, if_false] at h1
      subst h1
      rw [cls_conj hG]
      rfl
    · simp only [if_true] at h1
      subst h1
      rw [conj_conj, classifyComplexEmbedding_self hG]
      rfl

omit hG in
variable (sg) in
def complexPlaceOf [NumberField K] [IsCMField K] (e : Ix) : AutomorphicRepresentationsGL.CP K := ⟨InfinitePlace.mk (sg e), IsTotallyComplex.isComplex _⟩

theorem isUniquePlaceMatching_complexPlaceOf [NumberField K] [IsCMField K] : NearbyCycles.PiKroneckerProduct.IsUniquePlaceMatching (fun i : AutomorphicRepresentationsGL.CP K => classifyComplexEmbedding sg (AutomorphicRepresentationsGL.coE i)) (complexPlaceOf sg) where
  hit e := by
    rcases InfinitePlace.embedding_mk_eq (sg e) with h | h
    · exact ⟨false, by show classifyComplexEmbedding sg (InfinitePlace.mk (sg e)).embedding = _; rw [h, classifyComplexEmbedding_self hG]⟩
    · exact ⟨true, by show classifyComplexEmbedding sg (InfinitePlace.mk (sg e)).embedding = _; rw [h, cls_conj hG]⟩
  only i e b h := by
    have h1 := cls_some h
    apply Subtype.ext
    have h2 : InfinitePlace.mk (AutomorphicRepresentationsGL.coE i) = i.1 := InfinitePlace.mk_embedding i.1
    show i.1 = InfinitePlace.mk (sg e)
    rw [← h2, h1]
    cases b
    · rfl
    · exact InfinitePlace.mk_conjugate_eq _
end cls

section uni
variable [Rank] {K : Type} [Field K] [NumberField K] [IsCMField K]

def jSym : GL (Fin (2 * Rank.r)) ℂ := IwahoriModel.VH.reindexGL₃ ⟨UnitaryLift.EvenFormMatrix Rank.r ℂ, UnitaryLift.EvenFormMatrix Rank.r ℂ, UnitaryLift.evenFormMatrix_mul_self, UnitaryLift.evenFormMatrix_mul_self⟩

theorem jSym_mul_self : (jSym * jSym : GL (Fin (2 * Rank.r)) ℂ) = 1 := by
  have : (⟨UnitaryLift.EvenFormMatrix Rank.r ℂ, UnitaryLift.EvenFormMatrix Rank.r ℂ, UnitaryLift.evenFormMatrix_mul_self, UnitaryLift.evenFormMatrix_mul_self⟩ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) *
      ⟨UnitaryLift.EvenFormMatrix Rank.r ℂ, UnitaryLift.EvenFormMatrix Rank.r ℂ, UnitaryLift.evenFormMatrix_mul_self, UnitaryLift.evenFormMatrix_mul_self⟩ = 1 := Units.ext UnitaryLift.evenFormMatrix_mul_self
  rw [jSym, ← map_mul, this, map_one]

theorem conj_rel (τ : K →+* ℂ) (γ : IwahoriModel.VH.UUq K) :
    NearbyCycles.PiKroneckerProduct.inverseTranspose₄ (Matrix.GeneralLinearGroup.map (ComplexEmbedding.conjugate τ) (IwahoriModel.VH.reindexGL₃ γ.1)) =
      jSym * Matrix.GeneralLinearGroup.map τ (IwahoriModel.VH.reindexGL₃ γ.1) * jSym := by
  set R := Matrix.reindexAlgEquiv ℤ ℂ IwahoriModel.VH.ix4
  set M := γ.1.val.map τ
  set N := γ.1.val.map (ComplexEmbedding.conjugate τ)
  set S := UnitaryLift.EvenFormMatrix Rank.r ℂ
  have hSS : S * S = 1 := UnitaryLift.evenFormMatrix_mul_self
  have h0 : M * S * Nᵀ = S := by
    have hg : γ.1.val * UnitaryLift.EvenFormMatrix Rank.r K * γ.1.valᴴ = UnitaryLift.EvenFormMatrix Rank.r K := γ.2
    have h := congrArg (fun X => X.map τ) hg
    simp only [Matrix.map_mul] at h
    have e1 : (UnitaryLift.EvenFormMatrix Rank.r K).map τ = S := UnitaryLift.evenFormMatrix_map τ
    have e2 : (γ.1.valᴴ).map τ = Nᵀ := by
      ext i j
      simp only [Matrix.map_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, N]
      rw [ComplexEmbedding.conjugate_coe_eq]
      exact IsCMField.complexEmbedding_complexConj K τ _
    rwa [e1, e2] at h
  have h1 : M * (S * Nᵀ * S) = 1 := by
    simp only [← Matrix.mul_assoc]
    rw [h0, hSS]
  have h2 : (S * Nᵀ * S) * M = 1 := mul_eq_one_comm.1 h1
  have h3 : Nᵀ * (S * M * S) = 1 := by
    calc Nᵀ * (S * M * S) = S * ((S * Nᵀ * S) * M) * S := by simp only [← Matrix.mul_assoc, hSS, Matrix.one_mul]
      _ = 1 := by rw [h2, Matrix.mul_one, hSS]
  set n := Matrix.GeneralLinearGroup.map (ComplexEmbedding.conjugate τ) (IwahoriModel.VH.reindexGL₃ γ.1)
  set m := Matrix.GeneralLinearGroup.map τ (IwahoriModel.VH.reindexGL₃ γ.1)
  have hn : n.val = R N := rfl
  have hm : m.val = R M := rfl
  have hj : (jSym : GL (Fin (2 * Rank.r)) ℂ).val = R S := rfl
  have hT : ∀ X : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ, (R X)ᵀ = R Xᵀ := fun X => by
    simp [R, Matrix.transpose_reindex]
  have key : n.valᵀ * (jSym.val * m.val * jSym.val) = 1 := by
    rw [hn, hm, hj, hT, ← map_mul, ← map_mul, ← map_mul, h3, map_one]
  apply Units.ext
  rw [NearbyCycles.PiKroneckerProduct.inverseTranspose_val₃]
  calc (n⁻¹).valᵀ = (n⁻¹).valᵀ * (n.valᵀ * (jSym.val * m.val * jSym.val)) := by rw [key, Matrix.mul_one]
    _ = (n.val * (n⁻¹).val)ᵀ * (jSym.val * m.val * jSym.val) := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [Units.mul_inv, Matrix.transpose_one, Matrix.one_mul]; rfl
end uni

end ComplexEmbeddingsOverPlace
end NearbyCycles
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq rationalToAdelicUnitary₂ unitaryLocalComponent)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NearbyCycles
namespace EmbeddingFactorRelation
open Classicality Classicality.InteriorCohomologyKernel

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {inV : LocalGeneralLinearGroup₂ F →* F.Lc.G (2 * Rank.r)}

theorem in_ent (hIn : IsIn F inV) (γ : UUq L) (w : F.Lc.V) (hw : w = F.v₀) (p p' : Fin (2 * Rank.r)) :
    (inV (unitaryLocalComponent (F.pv F.v₀) (rationalToAdelicUnitary₂ L γ)) w).val p p' =
      (F.κ w).symm (algebraMap L (Fv L (F.pv w)) ((IwahoriModel.VH.reindexGL₃ γ.1).val p p')) := by
  subst hw
  apply (F.κ F.v₀).injective
  rw [RingEquiv.apply_symm_apply, (hIn _).1 p p']
  obtain ⟨a, rfl⟩ := IwahoriModel.VH.ix4.surjective p
  obtain ⟨b, rfl⟩ := IwahoriModel.VH.ix4.surjective p'
  rw [WeightedShifting.LeviSectionEntries.component_entry_blockIndex]
  simp [IwahoriModel.VH.reindexGL₃, AdelicSymplecticBasics.toV, UnitaryLift.mat]

theorem key_gl (hIn : IsIn F inV) (γ : UUq L) (e : F.Lc.Emb) (he : F.Lc.pl e = F.v₀) (ι : Ql l ≃+* ℂ) :
    Matrix.GeneralLinearGroup.map (((ι : Ql l →+* ℂ).comp (algebraMap E (Ql l))).comp
      (F.Lc.τ e : F.Lc.K (F.Lc.pl e) →+* E)) (inV (unitaryLocalComponent (F.pv F.v₀) (rationalToAdelicUnitary₂ L γ)) (F.Lc.pl e)) =
      Matrix.GeneralLinearGroup.map (NearbyCycles.ComplexEmbeddingsOverPlace.complexEmbeddingOfLocal F.κ ι e) (IwahoriModel.VH.reindexGL₃ γ.1) := by
  apply Units.ext
  ext p p'
  show (((ι : Ql l →+* ℂ).comp (algebraMap E (Ql l))).comp (F.Lc.τ e : F.Lc.K (F.Lc.pl e) →+* E))
    ((inV (unitaryLocalComponent (F.pv F.v₀) (rationalToAdelicUnitary₂ L γ)) (F.Lc.pl e)).val p p') = NearbyCycles.ComplexEmbeddingsOverPlace.complexEmbeddingOfLocal F.κ ι e ((IwahoriModel.VH.reindexGL₃ γ.1).val p p')
  rw [in_ent hIn γ (F.Lc.pl e) he p p']
  rfl
end

section
variable [Rank] {K : Type} [Field K] [NumberField K] [IsCMField K] {Ix : Type} {dd : Ix → ℕ}

theorem fac_rel (ξ : ∀ e, GL (Fin (2 * Rank.r)) ℂ →* WeilDeligneTheory.Mat (dd e) ℂ) (e : Ix) (b : Bool) (σ τ : K →+* ℂ) (γ : UUq K)
    (hc : τ = if b then ComplexEmbedding.conjugate σ else σ) :
    ξ e (Matrix.GeneralLinearGroup.map σ (IwahoriModel.VH.reindexGL₃ γ.1)) * (if b then ξ e NearbyCycles.ComplexEmbeddingsOverPlace.jSym else 1) =
      (if b then ξ e NearbyCycles.ComplexEmbeddingsOverPlace.jSym else 1) *
        (NearbyCycles.PiKroneckerProduct.tensorFactorRep ξ (some (e, b)) (Matrix.GeneralLinearGroup.map τ (IwahoriModel.VH.reindexGL₃ γ.1)) : WeilDeligneTheory.Mat (dd e) ℂ) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
    subst hc
    rw [Matrix.mul_one, Matrix.one_mul]
    rfl
  · simp only [↓reduceIte] at hc ⊢
    subst hc
    show _ = _ * ξ e (NearbyCycles.PiKroneckerProduct.inverseTranspose₄ (Matrix.GeneralLinearGroup.map (ComplexEmbedding.conjugate σ) (IwahoriModel.VH.reindexGL₃ γ.1)))
    rw [NearbyCycles.ComplexEmbeddingsOverPlace.conj_rel, map_mul, map_mul, ← mul_assoc, ← mul_assoc, ← map_mul (ξ e) NearbyCycles.ComplexEmbeddingsOverPlace.jSym NearbyCycles.ComplexEmbeddingsOverPlace.jSym,
      NearbyCycles.ComplexEmbeddingsOverPlace.jSym_mul_self, map_one, one_mul]

theorem fac_sq (ξ : ∀ e, GL (Fin (2 * Rank.r)) ℂ →* WeilDeligneTheory.Mat (dd e) ℂ) (e : Ix) (b : Bool) :
    (if b then ξ e NearbyCycles.ComplexEmbeddingsOverPlace.jSym else 1) * (if b then ξ e NearbyCycles.ComplexEmbeddingsOverPlace.jSym else 1) = 1 := by
  cases b
  · simp
  · simp only [↓reduceIte]
    rw [← map_mul, NearbyCycles.ComplexEmbeddingsOverPlace.jSym_mul_self, map_one]
end

end EmbeddingFactorRelation
end NearbyCycles
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq rationalToAdelicUnitary₂ unitaryLocalComponent)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InteriorCohomologyKernel
namespace PadicWeightAtPlace

theorem unitaryWeightDescription_holds : UnitaryWeightDescription := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 μ d W inV hmono hAlg hIn hcts
  obtain ⟨dd, ξ, P0, P0', hhw, h01, h10, hW⟩ := hAlg
  obtain ⟨hInd, -, hM⟩ := h𝒢.loc
  have hloc := hF.loc
  let sg : {e : F.Lc.Emb // F.Lc.pl e = F.v₀} → (L →+* ℂ) := fun e => NearbyCycles.ComplexEmbeddingsOverPlace.complexEmbeddingOfLocal F.κ 𝒢.ι e.1
  have hG : NearbyCycles.ComplexEmbeddingsOverPlace.Good sg := ⟨fun e e' h => Subtype.ext (NearbyCycles.ComplexEmbeddingsOverPlace.complexEmbeddingOfLocal_inj hloc 𝒢.V₀ hInd hM e.2 e'.2 h),
    fun e e' => NearbyCycles.ComplexEmbeddingsOverPlace.complexEmbeddingOfLocal_ne_conjugate hloc 𝒢.V₀ hInd hM e.2 e'.2⟩
  have hm := NearbyCycles.ComplexEmbeddingsOverPlace.isUniquePlaceMatching_complexPlaceOf hG
  let gC : AutomorphicRepresentationsGL.CP L → Option ({e : F.Lc.Emb // F.Lc.pl e = F.v₀} × Bool) := fun i => NearbyCycles.ComplexEmbeddingsOverPlace.classifyComplexEmbedding sg (AutomorphicRepresentationsGL.coE i)
  let μ' : {e : F.Lc.Emb // F.Lc.pl e = F.v₀} → Fin (2 * Rank.r) → ℤ := fun e => μ e.1
  let w : AutomorphicCohomology.UnitaryWeight L :=
    { a := fun τ => NearbyCycles.PiKroneckerProduct.wtOf μ' (NearbyCycles.ComplexEmbeddingsOverPlace.classifyComplexEmbedding sg τ)
      anti := fun τ => NearbyCycles.PiKroneckerProduct.antitone_wtOf μ' (fun e => hmono e.1 e.2) _
      cj := fun τ i => by
        show NearbyCycles.PiKroneckerProduct.wtOf μ' (NearbyCycles.ComplexEmbeddingsOverPlace.classifyComplexEmbedding sg (ComplexEmbedding.conjugate τ)) i = _
        rw [NearbyCycles.ComplexEmbeddingsOverPlace.cls_flip hG]
        exact NearbyCycles.PiKroneckerProduct.wtOf_flip μ' _ i
      d := fun i => NearbyCycles.PiKroneckerProduct.factorDim dd (gC i)
      ξ := fun i => NearbyCycles.PiKroneckerProduct.tensorFactorRep ξ (gC i)
      hw := fun i => NearbyCycles.PiKroneckerProduct.isHighestWeight_tensorFactorRep ξ μ' hhw (gC i) }
  refine ⟨w, ⟨?_, hcts⟩, fun δ i => ?_⟩
  swap
  · show NearbyCycles.PiKroneckerProduct.wtOf μ' (NearbyCycles.ComplexEmbeddingsOverPlace.classifyComplexEmbedding sg (NonPolarizableAndCovers.emb 𝒢.ι L ((δ : Ql l →+* Ql l).comp 𝒢.j))) i.rev + i.val = _
    rw [NearbyCycles.ComplexEmbeddingsOverPlace.emb_eq hM δ]
    have : NearbyCycles.ComplexEmbeddingsOverPlace.complexEmbeddingOfLocal F.κ 𝒢.ι (𝒢.em δ) = sg ⟨𝒢.em δ, hM.pl δ⟩ := rfl
    rw [this, NearbyCycles.ComplexEmbeddingsOverPlace.classifyComplexEmbedding_self hG]
    simp [NearbyCycles.PiKroneckerProduct.wtOf, μ', Fin.rev_rev]
  let flag : {e : F.Lc.Emb // F.Lc.pl e = F.v₀} → Bool := fun e => ((gC (NearbyCycles.ComplexEmbeddingsOverPlace.complexPlaceOf sg e)).map Prod.snd).getD false
  have hflag : ∀ e, gC (NearbyCycles.ComplexEmbeddingsOverPlace.complexPlaceOf sg e) = some (e, flag e) := fun e => by
    obtain ⟨b, hb⟩ := hm.hit e
    have hb' : gC (NearbyCycles.ComplexEmbeddingsOverPlace.complexPlaceOf sg e) = some (e, b) := hb
    rw [show flag e = b by simp [flag, hb']]
    exact hb'
  let Q : ∀ e, WeilDeligneTheory.Mat (dd e) ℂ := fun e => if flag e then ξ e NearbyCycles.ComplexEmbeddingsOverPlace.jSym else 1
  have hKK : NearbyCycles.PiKroneckerProduct.kron Q * NearbyCycles.PiKroneckerProduct.kron Q = 1 := by
    rw [NearbyCycles.PiKroneckerProduct.kron_mul]
    simp only [Q, NearbyCycles.EmbeddingFactorRelation.fac_sq]
    exact NearbyCycles.PiKroneckerProduct.kron_one
  obtain ⟨Pp, Pp', hp1, hp2, hpM⟩ := NearbyCycles.PiKroneckerProduct.perm_cmp (NearbyCycles.PiKroneckerProduct.reindexFactorsEquiv hm)
  refine ⟨P0 * NearbyCycles.PiKroneckerProduct.kron Q * Pp, Pp' * NearbyCycles.PiKroneckerProduct.kron Q * P0', ?_, ?_, fun γ => ?_⟩
  · calc P0 * NearbyCycles.PiKroneckerProduct.kron Q * Pp * (Pp' * NearbyCycles.PiKroneckerProduct.kron Q * P0') = P0 * (NearbyCycles.PiKroneckerProduct.kron Q * (Pp * Pp') * NearbyCycles.PiKroneckerProduct.kron Q) * P0' := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hp1, Matrix.mul_one, hKK, Matrix.mul_one, h01]
  · calc Pp' * NearbyCycles.PiKroneckerProduct.kron Q * P0' * (P0 * NearbyCycles.PiKroneckerProduct.kron Q * Pp) = Pp' * (NearbyCycles.PiKroneckerProduct.kron Q * (P0' * P0) * NearbyCycles.PiKroneckerProduct.kron Q) * Pp := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h10, Matrix.mul_one, hKK, Matrix.mul_one, hp2]
  let γr := IwahoriModel.VH.reindexGL₃ γ.1
  let X : ∀ e, WeilDeligneTheory.Mat (dd e) ℂ := fun e => ξ e (Matrix.GeneralLinearGroup.map (sg e) γr)
  let Xp : ∀ e, WeilDeligneTheory.Mat (dd e) ℂ := fun e =>
    (NearbyCycles.PiKroneckerProduct.tensorFactorRep ξ (some (e, flag e)) (Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE (NearbyCycles.ComplexEmbeddingsOverPlace.complexPlaceOf sg e)) γr) : WeilDeligneTheory.Mat (dd e) ℂ)
  have hK : NearbyCycles.PiKroneckerProduct.kron X * NearbyCycles.PiKroneckerProduct.kron Q = NearbyCycles.PiKroneckerProduct.kron Q * NearbyCycles.PiKroneckerProduct.kron Xp := by
    rw [NearbyCycles.PiKroneckerProduct.kron_mul, NearbyCycles.PiKroneckerProduct.kron_mul]
    congr 1
    funext e
    exact NearbyCycles.EmbeddingFactorRelation.fac_rel ξ e (flag e) (sg e) (AutomorphicRepresentationsGL.coE (NearbyCycles.ComplexEmbeddingsOverPlace.complexPlaceOf sg e)) γ (NearbyCycles.ComplexEmbeddingsOverPlace.cls_some (hflag e))
  have hWx : ((padicWeightAt W inV) (unitaryLocalComponent (F.pv F.v₀) (rationalToAdelicUnitary₂ L γ))).map 𝒢.ι * P0 = P0 * NearbyCycles.PiKroneckerProduct.kron X := by
    have h := hW (inV (unitaryLocalComponent (F.pv F.v₀) (rationalToAdelicUnitary₂ L γ)))
    have e1 : ((padicWeightAt W inV) (unitaryLocalComponent (F.pv F.v₀) (rationalToAdelicUnitary₂ L γ))).map 𝒢.ι =
        (W (inV (unitaryLocalComponent (F.pv F.v₀) (rationalToAdelicUnitary₂ L γ)))).map ((𝒢.ι : Ql l →+* ℂ).comp (algebraMap E (Ql l))) := by
      ext a b; rfl
    rw [e1, h]
    congr 1
    ext a b
    simp only [NearbyCycles.PiKroneckerProduct.kron, Matrix.of_apply, X]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [NearbyCycles.EmbeddingFactorRelation.key_gl hIn γ e.1 e.2 𝒢.ι]
  let ρ' : Matrix (∀ i, Fin (NearbyCycles.PiKroneckerProduct.factorDim dd (gC i))) (∀ i, Fin (NearbyCycles.PiKroneckerProduct.factorDim dd (gC i))) ℂ := w.ρ γ
  have hρ : NearbyCycles.PiKroneckerProduct.kron Xp * Pp = Pp * ρ' := hpM _ _ fun a a' => by
    show ∏ i, NearbyCycles.PiKroneckerProduct.tensorFactorRep ξ (gC i) (Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γr) (a i) (a' i) =
      ∏ e, Xp e (NearbyCycles.PiKroneckerProduct.reindexFactorsEquiv hm a e) (NearbyCycles.PiKroneckerProduct.reindexFactorsEquiv hm a' e)
    exact NearbyCycles.PiKroneckerProduct.prod_eqv hm Xp _ (fun i h x y => NearbyCycles.PiKroneckerProduct.tensorFactorRep_none ξ h _ x y)
      (fun e x y x' y' hx hy => NearbyCycles.PiKroneckerProduct.tensorFactorRep_some ξ (hflag e) _ x y x' y' hx hy) a a'
  have fin : ((padicWeightAt W inV) (unitaryLocalComponent (F.pv F.v₀) (rationalToAdelicUnitary₂ L γ))).map 𝒢.ι * (P0 * NearbyCycles.PiKroneckerProduct.kron Q * Pp) =
      P0 * NearbyCycles.PiKroneckerProduct.kron Q * Pp * ρ' := by
    simp only [← Matrix.mul_assoc]
    rw [hWx]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (NearbyCycles.PiKroneckerProduct.kron X), hK]
    simp only [Matrix.mul_assoc]
    rw [hρ]
  exact fin

end PadicWeightAtPlace
end InteriorCohomologyKernel
end Classicality
end
end
