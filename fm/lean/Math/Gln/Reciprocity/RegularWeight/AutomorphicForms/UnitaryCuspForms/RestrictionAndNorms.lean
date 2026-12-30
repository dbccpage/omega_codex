import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.KernelMapStatements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.RegularElements
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.FamilyAtAuxiliaryPrimes
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace SectionRestrictionMapDefs
open T
section
variable [Rank] {L : Fld} [NumberField L] [IsCMField L]
def siegelSectionPoint (sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) (H : Subgroup (UUa L)) (g : GLa L Rank.r) : OpenSiegelOrbit H :=
  ⟨(sA g).1, sA g, by rw [inv_mul_cancel]; exact H.one_mem⟩
variable {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U} {S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L}
  {𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)} {𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)} {O' A Z₁ : Type} [CommRing O'] [CommRing A] [Algebra O' A]
  [MulAction (hU l S Jt) Z₁] [MulAction (siegel L) Z₁] {J : Ideal A} {h h₂ : ℕ} {η : Fin h → A} {η₂ : Fin h₂ → A}
  {c : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin h → LaurentRingAtQ O' q (2 * Rank.r)} {c₂ : ℕ → PlaceRankIndex (q + q) Rank.r → Fin h₂ → LaurentRingAtQ O' (q + q) Rank.r}
structure IsSectionRestrictionMap (Pk₁ : CochainPackage 𝒬t J (siegel L) Z₁ η c) (Pk₂ : CochainPackage 𝒬₂ J (GLq L Rank.r) (AdelicGLBiSet L Rank.r) η₂ c₂) (π : siegel L →* GLq L Rank.r)
    (sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) (b : OpenSiegelOrbit (hU l S Jt) → Z₁) (ρ : ∀ n, 𝒬t.R J n →+* 𝒬₂.R J n)
    (rC : ∀ n X, ((Pk₁.𝒞.F n).obj X).V →+ (((Pk₂.𝒞.inf π).F n).obj X).V) : Prop where
  nat : SemilinearNatMap Pk₁.𝒞 (Pk₂.𝒞.inf π) (fun n x y => y = ρ n x) rC
  val : ∀ n X x (g : GLa L Rank.r), HEq (Pk₂.e n X (rC n X x) g) (Pk₁.e n X x (b (siegelSectionPoint sA _ g)))
structure IsRestrictionDescent (Pk₁ : CochainPackage 𝒬t J (siegel L) Z₁ η c) (Pk₂ : CochainPackage 𝒬₂ J (GLq L Rank.r) (AdelicGLBiSet L Rank.r) η₂ c₂) (π : siegel L →* GLq L Rank.r)
    (ρ : ∀ n, 𝒬t.R J n →+* 𝒬₂.R J n) (rC : ∀ n X, ((Pk₁.𝒞.F n).obj X).V →+ (((Pk₂.𝒞.inf π).F n).obj X).V)
    (τE : ∀ n X, ((Pk₁.ℰ.F n).obj X).V →+ (((Pk₂.ℰ.inf π).F n).obj X).V) : Prop where
  nat : SemilinearNatMap Pk₁.ℰ (Pk₂.ℰ.inf π) (fun n x y => y = ρ n x) τE
  cls : ∀ n X x, τE n X (eliminationClass Pk₁.hE n X x) = eliminationClass Pk₂.hE n X (rC n X x)
end
def RmC : Prop := ForallSiegelData fun {_} L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 =>
  ∀ (O' A Z₁ : Type) [CommRing O'] [CommRing A] [Algebra O' A] [MulAction (hU l S Jt) Z₁] [MulAction (siegel L) Z₁] (b : OpenSiegelOrbit (hU l S Jt) → Z₁)
    (J : Ideal A) (h h₂ : ℕ) (η : Fin h → A) (η₂ : Fin h₂ → A) (c : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin h → LaurentRingAtQ O' q (2 * Rank.r))
    (c₂ : ℕ → PlaceRankIndex (q + q) Rank.r → Fin h₂ → LaurentRingAtQ O' (q + q) Rank.r) (Pk₁ : CochainPackage 𝒬t J (siegel L) Z₁ η c)
    (Pk₂ : CochainPackage 𝒬₂ J (GLq L Rank.r) (AdelicGLBiSet L Rank.r) η₂ c₂) ρ ρW, IsUnipotentQuotient _ 𝒢.prA Z₁ b → (∀ a, η a ∈ J) → (∀ a, η₂ a ∈ J) → (l : A) ∈ J →
    (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → IsRho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J ρ → IsRhoW 𝒬t 𝒬₂ J ρ ρW → IsImageFamily 𝒬t 𝒬₂ J ρ (𝒬t.P J η c) (𝒬₂.P J η₂ c₂) →
    ∃ rC, IsSectionRestrictionMap Pk₁ Pk₂ 𝒢.π 𝒢.sA b ρ rC
def RmE : Prop := Desc → ForallSiegelData fun {_} L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 =>
  ∀ (O' A Z₁ : Type) [CommRing O'] [CommRing A] [Algebra O' A] [MulAction (hU l S Jt) Z₁] [MulAction (siegel L) Z₁] (b : OpenSiegelOrbit (hU l S Jt) → Z₁)
    (J : Ideal A) (h h₂ : ℕ) (η : Fin h → A) (η₂ : Fin h₂ → A) (c : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin h → LaurentRingAtQ O' q (2 * Rank.r))
    (c₂ : ℕ → PlaceRankIndex (q + q) Rank.r → Fin h₂ → LaurentRingAtQ O' (q + q) Rank.r) (Pk₁ : CochainPackage 𝒬t J (siegel L) Z₁ η c)
    (Pk₂ : CochainPackage 𝒬₂ J (GLq L Rank.r) (AdelicGLBiSet L Rank.r) η₂ c₂) ρ ρW, IsUnipotentQuotient _ 𝒢.prA Z₁ b → (∀ a, η a ∈ J) → (∀ a, η₂ a ∈ J) → (l : A) ∈ J →
    (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → IsRho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J ρ → IsRhoW 𝒬t 𝒬₂ J ρ ρW → IsImageFamily 𝒬t 𝒬₂ J ρ (𝒬t.P J η c) (𝒬₂.P J η₂ c₂) →
    ∀ rC, IsSectionRestrictionMap Pk₁ Pk₂ 𝒢.π 𝒢.sA b ρ rC → ∃ τE, IsRestrictionDescent Pk₁ Pk₂ 𝒢.π ρ rC τE
def RmN : Prop := ForallSiegelData fun {_} L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 =>
  ∀ (O' A Z₁ : Type) [CommRing O'] [CommRing A] [Algebra O' A] [MulAction (hU l S Jt) Z₁] [MulAction (siegel L) Z₁] (b : OpenSiegelOrbit (hU l S Jt) → Z₁)
    (J : Ideal A) (h h₂ : ℕ) (η : Fin h → A) (η₂ : Fin h₂ → A) (c : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin h → LaurentRingAtQ O' q (2 * Rank.r))
    (c₂ : ℕ → PlaceRankIndex (q + q) Rank.r → Fin h₂ → LaurentRingAtQ O' (q + q) Rank.r) (Pk₁ : CochainPackage 𝒬t J (siegel L) Z₁ η c)
    (Pk₂ : CochainPackage 𝒬₂ J (GLq L Rank.r) (AdelicGLBiSet L Rank.r) η₂ c₂) ρ ρW, IsUnipotentQuotient _ 𝒢.prA Z₁ b → (∀ a, η a ∈ J) → (∀ a, η₂ a ∈ J) → (l : A) ∈ J →
    (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → IsRho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J ρ → IsRhoW 𝒬t 𝒬₂ J ρ ρW → IsImageFamily 𝒬t 𝒬₂ J ρ (𝒬t.P J η c) (𝒬₂.P J η₂ c₂) →
    ∀ rC τE, IsSectionRestrictionMap Pk₁ Pk₂ 𝒢.π 𝒢.sA b ρ rC → IsRestrictionDescent Pk₁ Pk₂ 𝒢.π ρ rC τE →
    ∀ n X v, ∃ v', τE n X (∑ w, Pk₁.s n w X v) = ∑ w, Pk₂.s n w X v'
def RmD : Prop := Desc → ForallSiegelData fun {_} L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 =>
  ∀ (O' A Z₁ : Type) [CommRing O'] [CommRing A] [Algebra O' A] [MulAction (hU l S Jt) Z₁] [MulAction (siegel L) Z₁] (b : OpenSiegelOrbit (hU l S Jt) → Z₁)
    (J : Ideal A) (h h₂ : ℕ) (η : Fin h → A) (η₂ : Fin h₂ → A) (c : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin h → LaurentRingAtQ O' q (2 * Rank.r))
    (c₂ : ℕ → PlaceRankIndex (q + q) Rank.r → Fin h₂ → LaurentRingAtQ O' (q + q) Rank.r) (Pk₁ : CochainPackage 𝒬t J (siegel L) Z₁ η c)
    (Pk₂ : CochainPackage 𝒬₂ J (GLq L Rank.r) (AdelicGLBiSet L Rank.r) η₂ c₂) ρ ρW, IsUnipotentQuotient _ 𝒢.prA Z₁ b → (∀ a, η a ∈ J) → (∀ a, η₂ a ∈ J) → (l : A) ∈ J →
    (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → IsRho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J ρ → IsRhoW 𝒬t 𝒬₂ J ρ ρW → IsImageFamily 𝒬t 𝒬₂ J ρ (𝒬t.P J η c) (𝒬₂.P J η₂ c₂) →
    ∀ rC τE, IsSectionRestrictionMap Pk₁ Pk₂ 𝒢.π 𝒢.sA b ρ rC → IsRestrictionDescent Pk₁ Pk₂ 𝒢.π ρ rC τE →
    (∀ n X v, ∃ v', τE n X (∑ w, Pk₁.s n w X v) = ∑ w, Pk₂.s n w X v') →
    ∃ τD, SemilinearNatMap Pk₁.𝒟 (Pk₂.𝒟.inf 𝒢.π) (fun n x y => y = ρW n x) τD ∧ ∀ n X v, Pk₂.i n X (τD n X v) = τE n X (Pk₁.i n X v)
def RmB : Prop := Five → ForallSiegelData fun {_} L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 =>
  ∀ (O' A Z₁ : Type) [CommRing O'] [CommRing A] [Algebra O' A] [MulAction (hU l S Jt) Z₁] [MulAction (siegel L) Z₁] (b : OpenSiegelOrbit (hU l S Jt) → Z₁)
    (J : Ideal A) (h h₂ : ℕ) (η : Fin h → A) (η₂ : Fin h₂ → A) (c : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin h → LaurentRingAtQ O' q (2 * Rank.r))
    (c₂ : ℕ → PlaceRankIndex (q + q) Rank.r → Fin h₂ → LaurentRingAtQ O' (q + q) Rank.r) (Pk₁ : CochainPackage 𝒬t J (siegel L) Z₁ η c)
    (Pk₂ : CochainPackage 𝒬₂ J (GLq L Rank.r) (AdelicGLBiSet L Rank.r) η₂ c₂) ρ ρW, IsUnipotentQuotient _ 𝒢.prA Z₁ b → (∀ a, η a ∈ J) → (∀ a, η₂ a ∈ J) → (l : A) ∈ J →
    (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → IsRho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J ρ → IsRhoW 𝒬t 𝒬₂ J ρ ρW → IsImageFamily 𝒬t 𝒬₂ J ρ (𝒬t.P J η c) (𝒬₂.P J η₂ c₂) →
    ∀ rC τE τD, IsSectionRestrictionMap Pk₁ Pk₂ 𝒢.π 𝒢.sA b ρ rC → IsRestrictionDescent Pk₁ Pk₂ 𝒢.π ρ rC τE →
    SemilinearNatMap Pk₁.𝒟 (Pk₂.𝒟.inf 𝒢.π) (fun n x y => y = ρW n x) τD → (∀ n X v, Pk₂.i n X (τD n X v) = τE n X (Pk₁.i n X v)) → IsBijectiveOnFiniteModules τD
end SectionRestrictionMapDefs
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa siegel)
open NormFunctor (diamondEliminationIdeal)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace SectionRestrictionLinearity
section
variable {A R Γ : Type} [CommRing A] [CommRing R] [Group Γ] {C G : ModuleCat.{0} A ⥤ Rep.{0} R Γ} {I : Ideal R}
theorem gc_add (hG : G = C ⋙ idealQuotientRepFunctor I) {X : ModuleCat.{0} A} (e : ((C.obj X).V ⧸ (I • ⊤ : Submodule R (C.obj X).V)) = (G.obj X).V)
    (x y : (C.obj X).V) : cast e (Submodule.Quotient.mk (x + y)) = cast e (Submodule.Quotient.mk x) + cast e (Submodule.Quotient.mk y) := by
  subst hG; rfl
theorem gc_zero (hG : G = C ⋙ idealQuotientRepFunctor I) {X : ModuleCat.{0} A} (e : ((C.obj X).V ⧸ (I • ⊤ : Submodule R (C.obj X).V)) = (G.obj X).V) :
    cast e (Submodule.Quotient.mk 0) = 0 := by
  subst hG; rfl
theorem gc_surj (hG : G = C ⋙ idealQuotientRepFunctor I) {X : ModuleCat.{0} A} (e : ((C.obj X).V ⧸ (I • ⊤ : Submodule R (C.obj X).V)) = (G.obj X).V)
    (v : (G.obj X).V) : ∃ x, cast e (Submodule.Quotient.mk x) = v := by
  subst hG
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective (I • ⊤ : Submodule R (C.obj X).V) v
  exact ⟨x, hx⟩
theorem gc_zero_iff (hG : G = C ⋙ idealQuotientRepFunctor I) {X : ModuleCat.{0} A} (e : ((C.obj X).V ⧸ (I • ⊤ : Submodule R (C.obj X).V)) = (G.obj X).V)
    (x : (C.obj X).V) : cast e (Submodule.Quotient.mk x) = 0 ↔ x ∈ (I • ⊤ : Submodule R (C.obj X).V) := by
  subst hG; exact Submodule.Quotient.mk_eq_zero _
theorem gc_map (hG : G = C ⋙ idealQuotientRepFunctor I) {X Y : ModuleCat.{0} A} (f : X ⟶ Y)
    (e : ((C.obj X).V ⧸ (I • ⊤ : Submodule R (C.obj X).V)) = (G.obj X).V)
    (e' : ((C.obj Y).V ⧸ (I • ⊤ : Submodule R (C.obj Y).V)) = (G.obj Y).V) (x : (C.obj X).V) :
    (G.map f).hom (cast e (Submodule.Quotient.mk x)) = cast e' (Submodule.Quotient.mk ((C.map f).hom x)) := by
  subst hG; rfl
theorem gc_rho (hG : G = C ⋙ idealQuotientRepFunctor I) {X : ModuleCat.{0} A} (e : ((C.obj X).V ⧸ (I • ⊤ : Submodule R (C.obj X).V)) = (G.obj X).V)
    (γ : Γ) (x : (C.obj X).V) : (G.obj X).ρ γ (cast e (Submodule.Quotient.mk x)) = cast e (Submodule.Quotient.mk ((C.obj X).ρ γ x)) := by
  subst hG; rfl
theorem gc_smul (hG : G = C ⋙ idealQuotientRepFunctor I) {X : ModuleCat.{0} A} (e : ((C.obj X).V ⧸ (I • ⊤ : Submodule R (C.obj X).V)) = (G.obj X).V)
    (r : R) (x : (C.obj X).V) : r • cast e (Submodule.Quotient.mk x) = cast e (Submodule.Quotient.mk (r • x)) := by
  subst hG; rfl
end
end SectionRestrictionLinearity
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa siegel)
open NormFunctor (diamondEliminationIdeal)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace QuotientClassAdditivity
section
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ] {𝒬 : GlobalLevelData Λ m ℋ}
  {A Γ : Type} [CommRing A] [Group Γ] {J : Ideal A} {𝒞 ℰ : PrimeToPFunctor A Γ U (𝒬.R J)} {M : ℕ → ℕ} {P : ∀ n, PlaceRankIndex q m → 𝒬.R J n}
  (hE : IsElim 𝒞 ℰ M (𝒬.δ J) P)
theorem cls_add (n : ℕ) (X : ModuleCat.{0} A) (x y : ((𝒞.F n).obj X).V) :
    eliminationClass hE n X (x + y) = eliminationClass hE n X x + eliminationClass hE n X y := SectionRestrictionLinearity.gc_add (hE.F n) _ x y
theorem cls_zero (n : ℕ) (X : ModuleCat.{0} A) : eliminationClass hE n X 0 = 0 := SectionRestrictionLinearity.gc_zero (hE.F n) _
theorem cls_surj (n : ℕ) (X : ModuleCat.{0} A) (v : ((ℰ.F n).obj X).V) : ∃ x, eliminationClass hE n X x = v := SectionRestrictionLinearity.gc_surj (hE.F n) _ v
theorem cls_eq_zero (n : ℕ) (X : ModuleCat.{0} A) (x : ((𝒞.F n).obj X).V) :
    eliminationClass hE n X x = 0 ↔ x ∈ (diamondEliminationIdeal (𝒬.δ J n) (P n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V) := SectionRestrictionLinearity.gc_zero_iff (hE.F n) _ x
theorem cls_map (n : ℕ) {X Y : ModuleCat.{0} A} (f : X ⟶ Y) (x : ((𝒞.F n).obj X).V) :
    ((ℰ.F n).map f).hom (eliminationClass hE n X x) = eliminationClass hE n Y (((𝒞.F n).map f).hom x) := SectionRestrictionLinearity.gc_map (hE.F n) f _ _ x
theorem cls_rho (n : ℕ) (X : ModuleCat.{0} A) (γ : Γ) (x : ((𝒞.F n).obj X).V) :
    ((ℰ.F n).obj X).ρ γ (eliminationClass hE n X x) = eliminationClass hE n X (((𝒞.F n).obj X).ρ γ x) := SectionRestrictionLinearity.gc_rho (hE.F n) _ γ x
theorem cls_smul (n : ℕ) (X : ModuleCat.{0} A) (r : 𝒬.R J n) (x : ((𝒞.F n).obj X).V) :
    r • eliminationClass hE n X x = eliminationClass hE n X (r • x) := SectionRestrictionLinearity.gc_smul (hE.F n) _ r x
def classAddHom (n : ℕ) (X : ModuleCat.{0} A) : ((𝒞.F n).obj X).V →+ ((ℰ.F n).obj X).V where
  toFun := eliminationClass hE n X
  map_zero' := cls_zero hE n X
  map_add' := cls_add hE n X
theorem classAddHom_apply (n : ℕ) (X : ModuleCat.{0} A) (x) : classAddHom hE n X x = eliminationClass hE n X x := rfl
end
section
variable {F₁ F₂ : Type} [Field F₁] [NumberField F₁] [Field F₂] [NumberField F₂] {l₁ l₂ q₁ q₂ m₁ m₂ : ℕ} {U : Ultrafilter ℕ}
  {Λ₁ : AuxiliaryLocalData F₁ l₁ q₁ U} {Λ₂ : AuxiliaryLocalData F₂ l₂ q₂ U} {ℋ₁ ℋ₂ : Type} [Group ℋ₁] [Group ℋ₂] {𝒬₁ : GlobalLevelData Λ₁ m₁ ℋ₁} {𝒬₂ : GlobalLevelData Λ₂ m₂ ℋ₂}
  {A Γ₁ Γ₂ : Type} [CommRing A] [Group Γ₁] [Group Γ₂] {J : Ideal A} {𝒞₁ ℰ₁ : PrimeToPFunctor A Γ₁ U (𝒬₁.R J)} {𝒞₂ ℰ₂ : PrimeToPFunctor A Γ₂ U (𝒬₂.R J)}
  {M₁ M₂ : ℕ → ℕ} {P₁ : ∀ n, PlaceRankIndex q₁ m₁ → 𝒬₁.R J n} {P₂ : ∀ n, PlaceRankIndex q₂ m₂ → 𝒬₂.R J n}
theorem exG (h₁ : IsElim 𝒞₁ ℰ₁ M₁ (𝒬₁.δ J) P₁) (h₂ : IsElim 𝒞₂ ℰ₂ M₂ (𝒬₂.δ J) P₂) (π : Γ₁ →* Γ₂) (ρ : ∀ n, 𝒬₁.R J n →+* 𝒬₂.R J n)
    (hrel : ∀ n z, ρ n ((𝒬₁.δ J n z : 𝒬₁.R J n) - 1 - P₁ n z) ∈ diamondEliminationIdeal (𝒬₂.δ J n) (P₂ n))
    (rC : ∀ n X, ((𝒞₁.F n).obj X).V →+ (((𝒞₂.inf π).F n).obj X).V) (hr : SemilinearNatMap 𝒞₁ (𝒞₂.inf π) (fun n x y => y = ρ n x) rC) :
    ∃ τE : ∀ n X, ((ℰ₁.F n).obj X).V →+ (((ℰ₂.inf π).F n).obj X).V, SemilinearNatMap ℰ₁ (ℰ₂.inf π) (fun n x y => y = ρ n x) τE ∧
      ∀ n X x, τE n X (eliminationClass h₁ n X x) = eliminationClass h₂ n X (rC n X x) := by
  let rP : ∀ n X, ((𝒞₁.F n).obj X).V →+ ((𝒞₂.F n).obj X).V := fun n X => rC n X
  have plin : ∀ n X (r : 𝒬₁.R J n) x, rP n X (r • x) = ρ n r • rP n X x := fun n X r x => hr.lin n X r _ x rfl
  have hN : ∀ n X x, eliminationClass h₁ n X x = 0 → eliminationClass h₂ n X (rP n X x) = 0 := by
    intro n X x hx
    rw [cls_eq_zero] at hx
    rw [cls_eq_zero]
    refine IntertwinerDescent.tau_mem (rP n X) (𝒬₁.δ J n) (P₁ n) _ (fun z v => ?_) x hx
    rw [plin]
    exact Submodule.smul_mem_smul (hrel n z) trivial
  let τE : ∀ n X, ((ℰ₁.F n).obj X).V →+ (((ℰ₂.inf π).F n).obj X).V := fun n X =>
    AddMonoidHom.liftOfRightInverse (classAddHom h₁ n X) _ (Function.rightInverse_surjInv (cls_surj h₁ n X))
      ⟨(classAddHom h₂ n X).comp (rC n X), fun w hw => by
        rw [AddMonoidHom.mem_ker] at hw
        exact hN n X w hw⟩
  have hE : ∀ n X x, τE n X (eliminationClass h₁ n X x) = eliminationClass h₂ n X (rC n X x) := fun n X x =>
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x
  refine ⟨τE, ⟨fun n X Y f v => ?_, fun n X γ v => ?_, fun n X r r' v hr' => ?_⟩, hE⟩
  · obtain ⟨w, rfl⟩ := cls_surj h₁ n X v
    rw [cls_map, hE, hE]
    exact (congrArg (eliminationClass h₂ n Y) (hr.nat n f w)).trans (cls_map h₂ n f (rC n X w)).symm
  · obtain ⟨w, rfl⟩ := cls_surj h₁ n X v
    rw [cls_rho, hE, hE]
    exact (congrArg (eliminationClass h₂ n X) (hr.rho n X γ w)).trans (cls_rho h₂ n X (π γ) (rC n X w)).symm
  · obtain ⟨w, rfl⟩ := cls_surj h₁ n X v
    rw [cls_smul, hE, hE]
    exact (congrArg (eliminationClass h₂ n X) (hr.lin n X r r' w hr')).trans (cls_smul h₂ n X r' (rC n X w)).symm
end
end QuotientClassAdditivity
end Classicality
end
end
section

open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace BlockInvariantQuotient

section
open BlockPolynomialFamilyDefs BlockShiftProductDifference BlockShiftProductDifference BlockShiftProductDifference Polynomial
variable {O : Type} [CommRing O] {q N : ℕ} (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ)

def Inv (O : Type) [CommRing O] (q : ℕ) (B : Finset (Fin N)) : Subalgebra O (LaurentRingAtQ O q N) where
  carrier := {x | ∀ w : NormFunctor.WQ q N, Pres B w → act O w x = x}
  mul_mem' {a b} ha hb := fun w hw => by rw [map_mul, ha w hw, hb w hw]
  add_mem' {a b} ha hb := fun w hw => by rw [map_add, ha w hw, hb w hw]
  algebraMap_mem' c := fun w hw => AlgHom.commutes _ c

theorem mem_inv {x : LaurentRingAtQ O q N} : x ∈ Inv O q B ↔ ∀ w : NormFunctor.WQ q N, Pres B w → act O w x = x := Iff.rfl

theorem pres_app {w : NormFunctor.WQ q N} (hw : Pres B w) (i : Fin q) (c : Fin N) : w i c ∈ B ↔ c ∈ B := hw i c

theorem perm_val {w : NormFunctor.WQ q N} (hw : Pres B w) (i : Fin q) (b : Bool) :
    (if b then B else Bᶜ).val.map (w i) = (if b then B else Bᶜ).val := by
  have h : (if b then B else Bᶜ).map (w i).toEmbedding = (if b then B else Bᶜ) := by
    ext a
    rw [Finset.mem_map_equiv]
    have := pres_app B hw i ((w i).symm a)
    rw [Equiv.apply_symm_apply] at this
    cases b <;> simp [this]
  calc _ = ((if b then B else Bᶜ).map (w i).toEmbedding).val := by rw [Finset.map_val]; rfl
    _ = _ := by rw [h]

theorem esymm_act (w : NormFunctor.WQ q N) (s : Multiset (LaurentRingAtQ O q N)) (n : ℕ) :
    act O w (s.esymm n) = (s.map (act O w)).esymm n := by
  simp only [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, map_multiset_sum, Function.comp_def,
    map_multiset_prod]

theorem phiL_mem_invariants (x : Fin q × Bool × Fin (N + 1)) : blockEsymmSub B τ x ∈ Inv O q B := by
  intro w hw
  obtain ⟨i, b, d⟩ := x
  simp only [blockEsymmSub]
  rw [map_sub, AlgHom.commutes, esymm_act, Multiset.map_map]
  congr 2
  have h1 : (act O w ∘ fun a => laurentVar O (i, a)) = (fun a => laurentVar O (i, a)) ∘ (w i) := by
    funext a; simp only [Function.comp_apply, act_t]; rfl
  rw [h1, ← Multiset.map_map, perm_val B hw]

def J : Ideal (Inv O q B) := Ideal.span (Set.range fun x => (⟨blockEsymmSub B τ x, phiL_mem_invariants B τ x⟩ : Inv O q B))

theorem mk_phiL_eq_zero (x : Fin q × Bool × Fin (N + 1)) :
    Ideal.Quotient.mk (J B τ) ⟨blockEsymmSub B τ x, phiL_mem_invariants B τ x⟩ = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨x, rfl⟩)

theorem blk_lift (i : Fin q) (b : Bool) : ∃ f0 : Polynomial (Inv O q B),
    f0.map (algebraMap (Inv O q B) (LaurentRingAtQ O q N)) = ∏ a ∈ (if b then B else Bᶜ), (X - C (laurentVar O (i, a))) ∧
    f0.map (Ideal.Quotient.mk (J B τ)) = (blkPol B τ i b).map (algebraMap O (Inv O q B ⧸ J B τ)) := by
  refine ⟨(blkPol B τ i b).map (algebraMap O (Inv O q B)) + ∑ j ∈ Finset.range ((if b then B else Bᶜ).card + 1),
    (-1) ^ j * (C (⟨blockEsymmSub B τ (i, b, finIdx N j), phiL_mem_invariants B τ _⟩ : Inv O q B) *
      X ^ ((if b then B else Bᶜ).card - j)), ?_, ?_⟩
  · have h := prod_sub B τ i b
    rw [sub_eq_iff_eq_add] at h
    rw [h, Polynomial.map_add, Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.map_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one, Polynomial.map_C,
      Polynomial.map_X, Subalgebra.algebraMap_eq]
    rfl
  · rw [Polynomial.map_add, Polynomial.map_map, Polynomial.map_sum]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one, Polynomial.map_C,
      Polynomial.map_X, mk_phiL_eq_zero, C_0, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
    rfl

theorem blk_coeff (i : Fin q) (b : Bool) : ∃ f0 : Polynomial (Inv O q B),
    f0.map (algebraMap (Inv O q B) (LaurentRingAtQ O q N)) = ∏ a ∈ (if b then B else Bᶜ), (X - C (laurentVar O (i, a))) ∧
    ∀ k, Ideal.Quotient.mk (J B τ) (f0.coeff k) = algebraMap O (Inv O q B ⧸ J B τ) ((blkPol B τ i b).coeff k) := by
  obtain ⟨f0, h1, h2⟩ := blk_lift B τ i b
  refine ⟨f0, h1, fun k => ?_⟩
  have := congrArg (fun p => Polynomial.coeff p k) h2
  simpa only [Polynomial.coeff_map] using this

end

section
open BlockPolynomialFamilyDefs BlockShiftProductDifference BlockShiftProductDifference BlockShiftProductDifference BlockInvariantQuotient Polynomial
variable {O : Type} [CommRing O] {q N : ℕ} (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ)

theorem eval_map_C_eq_C_aeval {R : Type} [CommRing R] [Algebra O R] (p : Polynomial O) (t : R) :
    (p.map (algebraMap O (Polynomial R))).eval (C t) = C (aeval t p) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => simp only [Polynomial.map_add, eval_add, hp, hr, map_add]
  | monomial k a => simp [Polynomial.algebraMap_apply, aeval_monomial, C_mul, C_pow]

theorem tInv_mul (z : PlaceRankIndex q N) : tInv O z * laurentVar O z = 1 := by
  rw [tInv, laurentVar, AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul]; rfl

def dInv (O : Type) [CommRing O] (i : Fin q) : LaurentRingAtQ O q N := ∏ a : Fin N, tInv O (i, a)

theorem dInv_mem (i : Fin q) : dInv O (N := N) i ∈ Inv O q B := fun w hw => by
  simp only [dInv, map_prod, act_tInv]; exact Equiv.prod_comp (w i) (fun a => tInv O (i, a))

def familyPolynomial (g2 : Fin q → Polynomial O) (l n : ℕ) (i : Fin q) : Polynomial (Polynomial (Inv O q B)) :=
  X + C X * ((g2 i * blkPol B τ i false) ^ (l ^ n)).map (algebraMap O (Polynomial (Inv O q B)))

theorem eval_map_familyPolynomial {R : Type} [CommRing R] [Algebra O R] (g : Polynomial (Inv O q B) →+* Polynomial R)
    (hX : g X = X) (hc : ∀ c : O, g (algebraMap O _ c) = algebraMap O _ c)
    (g2 : Fin q → Polynomial O) (l n : ℕ) (i : Fin q) (t : R) :
    ((familyPolynomial B τ g2 l n i).map g).eval (C t) = C t + X * C (aeval t (g2 i * blkPol B τ i false) ^ (l ^ n)) := by
  have h : g.comp (algebraMap O (Polynomial (Inv O q B))) = algebraMap O (Polynomial R) := RingHom.ext hc
  rw [familyPolynomial, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, h, Polynomial.map_X, Polynomial.map_C, hX,
    eval_add, eval_mul, eval_X, eval_C, eval_map_C_eq_C_aeval, map_pow]

theorem resultant_famF_eq_prod_laurentVar (hR : FamilyConstructionStatements.NormEqResultant) [Nontrivial O] (g2 : Fin q → Polynomial O) (l n : ℕ) (i : Fin q) (b : Bool)
    (f0 : Polynomial (Inv O q B))
    (hf0 : f0.map (algebraMap (Inv O q B) (LaurentRingAtQ O q N)) = ∏ a ∈ (if b then B else Bᶜ), (X - C (laurentVar O (i, a)))) :
    Polynomial.map (algebraMap (Inv O q B) (LaurentRingAtQ O q N))
      ((f0.map C).resultant (familyPolynomial B τ g2 l n i) (if b then B else Bᶜ).card (familyPolynomial B τ g2 l n i).natDegree) =
      ∏ a ∈ (if b then B else Bᶜ), (C (laurentVar O (i, a)) + X * C (idempotentApprox B τ g2 l n (i, a))) := by
  have hm : (f0.map C).map (mapRingHom (algebraMap (Inv O q B) (LaurentRingAtQ O q N))) =
      ∏ a ∈ (if b then B else Bᶜ), (X - C (C (laurentVar O (i, a)))) := by
    have h1 : (mapRingHom (algebraMap (Inv O q B) (LaurentRingAtQ O q N))).comp C = C.comp (algebraMap (Inv O q B) (LaurentRingAtQ O q N)) :=
      RingHom.ext fun x => by simp
    rw [Polynomial.map_map, h1, ← Polynomial.map_map, hf0, Polynomial.map_prod]
    simp
  have := hR (Polynomial (Inv O q B)) (Polynomial (LaurentRingAtQ O q N)) (mapRingHom (algebraMap (Inv O q B) (LaurentRingAtQ O q N))) N
    (if b then B else Bᶜ) (fun a => C (laurentVar O (i, a))) (f0.map C) (familyPolynomial B τ g2 l n i) _ hm le_rfl
  rw [coe_mapRingHom] at this
  rw [this]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [eval_map_familyPolynomial B τ _ (by simp) (fun c => by simp [Polynomial.algebraMap_apply]), idempotentApprox]

end

section
open BlockPolynomialFamilyDefs BlockShiftProductDifference BlockShiftProductDifference BlockShiftProductDifference BlockInvariantQuotient BlockInvariantQuotient Polynomial
variable {O : Type} [CommRing O] {q N : ℕ} (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ)

def InvariantsModGenerators (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ) : Type := Inv O q B ⧸ J B τ

instance blockQuotientCommRing : CommRing (InvariantsModGenerators B τ) := Ideal.Quotient.commRing _
instance blockQuotientAlgebra : Algebra O (InvariantsModGenerators B τ) := Ideal.Quotient.algebra O

def mkQ : Inv O q B →+* InvariantsModGenerators B τ := Ideal.Quotient.mk (J B τ)

theorem mkQ_alg (c : O) : mkQ B τ (algebraMap O _ c) = algebraMap O (InvariantsModGenerators B τ) c := rfl

theorem mkQ_eq_zero {x : Inv O q B} : mkQ B τ x = 0 ↔ x ∈ J B τ := Ideal.Quotient.eq_zero_iff_mem

theorem res_quo (hR : FamilyConstructionStatements.NormEqResultant) [Nontrivial (InvariantsModGenerators B τ)] (g2 : Fin q → Polynomial O) (l n : ℕ)
    (i : Fin q) (b : Bool) (f0 : Polynomial (Inv O q B))
    (hf0 : ∀ k, Ideal.Quotient.mk (J B τ) (f0.coeff k) = algebraMap O (Inv O q B ⧸ J B τ) ((blkPol B τ i b).coeff k)) :
    Polynomial.map (mkQ B τ)
      ((f0.map C).resultant (familyPolynomial B τ g2 l n i) (if b then B else Bᶜ).card (familyPolynomial B τ g2 l n i).natDegree) =
      ∏ a ∈ (if b then B else Bᶜ), (C (algebraMap O (InvariantsModGenerators B τ) (τ (i, a) : O)) +
        X * C (aeval (algebraMap O (InvariantsModGenerators B τ) (τ (i, a) : O)) (g2 i * blkPol B τ i false) ^ (l ^ n))) := by
  have hq : f0.map (mkQ B τ) = (blkPol B τ i b).map (algebraMap O (InvariantsModGenerators B τ)) := by
    ext k; rw [coeff_map, coeff_map]; exact hf0 k
  have hm : (f0.map C).map (mapRingHom (mkQ B τ)) =
      ∏ a ∈ (if b then B else Bᶜ), (X - C (C (algebraMap O (InvariantsModGenerators B τ) (τ (i, a) : O)))) := by
    have h1 : (mapRingHom (mkQ B τ)).comp C = C.comp (mkQ B τ) :=
      RingHom.ext fun x => by simp
    rw [Polynomial.map_map, h1, ← Polynomial.map_map, hq, blkPol, Polynomial.map_prod,
      Polynomial.map_prod]
    simp
  have := hR (Polynomial (Inv O q B)) (Polynomial (InvariantsModGenerators B τ)) (mapRingHom (mkQ B τ)) N
    (if b then B else Bᶜ) (fun a => C (algebraMap O (InvariantsModGenerators B τ) (τ (i, a) : O)))
    (f0.map C) (familyPolynomial B τ g2 l n i) (familyPolynomial B τ g2 l n i).natDegree hm le_rfl
  rw [coe_mapRingHom] at this
  rw [this]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [eval_map_familyPolynomial B τ _ (by simp) (fun c => by simp [Polynomial.algebraMap_apply, mkQ_alg])]

end

end BlockInvariantQuotient
end Classicality
end
end
section

open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace BlockEvaluationClause

section
open BlockPolynomialFamilyDefs BlockShiftProductDifference BlockShiftProductDifference BlockShiftProductDifference BlockInvariantQuotient BlockInvariantQuotient BlockInvariantQuotient Polynomial
variable {O : Type} [CommRing O] {q N : ℕ} (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ)

theorem eval_blk_true (i : Fin q) {a : Fin N} (ha : a ∈ B) : (blkPol B τ i true).eval (τ (i, a) : O) = 0 := by
  rw [blkPol, if_pos rfl, eval_prod]; exact Finset.prod_eq_zero ha (by simp)

theorem eval_blk_false (i : Fin q) {a : Fin N} (ha : a ∉ B) : (blkPol B τ i false).eval (τ (i, a) : O) = 0 := by
  rw [blkPol, if_neg Bool.false_ne_true, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_compl.2 ha) (by simp)

theorem laurent_map_algebraMap_eq_genP (hR : FamilyConstructionStatements.NormEqResultant) [Nontrivial O] (g2 : Fin q → Polynomial O) (l n : ℕ) (i : Fin q)
    (f1 f2 : Polynomial (Inv O q B))
    (h1 : f1.map (algebraMap (Inv O q B) (LaurentRingAtQ O q N)) = ∏ a ∈ (if true then B else Bᶜ), (X - C (laurentVar O (i, a))))
    (h2 : f2.map (algebraMap (Inv O q B) (LaurentRingAtQ O q N)) = ∏ a ∈ (if false then B else Bᶜ), (X - C (laurentVar O (i, a)))) :
    (C (⟨dInv O i, dInv_mem B i⟩ : Inv O q B) *
      (f1.map C).resultant (familyPolynomial B τ g2 l n i) (if true then B else Bᶜ).card (familyPolynomial B τ g2 l n i).natDegree *
      (f2.map C).resultant (familyPolynomial B τ g2 l n i) (if false then B else Bᶜ).card (familyPolynomial B τ g2 l n i).natDegree).map
        (algebraMap (Inv O q B) (LaurentRingAtQ O q N)) = generatingProduct B τ g2 l n i := by
  rw [Polynomial.map_mul, Polynomial.map_mul, resultant_famF_eq_prod_laurentVar B τ hR g2 l n i true f1 h1, resultant_famF_eq_prod_laurentVar B τ hR g2 l n i false f2 h2,
    Polynomial.map_C, if_pos rfl, if_neg Bool.false_ne_true, mul_assoc, Finset.prod_mul_prod_compl]
  change C (dInv O i) * _ = _
  rw [dInv, map_prod, ← Finset.prod_mul_distrib, generatingProduct]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [uV, C_mul, mul_add, ← C_mul, tInv_mul, C_1]; ring

theorem exists_generatingProduct_lift (hR : FamilyConstructionStatements.NormEqResultant) [Nontrivial O] (g1 g2 : Fin q → Polynomial O) (l n : ℕ) (hl : 0 < l)
    (i : Fin q) (hg : g1 i * blkPol B τ i true + g2 i * blkPol B τ i false = 1) :
    ∃ G : Polynomial (Inv O q B), G.map (algebraMap (Inv O q B) (LaurentRingAtQ O q N)) = generatingProduct B τ g2 l n i ∧
      G.map (mkQ B τ) = (∏ a ∈ B, (1 + X * C (((τ (i, a))⁻¹ : Oˣ) : O))).map (algebraMap O (InvariantsModGenerators B τ)) := by
  obtain ⟨f1, h1, hq1⟩ := blk_coeff B τ i true
  obtain ⟨f2, h2, hq2⟩ := blk_coeff B τ i false
  set R1 := Polynomial.resultant (R := Polynomial (Inv O q B)) (f1.map C) (familyPolynomial B τ g2 l n i) (if true then B else Bᶜ).card (familyPolynomial B τ g2 l n i).natDegree
    with hR1
  set R2 := Polynomial.resultant (R := Polynomial (Inv O q B)) (f2.map C) (familyPolynomial B τ g2 l n i) (if false then B else Bᶜ).card (familyPolynomial B τ g2 l n i).natDegree
    with hR2
  set D : Inv O q B := ⟨dInv O i, dInv_mem B i⟩ with hD
  have hL : (C D * R1 * R2).map (algebraMap (Inv O q B) (LaurentRingAtQ O q N)) = generatingProduct B τ g2 l n i :=
    laurent_map_algebraMap_eq_genP B τ hR g2 l n i f1 f2 h1 h2
  refine ⟨C D * R1 * R2, hL, ?_⟩
  rcases subsingleton_or_nontrivial (InvariantsModGenerators B τ) with hs | hs
  · exact Subsingleton.elim _ _
  have hP0 : (generatingProduct B τ g2 l n i).coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero, generatingProduct, eval_prod]; simp
  have hG0 : (C D * R1 * R2).coeff 0 = 1 := by
    apply Subtype.ext
    have := congrArg (fun p => Polynomial.coeff p 0) hL
    simp only [coeff_map] at this
    rw [hP0] at this; exact this
  have e1 : R1.map (mkQ B τ) = _ := res_quo B τ hR g2 l n i true f1 hq1
  have e2 : R2.map (mkQ B τ) = _ := res_quo B τ hR g2 l n i false f2 hq2
  have fB : ∀ a ∈ B, C (algebraMap O (InvariantsModGenerators B τ) (τ (i, a) : O)) + X * C (aeval (algebraMap O (InvariantsModGenerators B τ) (τ (i, a) : O))
      (g2 i * blkPol B τ i false) ^ (l ^ n)) = C (algebraMap O (InvariantsModGenerators B τ) (τ (i, a) : O)) + X := by
    intro a ha
    have he := congrArg (eval (τ (i, a) : O)) hg
    rw [eval_add, eval_mul, eval_blk_true B τ i ha, mul_zero, zero_add, eval_one] at he
    rw [aeval_algebraMap_apply_eq_algebraMap_eval, he, map_one, one_pow, C_1, mul_one]
  have fC : ∀ a ∈ Bᶜ, C (algebraMap O (InvariantsModGenerators B τ) (τ (i, a) : O)) + X * C (aeval (algebraMap O (InvariantsModGenerators B τ) (τ (i, a) : O))
      (g2 i * blkPol B τ i false) ^ (l ^ n)) = C (algebraMap O (InvariantsModGenerators B τ) (τ (i, a) : O)) := by
    intro a ha
    rw [aeval_algebraMap_apply_eq_algebraMap_eval, eval_mul, eval_blk_false B τ i (Finset.mem_compl.1 ha), mul_zero,
      map_zero, zero_pow (pow_pos hl n).ne', C_0, mul_zero, add_zero]
  have hM : (C D * R1 * R2).map (mkQ B τ) = C (mkQ B τ D) * (∏ a ∈ B, (C (algebraMap O (InvariantsModGenerators B τ) (τ (i, a) : O)) + X)) *
      ∏ a ∈ Bᶜ, C (algebraMap O (InvariantsModGenerators B τ) (τ (i, a) : O)) := by
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, e1, e2, if_pos rfl, if_neg Bool.false_ne_true,
      Finset.prod_congr rfl fB, Finset.prod_congr rfl fC]
  rw [hM]
  have hd : mkQ B τ D * ((∏ a ∈ B, algebraMap O (InvariantsModGenerators B τ) (τ (i, a) : O)) *
      ∏ a ∈ Bᶜ, algebraMap O (InvariantsModGenerators B τ) (τ (i, a) : O)) = 1 := by
    have := congrArg (fun p => Polynomial.coeff p 0) hM
    simp only [coeff_map, hG0, map_one] at this
    rw [coeff_zero_eq_eval_zero, eval_mul, eval_mul, eval_C, eval_prod, eval_prod] at this
    simp only [eval_add, eval_C, eval_X, add_zero] at this
    rw [mul_assoc] at this; exact this.symm
  have huv : ∀ a : Fin N, algebraMap O (InvariantsModGenerators B τ) (((τ (i, a))⁻¹ : Oˣ) : O) * algebraMap O (InvariantsModGenerators B τ) (τ (i, a) : O) = 1 :=
    fun a => by rw [← map_mul, Units.inv_mul, map_one]
  set d := mkQ B τ D with hdd
  have hPP : (∏ a ∈ B, algebraMap O (InvariantsModGenerators B τ) (τ (i, a) : O)) * (∏ a ∈ Bᶜ, algebraMap O (InvariantsModGenerators B τ) (τ (i, a) : O)) *
      ((∏ a ∈ B, algebraMap O (InvariantsModGenerators B τ) (((τ (i, a))⁻¹ : Oˣ) : O)) *
        ∏ a ∈ Bᶜ, algebraMap O (InvariantsModGenerators B τ) (((τ (i, a))⁻¹ : Oˣ) : O)) = 1 := by
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    simp only [mul_comm (algebraMap O (InvariantsModGenerators B τ) (τ _ : O)), huv, Finset.prod_const_one, mul_one]
  have hdP : d = (∏ a ∈ B, algebraMap O (InvariantsModGenerators B τ) (((τ (i, a))⁻¹ : Oˣ) : O)) *
      ∏ a ∈ Bᶜ, algebraMap O (InvariantsModGenerators B τ) (((τ (i, a))⁻¹ : Oˣ) : O) := by
    calc d = d * ((∏ a ∈ B, algebraMap O (InvariantsModGenerators B τ) (τ (i, a) : O)) * (∏ a ∈ Bᶜ, algebraMap O (InvariantsModGenerators B τ) (τ (i, a) : O)) *
        ((∏ a ∈ B, algebraMap O (InvariantsModGenerators B τ) (((τ (i, a))⁻¹ : Oˣ) : O)) *
          ∏ a ∈ Bᶜ, algebraMap O (InvariantsModGenerators B τ) (((τ (i, a))⁻¹ : Oˣ) : O))) := by rw [hPP, mul_one]
      _ = _ := by rw [← mul_assoc, ← mul_assoc, hd, one_mul]
  rw [hdP, C_mul, map_prod C, map_prod C, Polynomial.map_prod]
  simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C]
  rw [show ∀ a b c e : Polynomial (InvariantsModGenerators B τ), a * b * c * e = (a * c) * (b * e) from fun _ _ _ _ => by ring,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    Finset.prod_congr rfl (fun a _ => show C (algebraMap O (InvariantsModGenerators B τ) (((τ (i, a))⁻¹ : Oˣ) : O)) *
      C (algebraMap O (InvariantsModGenerators B τ) (τ (i, a) : O)) = 1 by rw [← C_mul, huv, C_1]), Finset.prod_const_one, mul_one]
  exact Finset.prod_congr rfl fun a _ => by rw [mul_add, ← C_mul, huv, C_1]; ring

end

section
open BlockPolynomialFamilyDefs BlockShiftProductDifference BlockShiftProductDifference BlockShiftProductDifference BlockInvariantQuotient BlockInvariantQuotient BlockInvariantQuotient BlockEvaluationClause Polynomial
variable {O : Type} [CommRing O] {q N : ℕ} (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ)

theorem exists_piD_lift_eq_blockProdDivXEval (hR : FamilyConstructionStatements.NormEqResultant) [Nontrivial O] (g1 g2 : Fin q → Polynomial O) (l n : ℕ) (hl : 0 < l)
    (i : Fin q) (hg : g1 i * blkPol B τ i true + g2 i * blkPol B τ i false = 1) (η : O) :
    ∃ p : Inv O q B, (p : LaurentRingAtQ O q N) = piD B τ g2 l n η i ∧ mkQ B τ p = algebraMap O (InvariantsModGenerators B τ) (blockProdDivXEval B τ η i) := by
  obtain ⟨G, hG1, hG2⟩ := exists_generatingProduct_lift B τ hR g1 g2 l n hl i hg
  refine ⟨G.divX.eval (algebraMap O (Inv O q B) η), ?_, ?_⟩
  · rw [piD, ← hG1, ← divX_map, eval_map, IsScalarTower.algebraMap_apply O (Inv O q B) (LaurentRingAtQ O q N), eval₂_at_apply]
    rfl
  · rw [← eval₂_at_apply, ← eval_map, divX_map, hG2, ← divX_map, eval_map, mkQ_alg, eval₂_at_apply, blockProdDivXEval]

theorem geo_zero {R : Type} [CommRing R] (ζ η : R) (K : ℕ) :
    ζ * ∑ k ∈ Finset.range K, (-(η * ζ)) ^ k + ∑ k ∈ Finset.range K, (-1) ^ (k + 1) * η ^ k * ζ ^ (k + 1) = 0 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [neg_pow, mul_pow, pow_succ, pow_succ]; ring

theorem exists_xD_eq_sum_mul_phiL (hR : FamilyConstructionStatements.NormEqResultant) [Nontrivial O] (g1 g2 : Fin q → Polynomial O) (l n : ℕ) (hl : 0 < l)
    (i : Fin q) (hg : g1 i * blkPol B τ i true + g2 i * blkPol B τ i false = 1) (η : O) (K : ℕ) (b' : ℕ → O) :
    ∃ c : Fin q × Bool × Fin (N + 1) → Inv O q B,
      xD B τ g2 l n η K b' i = ∑ x, (c x : LaurentRingAtQ O q N) * blockEsymmSub B τ x := by
  obtain ⟨p, hp1, hp2⟩ := exists_piD_lift_eq_blockProdDivXEval B τ hR g1 g2 l n hl i hg η
  set W : Inv O q B := algebraMap O _ (blockProdDivXEval B τ η i) * ∑ k ∈ Finset.range K, (-(algebraMap O _ η * p)) ^ k +
    ∑ k ∈ Finset.range K, (-1) ^ (k + 1) * algebraMap O _ η ^ k * p ^ (k + 1) with hW
  set Y : Inv O q B := ∑ k ∈ Finset.range K, algebraMap O _ (b' k) * W ^ (k + 1) with hY
  have hWv : (Inv O q B).val W = wD B τ g2 l n η K i := by
    simp only [hW, wD, map_add, map_mul, map_sum, map_pow, map_neg, map_one, AlgHom.commutes, Subalgebra.coe_val, hp1]
  have hYv : (Inv O q B).val Y = xD B τ g2 l n η K b' i := by
    simp only [hY, xD, map_mul, map_sum, map_pow, AlgHom.commutes, hWv]
  have hWq : mkQ B τ W = 0 := by
    simp only [hW, map_add, map_mul, map_sum, map_pow, map_neg, map_one, mkQ_alg, hp2]
    exact geo_zero _ _ K
  have hYq : mkQ B τ Y = 0 := by
    simp only [hY, map_mul, map_sum, map_pow, hWq, zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero]
  have hJ : Y ∈ J B τ := (mkQ_eq_zero B τ).1 hYq
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hJ
  refine ⟨c, ?_⟩
  rw [← hYv, ← hc, map_sum]
  simp only [map_mul, Subalgebra.coe_val]

theorem gd_xD_mul_of_blkEqv (hR : FamilyConstructionStatements.NormEqResultant) [Nontrivial O] (g1 g2 : Fin q → Polynomial O) (l n : ℕ) (hl : 0 < l)
    (hg : ∀ i, g1 i * blkPol B τ i true + g2 i * blkPol B τ i false = 1) (η : Fin q → O) (K : ℕ)
    (b' : Fin q → ℕ → O) {h : PlaceRankIndex q N → LaurentRingAtQ O q N} (hh : BlkEqv B h) :
    Gd B τ (fun z => xD B τ g2 l n (η z.1) K (b' z.1) z.1 * h z) := by
  choose c hc using fun i => exists_xD_eq_sum_mul_phiL B τ hR g1 g2 l n hl i (hg i) (η i) K (b' i)
  refine ⟨fun x z => (c z.1 x : LaurentRingAtQ O q N) * h z, fun x => eqv_mul B (eqv_place B (fun i => (c i x : LaurentRingAtQ O q N))
    (fun w hw i => (c i x).2 w hw)) hh, fun z => ?_⟩
  dsimp only
  rw [hc, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

end

section
open BlockPolynomialFamilyDefs BlockShiftProductDifference BlockShiftProductDifference BlockShiftProductDifference BlockEvaluationClause Polynomial
variable {O : Type} [CommRing O] {q N : ℕ} (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ)

theorem eqv_aeval (p : Bool → Fin q → Polynomial O) :
    BlkEqv B (fun z : PlaceRankIndex q N => aeval (laurentVar O z) (p (decide (z.2 ∈ B)) z.1)) :=
  eqv_mk B fun w hw z => by simp only [act_aeval, fst_smul, pres_mem B hw]

def cof (g1 g2 : Fin q → Polynomial O) (L : ℕ) (b : Bool) (i : Fin q) : Polynomial O :=
  if b then -(g1 i) * ∑ k ∈ Finset.range L, (g2 i * blkPol B τ i false) ^ k
  else g2 i * (g2 i * blkPol B τ i false) ^ (L - 1)

theorem eps_sub (g1 g2 : Fin q → Polynomial O) (l n : ℕ) (hl : 0 < l)
    (hg : ∀ i, g1 i * blkPol B τ i true + g2 i * blkPol B τ i false = 1) (z : PlaceRankIndex q N) :
    idempotentApprox B τ g2 l n z - (if z.2 ∈ B then 1 else 0) =
      aeval (laurentVar O z) (cof B τ g1 g2 (l ^ n) (decide (z.2 ∈ B)) z.1) *
        aeval (laurentVar O z) (blkPol B τ z.1 (decide (z.2 ∈ B))) := by
  have hL : 1 ≤ l ^ n := Nat.one_le_iff_ne_zero.2 (pow_pos hl n).ne'
  have he := congrArg (aeval (laurentVar O z)) (hg z.1)
  rw [map_add, map_mul, map_mul, map_one] at he
  by_cases hz : z.2 ∈ B
  · simp only [hz, decide_true, if_true, cof, idempotentApprox, map_mul, map_neg, map_sum, map_pow]
    have he' : aeval (laurentVar O z) (g2 z.1) * aeval (laurentVar O z) (blkPol B τ z.1 false) - 1 =
        -(aeval (laurentVar O z) (g1 z.1) * aeval (laurentVar O z) (blkPol B τ z.1 true)) := by
      rw [← he]; ring
    rw [← geom_sum_mul, he']; ring
  · simp only [hz, decide_false, if_false, cof, Bool.false_eq_true, idempotentApprox, map_mul, map_pow, sub_zero]
    rw [← Nat.sub_add_cancel hL, pow_succ, Nat.add_sub_cancel]; ring

theorem gd_idempotentApprox_sub_indicator (g1 g2 : Fin q → Polynomial O) (l n : ℕ) (hl : 0 < l)
    (hg : ∀ i, g1 i * blkPol B τ i true + g2 i * blkPol B τ i false = 1) :
    Gd B τ (fun z => idempotentApprox B τ g2 l n z - if z.2 ∈ B then 1 else 0) :=
  gd_congr₂ B τ (isEquivariantCombination_mul B τ (eqv_aeval B (cof B τ g1 g2 (l ^ n))) (BlockShiftProductDifference.gd_aeval_blockPolynomial B τ))
    fun z => (eps_sub B τ g1 g2 l n hl hg z).symm

theorem single_eq (z : PlaceRankIndex q N) (c : O) :
    AddMonoidAlgebra.single (-Pi.single z 1) c = algebraMap O (LaurentRingAtQ O q N) c * tInv O z := by
  rw [tInv, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, AddMonoidAlgebra.smul_single', mul_one]

theorem clB_of_normEqResultant (hR : FamilyConstructionStatements.NormEqResultant) : FamilyConstructionStatements.FamilyAtQMiddleClause := by
  intro O _ _ q m N B τ g1 g2 l ϖ η' b' κ hg hcard hl n
  have hK : BlkEqv B (fun z => idempotentApprox B τ g2 l n z + algebraMap O _ (η' z.1) * tInv O z * idempotentApprox B τ g2 l n z ^ 2 *
      algebraMap O _ ϖ) :=
    eqv_mk B fun w hw z => by simp only [map_add, map_mul, map_pow, AlgHom.commutes, act_eps, act_tInv, fst_smul]
  have hA : BlkEqv B (fun z => algebraMap O (LaurentRingAtQ O q N) (η' z.1) * tInv O z) :=
    eqv_mk B fun w hw z => by simp only [map_mul, AlgHom.commutes, act_tInv, fst_smul]
  have hf := isEquivariantCombination_add B τ (isEquivariantCombination_mul B τ hA (gd_idempotentApprox_sub_indicator B τ g1 g2 l n hl hg))
    (gd_xD_mul_of_blkEqv B τ hR g1 g2 l n hl hg (fun i => ϖ * η' i) (κ n) b' hK)
  obtain ⟨Q, hQ, hfQ⟩ := hf
  refine ⟨Q, 0, hQ, eqv_zero B, fun z => ?_⟩
  have h1 := hfQ z
  simp only [Pi.add_apply, Pi.mul_apply] at h1
  rw [← h1, Pi.zero_apply, mul_zero, add_zero]
  by_cases hz : z.2 ∈ B
  · simp only [hz, if_true, cD, single_eq]; ring
  · simp only [hz, if_false, cD]; ring

end

end BlockEvaluationClause
end Classicality
end
end
section

open scoped Classical
noncomputable section
namespace Classicality
namespace PowerCongruenceResultantNorm

theorem powL : FamilyConstructionStatements.PowCongruenceImproves := by
  intro A _ I l k x hl hk hx
  have hs : ∀ i : ℕ, x ^ i - 1 ∈ I ^ k := fun i => by
    obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow x 1 i
    rw [one_pow] at hc
    rw [hc]; exact Ideal.mul_mem_right _ _ hx
  have hz : (∑ i ∈ Finset.range l, x ^ i) - l ∈ I ^ k := by
    have : (∑ i ∈ Finset.range l, x ^ i) - l = ∑ i ∈ Finset.range l, (x ^ i - 1) := by
      simp [Finset.sum_sub_distrib]
    rw [this]; exact Ideal.sum_mem _ fun i _ => hs i
  have hgeom : x ^ l - 1 = (x - 1) * ((l : A) + ((∑ i ∈ Finset.range l, x ^ i) - l)) := by
    rw [add_sub_cancel, mul_comm, geom_sum_mul]
  rw [hgeom, mul_add]
  refine Ideal.add_mem _ ?_ ?_
  · rw [pow_succ]
    exact Ideal.mul_mem_mul hx hl
  · have : I ^ k * I ^ k ≤ I ^ (k + 1) := by rw [← pow_add]; exact Ideal.pow_le_pow_right (by omega)
    exact this (Ideal.mul_mem_mul hx hz)

theorem normEqResultant_holds : FamilyConstructionStatements.NormEqResultant := by
  intro A R _ _ _ φ N S t f F n hf hF
  rw [← Polynomial.resultant_map_map, hf]
  have hd : (∏ a ∈ S, (Polynomial.X - Polynomial.C (t a))).natDegree = S.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C (t a))]
    simp
  rw [← hd, Polynomial.resultant_prod_left _ _ _ _ (by simp) (Polynomial.natDegree_map_le.trans hF)]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Polynomial.natDegree_X_sub_C]
  exact Polynomial.resultant_X_sub_C_left _ _ _ (Polynomial.natDegree_map_le.trans hF)

end PowerCongruenceResultantNorm
end Classicality
end
end
section

namespace Classicality

theorem clB_holds : FamilyConstructionStatements.FamilyAtQMiddleClause := BlockEvaluationClause.clB_of_normEqResultant PowerCongruenceResultantNorm.normEqResultant_holds

end Classicality

end
section

open scoped Classical
noncomputable section
namespace Classicality
namespace WeylRelabelSymmetricInvariants
open BlockPolynomialFamilyDefs
variable {O : Type} [CommRing O] {q N : ℕ}

def weylRelabelExponents (w : NormFunctor.WQ q N) : (PlaceRankIndex q N → ℤ) →+ (PlaceRankIndex q N → ℤ) where
  toFun e := fun y => e (w⁻¹ • y)
  map_zero' := rfl
  map_add' _ _ := rfl

def weylLaurentAction (O : Type) [CommRing O] (w : NormFunctor.WQ q N) : LaurentRingAtQ O q N →ₐ[O] LaurentRingAtQ O q N :=
  AddMonoidAlgebra.mapDomainAlgHom O O (weylRelabelExponents w)

theorem act_apply (w : NormFunctor.WQ q N) (x : LaurentRingAtQ O q N) :
    weylLaurentAction O w x = AddMonoidAlgebra.mapDomain (fun e y => e (w⁻¹ • y)) x := rfl

def PreservesBlock (B : Finset (Fin N)) (w : NormFunctor.WQ q N) : Prop := ∀ i l, (w • ((i, l) : PlaceRankIndex q N)).2 ∈ B ↔ l ∈ B

def BlockInvariantSubalgebra (O : Type) [CommRing O] (B : Finset (Fin N)) : Subalgebra O (LaurentRingAtQ O q N) where
  carrier := {x | ∀ w, PreservesBlock B w → weylLaurentAction O w x = x}
  mul_mem' := fun ha hb w hw => by rw [map_mul, ha w hw, hb w hw]
  add_mem' := fun ha hb w hw => by rw [map_add, ha w hw, hb w hw]
  algebraMap_mem' := fun r w _ => AlgHom.commutes _ r

abbrev BlockInvariantSubring (O : Type) [CommRing O] (q : ℕ) (B : Finset (Fin N)) : Subring (LaurentRingAtQ O q N) := (BlockInvariantSubalgebra (q := q) O B).toSubring

def blockInvariantConstants (O : Type) [CommRing O] (q : ℕ) (B : Finset (Fin N)) : O →+* BlockInvariantSubring O q B :=
  (algebraMap O (LaurentRingAtQ O q N)).codRestrict (BlockInvariantSubring O q B) fun r => (BlockInvariantSubalgebra O B).algebraMap_mem r

theorem cst_coe (B : Finset (Fin N)) (r : O) : ((blockInvariantConstants O q B r : BlockInvariantSubring O q B) : LaurentRingAtQ O q N) = algebraMap O _ r := rfl

theorem mem_Inv {B : Finset (Fin N)} {x : LaurentRingAtQ O q N} : x ∈ BlockInvariantSubalgebra O B ↔ BlkInv B x := Iff.rfl

theorem t_act (w : NormFunctor.WQ q N) (z : PlaceRankIndex q N) : weylLaurentAction O w (laurentVar O z) = laurentVar O (w • z) := by
  rw [act_apply, laurentVar, laurentVar, AddMonoidAlgebra.mapDomain_single]
  congr 1; ext y; simp only [Pi.single_apply, inv_smul_eq_iff]

theorem tInv_act (w : NormFunctor.WQ q N) (z : PlaceRankIndex q N) : weylLaurentAction O w (tInv O z) = tInv O (w • z) := by
  rw [act_apply, tInv, tInv, AddMonoidAlgebra.mapDomain_single]
  congr 1; ext y; simp only [Pi.neg_apply, Pi.single_apply, inv_smul_eq_iff]

theorem smul_pair (w : NormFunctor.WQ q N) (i : Fin q) (a : Fin N) : w • ((i, a) : PlaceRankIndex q N) = (i, w i a) := rfl

theorem inv_mem {B : Finset (Fin N)} {x y : LaurentRingAtQ O q N} (hx : x ∈ BlockInvariantSubalgebra O B) (h : x * y = 1) : y ∈ BlockInvariantSubalgebra O B := by
  intro w hw
  have h1 : weylLaurentAction O w y * x = 1 := by rw [← hx w hw, ← map_mul, mul_comm, h, map_one]
  calc weylLaurentAction O w y = weylLaurentAction O w y * (x * y) := by rw [h, mul_one]
    _ = y := by rw [← mul_assoc, h1, one_mul]

theorem esymm_hom {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (s : Multiset R) (n : ℕ) :
    φ (s.esymm n) = (s.map φ).esymm n := by
  simp only [Multiset.esymm, Multiset.powersetCard_map, map_multiset_sum, Multiset.map_map, Function.comp_def,
    map_multiset_prod]

def blockOrCompl (B : Finset (Fin N)) (b : Bool) : Finset (Fin N) := if b then B else Bᶜ

theorem blk_adm {B : Finset (Fin N)} {w : NormFunctor.WQ q N} (hw : PreservesBlock B w) (i : Fin q) (b : Bool) :
    (blockOrCompl B b).val.map (w i) = (blockOrCompl B b).val := by
  have : (blockOrCompl B b).map (w i).toEmbedding = blockOrCompl B b := by
    ext a
    simp only [Finset.mem_map_equiv, blockOrCompl]
    have h := hw i ((w i).symm a)
    rw [smul_pair, Equiv.apply_symm_apply] at h
    cases b <;> simp [h]
  have h2 := congrArg Finset.val this
  simpa [Finset.map_val] using h2

theorem esymm_mem (B : Finset (Fin N)) (i : Fin q) (b : Bool) (d : ℕ) :
    ((blockOrCompl B b).val.map fun a => laurentVar O (i, a)).esymm d ∈ BlockInvariantSubalgebra O B := by
  intro w hw
  have := esymm_hom (weylLaurentAction O w).toRingHom ((blockOrCompl B b).val.map fun a => laurentVar O (i, a)) d
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
  rw [this, Multiset.map_map]
  congr 1
  conv_rhs => rw [← blk_adm hw i b]
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun a _ => by simp [t_act, smul_pair]

theorem phiL_mem_blockInvariantSubalgebra (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ) (x : Fin q × Bool × Fin (N + 1)) :
    blockEsymmSub B τ x ∈ BlockInvariantSubalgebra O B :=
  Subalgebra.sub_mem _ (esymm_mem B x.1 x.2.1 x.2.2) (Subalgebra.algebraMap_mem _ _)

end WeylRelabelSymmetricInvariants
end Classicality
end
end
