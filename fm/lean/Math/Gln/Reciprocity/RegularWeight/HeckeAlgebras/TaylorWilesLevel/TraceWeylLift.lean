import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.TraceCharacterisation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.ConjugatePlacesInclusion
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.RestrictionAndNorms
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.TranslationRepresentation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TraceRelations.DoubleCosetSystems
section

namespace Classicality
namespace TraceIdentityFromHecke
theorem trKey_of (hH : TraceHeckeCompatibility.TraceHeckeIdentity) : TracePreservingOperators.TrKey := TraceHeckeCompatibility.asm DoubleCosetTranslateLift.weyLift hH
theorem doubleCosetCardCongruentOne_holds : CosetCountStatement.DoubleCosetCardCongruentOne := CosetCountProof.doubleCosetCardCongruentOne₂
end TraceIdentityFromHecke
end Classicality
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TraceRepresentativeProperties
open T TraceMapCharacterisation
def TrRep : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
  ∀ n, ∃ Y, TraceMapCharacterisation.IsRep Λ₂ m n Y
def TrIn : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
  ∀ n X Y, TraceMapCharacterisation.IsRep Λ₂ m n Y → ∀ x₂, ∃ x, (∀ z, Pk.e n X x z = TraceMapCharacterisation.xc hD J n X (TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) z))
def TrOnto : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
  ∀ n X Y, TraceMapCharacterisation.IsRep Λ₂ m n Y → ∀ x, ∃ x₂, (∀ z, Pk.e n X x z = TraceMapCharacterisation.xc hD J n X (TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) z))
def TraceIndepOfRepresentatives : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
  ∀ n X Y Y', TraceMapCharacterisation.IsRep Λ₂ m n Y → TraceMapCharacterisation.IsRep Λ₂ m n Y' → ∀ x₂ z,
    TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) z = TraceMapCharacterisation.trZ 𝒬₂ n Y' (Pk₂.e n X x₂) z
def TrKer : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
  ∀ n X Y, TraceMapCharacterisation.IsRep Λ₂ m n Y → ∀ x₂ x, eliminationClass Pk₂.hE n X x₂ = 0 →
    (∀ z, Pk.e n X x z = TraceMapCharacterisation.xc hD J n X (TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) z)) → eliminationClass Pk.hE n X x = 0
def TrDn : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
  ∀ n X Y, TraceMapCharacterisation.IsRep Λ₂ m n Y → ∀ x₂ x, (∃ v₂, Pk₂.i n X v₂ = eliminationClass Pk₂.hE n X x₂) →
    (∀ z, Pk.e n X x z = TraceMapCharacterisation.xc hD J n X (TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) z)) → ∃ v, Pk.i n X v = eliminationClass Pk.hE n X x
def TrUp : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
  ∀ n X Y, TraceMapCharacterisation.IsRep Λ₂ m n Y → ∀ x x₂,
    ∑ w, Pk.s n w X (eliminationClass Pk.hE n X x) = 0 → (∀ z, Pk.e n X x z = TraceMapCharacterisation.xc hD J n X (TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) z)) → ∑ w, Pk₂.s n w X (eliminationClass Pk₂.hE n X x₂) = 0
end TraceRepresentativeProperties
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace TraceDownConstruction
open T
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A}
  {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} {c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m}
  (hD : IsDbl Λ Λ₂) (Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂)

theorem cast_sub (X : ModuleCat.{0} A) : ∀ (k k' : ℕ) (e : k = k') (a b : (moduleReductionFunctor (J ^ k)).obj X),
    cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) e) (a - b) =
      cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) e) a - cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) e) b := by
  rintro k _ rfl a b; rfl
theorem cast_add (X : ModuleCat.{0} A) : ∀ (k k' : ℕ) (e : k = k') (a b : (moduleReductionFunctor (J ^ k)).obj X),
    cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) e) (a + b) =
      cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) e) a + cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) e) b := by
  rintro k _ rfl a b; rfl
theorem coefficientComparison_sub (n : ℕ) (X : ModuleCat.{0} A) (a b : CoefficientReduction Λ₂ J n X) :
    TraceMapCharacterisation.xc hD J n X (a - b) = TraceMapCharacterisation.xc hD J n X a - TraceMapCharacterisation.xc hD J n X b := by
  unfold TraceMapCharacterisation.xc; exact cast_sub X _ _ (congrFun hD.κ n) a b
theorem coefficientComparison_map_add (n : ℕ) (X : ModuleCat.{0} A) (a b : CoefficientReduction Λ₂ J n X) :
    TraceMapCharacterisation.xc hD J n X (a + b) = TraceMapCharacterisation.xc hD J n X a + TraceMapCharacterisation.xc hD J n X b := by
  unfold TraceMapCharacterisation.xc; exact cast_add X _ _ (congrFun hD.κ n) a b
def IsTraceOf₂ (n : ℕ) (X : ModuleCat.{0} A) (Y : Finset (GQ (Λ₂.w n) m)) (x : ((Pk.𝒞.F n).obj X).V) (x₂ : ((Pk₂.𝒞.F n).obj X).V) : Prop :=
  ∀ z, Pk.e n X x z = TraceMapCharacterisation.xc hD J n X (TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) z)
variable {hD Pk Pk₂}
theorem isTraceOf_sub {n : ℕ} {X : ModuleCat.{0} A} {Y} {x x' x₂ x₂'} (h₁ : IsTraceOf₂ hD Pk Pk₂ n X Y x x₂) (h₂ : IsTraceOf₂ hD Pk Pk₂ n X Y x' x₂') :
    IsTraceOf₂ hD Pk Pk₂ n X Y (x - x') (x₂ - x₂') := by
  intro z
  rw [map_sub, Pi.sub_apply, h₁ z, h₂ z, ← coefficientComparison_sub]
  congr 1
  simp only [TraceMapCharacterisation.trZ, map_sub, Pi.sub_apply, Finset.sum_sub_distrib]
theorem isTraceOf_add {n : ℕ} {X : ModuleCat.{0} A} {Y} {x x' x₂ x₂'} (h₁ : IsTraceOf₂ hD Pk Pk₂ n X Y x x₂) (h₂ : IsTraceOf₂ hD Pk Pk₂ n X Y x' x₂') :
    IsTraceOf₂ hD Pk Pk₂ n X Y (x + x') (x₂ + x₂') := by
  intro z
  rw [map_add, Pi.add_apply, h₁ z, h₂ z, ← coefficientComparison_map_add]
  congr 1
  simp only [TraceMapCharacterisation.trZ, map_add, Pi.add_apply, Finset.sum_add_distrib]
theorem isTraceOf_congr {n : ℕ} {X : ModuleCat.{0} A} {Y Y'} {x x₂}
    (hY : ∀ z, TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) z = TraceMapCharacterisation.trZ 𝒬₂ n Y' (Pk₂.e n X x₂) z) (h : IsTraceOf₂ hD Pk Pk₂ n X Y x x₂) :
    IsTraceOf₂ hD Pk Pk₂ n X Y' x x₂ := fun z => (h z).trans (by rw [hY z])
variable (hD Pk Pk₂)
theorem sub₁ (n : ℕ) (X : ModuleCat.{0} A) (a b) : eliminationClass Pk.hE n X (a - b) = eliminationClass Pk.hE n X a - eliminationClass Pk.hE n X b :=
  map_sub (QuotientClassAdditivity.classAddHom Pk.hE n X) a b
theorem sub₂ (n : ℕ) (X : ModuleCat.{0} A) (a b) : eliminationClass Pk₂.hE n X (a - b) = eliminationClass Pk₂.hE n X a - eliminationClass Pk₂.hE n X b :=
  map_sub (QuotientClassAdditivity.classAddHom Pk₂.hE n X) a b
theorem add₂ (n : ℕ) (X : ModuleCat.{0} A) (a b) : eliminationClass Pk₂.hE n X (a + b) = eliminationClass Pk₂.hE n X a + eliminationClass Pk₂.hE n X b :=
  map_add (QuotientClassAdditivity.classAddHom Pk₂.hE n X) a b
theorem add₁ (n : ℕ) (X : ModuleCat.{0} A) (a b) : eliminationClass Pk.hE n X (a + b) = eliminationClass Pk.hE n X a + eliminationClass Pk.hE n X b :=
  map_add (QuotientClassAdditivity.classAddHom Pk.hE n X) a b
def TraceDefiningProperty (n : ℕ) (X : ModuleCat.{0} A) (v₂ : ((Pk₂.𝒟.F n).obj X).V) (v : ((Pk.𝒟.F n).obj X).V) : Prop :=
  ∀ Y x₂ x, TraceMapCharacterisation.IsRep Λ₂ m n Y → Pk₂.i n X v₂ = eliminationClass Pk₂.hE n X x₂ → IsTraceOf₂ hD Pk Pk₂ n X Y x x₂ → Pk.i n X v = eliminationClass Pk.hE n X x
def SpU (n : ℕ) (X : ModuleCat.{0} A) (v : ((Pk.𝒟.F n).obj X).V) (v₂ : ((Pk₂.𝒟.F n).obj X).V) : Prop :=
  ∀ Y x x₂, TraceMapCharacterisation.IsRep Λ₂ m n Y → Pk.i n X v = ∑ w, Pk.s n w X (eliminationClass Pk.hE n X x) →
    IsTraceOf₂ hD Pk Pk₂ n X Y x x₂ → Pk₂.i n X v₂ = ∑ w, Pk₂.s n w X (eliminationClass Pk₂.hE n X x₂)
theorem exD (R : ∀ n, ∃ Y, TraceMapCharacterisation.IsRep Λ₂ m n Y)
    (In : ∀ n X Y, TraceMapCharacterisation.IsRep Λ₂ m n Y → ∀ x₂, ∃ x, IsTraceOf₂ hD Pk Pk₂ n X Y x x₂)
    (Yi : ∀ n X Y Y', TraceMapCharacterisation.IsRep Λ₂ m n Y → TraceMapCharacterisation.IsRep Λ₂ m n Y' → ∀ x₂ z,
      TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) z = TraceMapCharacterisation.trZ 𝒬₂ n Y' (Pk₂.e n X x₂) z)
    (Ke : ∀ n X Y, TraceMapCharacterisation.IsRep Λ₂ m n Y → ∀ x₂ x, eliminationClass Pk₂.hE n X x₂ = 0 → IsTraceOf₂ hD Pk Pk₂ n X Y x x₂ → eliminationClass Pk.hE n X x = 0)
    (Dn : ∀ n X Y, TraceMapCharacterisation.IsRep Λ₂ m n Y → ∀ x₂ x, (∃ v₂, Pk₂.i n X v₂ = eliminationClass Pk₂.hE n X x₂) → IsTraceOf₂ hD Pk Pk₂ n X Y x x₂ →
      ∃ v, Pk.i n X v = eliminationClass Pk.hE n X x) (n : ℕ) (X : ModuleCat.{0} A) (v₂ : ((Pk₂.𝒟.F n).obj X).V) :
    ∃ v, TraceDefiningProperty hD Pk Pk₂ n X v₂ v := by
  obtain ⟨Y₀, hY₀⟩ := R n
  obtain ⟨x₂₀, hx₂₀⟩ := QuotientClassAdditivity.cls_surj Pk₂.hE n X (Pk₂.i n X v₂)
  obtain ⟨x₀, hx₀⟩ := In n X Y₀ hY₀ x₂₀
  obtain ⟨v, hv⟩ := Dn n X Y₀ hY₀ x₂₀ x₀ ⟨v₂, hx₂₀.symm⟩ hx₀
  refine ⟨v, fun Y x₂ x hY h1 h2 => ?_⟩
  have h3 := isTraceOf_sub (isTraceOf_congr (Yi n X Y Y₀ hY hY₀ x₂) h2) hx₀
  have h4 := Ke n X Y₀ hY₀ _ _ (by rw [sub₂, ← h1, hx₂₀, sub_self]) h3
  rw [sub₁, sub_eq_zero] at h4
  rw [hv, h4]
theorem addD (R : ∀ n, ∃ Y, TraceMapCharacterisation.IsRep Λ₂ m n Y)
    (In : ∀ n X Y, TraceMapCharacterisation.IsRep Λ₂ m n Y → ∀ x₂, ∃ x, IsTraceOf₂ hD Pk Pk₂ n X Y x x₂) (n : ℕ) (X : ModuleCat.{0} A)
    (f : ((Pk₂.𝒟.F n).obj X).V → ((Pk.𝒟.F n).obj X).V) (hf : ∀ v₂, TraceDefiningProperty hD Pk Pk₂ n X v₂ (f v₂)) (a b) :
    f (a + b) = f a + f b := by
  apply Pk.hD.inj n X
  obtain ⟨Y₀, hY₀⟩ := R n
  obtain ⟨xa₂, ha₂⟩ := QuotientClassAdditivity.cls_surj Pk₂.hE n X (Pk₂.i n X a)
  obtain ⟨xb₂, hb₂⟩ := QuotientClassAdditivity.cls_surj Pk₂.hE n X (Pk₂.i n X b)
  obtain ⟨xa, ha⟩ := In n X Y₀ hY₀ xa₂
  obtain ⟨xb, hb⟩ := In n X Y₀ hY₀ xb₂
  have h12 : Pk₂.i n X (a + b) = eliminationClass Pk₂.hE n X (xa₂ + xb₂) := by
    rw [(Pk₂.i n X).map_add, add₂, ha₂, hb₂]
  rw [(Pk.i n X).map_add, hf (a + b) Y₀ _ _ hY₀ h12 (isTraceOf_add ha hb), hf a Y₀ _ _ hY₀ ha₂.symm ha,
    hf b Y₀ _ _ hY₀ hb₂.symm hb, add₁]
theorem exU (R : ∀ n, ∃ Y, TraceMapCharacterisation.IsRep Λ₂ m n Y)
    (On : ∀ n X Y, TraceMapCharacterisation.IsRep Λ₂ m n Y → ∀ x, ∃ x₂, IsTraceOf₂ hD Pk Pk₂ n X Y x x₂)
    (Yi : ∀ n X Y Y', TraceMapCharacterisation.IsRep Λ₂ m n Y → TraceMapCharacterisation.IsRep Λ₂ m n Y' → ∀ x₂ z,
      TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) z = TraceMapCharacterisation.trZ 𝒬₂ n Y' (Pk₂.e n X x₂) z)
    (Up : ∀ n X Y, TraceMapCharacterisation.IsRep Λ₂ m n Y → ∀ x x₂, ∑ w, Pk.s n w X (eliminationClass Pk.hE n X x) = 0 → IsTraceOf₂ hD Pk Pk₂ n X Y x x₂ →
      ∑ w, Pk₂.s n w X (eliminationClass Pk₂.hE n X x₂) = 0) (n : ℕ) (X : ModuleCat.{0} A) (v : ((Pk.𝒟.F n).obj X).V) :
    ∃ v₂, SpU hD Pk Pk₂ n X v v₂ := by
  obtain ⟨Y₀, hY₀⟩ := R n
  obtain ⟨u, hu⟩ := (Pk.hD.rng n X (Pk.i n X v)).1 ⟨v, rfl⟩
  obtain ⟨x₀, hx₀⟩ := QuotientClassAdditivity.cls_surj Pk.hE n X u
  obtain ⟨x₂₀, hx₂₀⟩ := On n X Y₀ hY₀ x₀
  obtain ⟨v₂, hv₂⟩ := (Pk₂.hD.rng n X (∑ w, Pk₂.s n w X (eliminationClass Pk₂.hE n X x₂₀))).2 ⟨_, rfl⟩
  refine ⟨v₂, fun Y x x₂ hY h1 h2 => ?_⟩
  have h3 := isTraceOf_sub (isTraceOf_congr (Yi n X Y Y₀ hY hY₀ x₂) h2) hx₂₀
  have h5 : ∑ w, Pk.s n w X (eliminationClass Pk.hE n X (x - x₀)) = 0 := by
    rw [sub₁, Finset.sum_congr rfl (fun w _ => (Pk.s n w X).map_sub _ _), Finset.sum_sub_distrib, ← h1, hx₀, hu, sub_self]
  have h4 := Up n X Y₀ hY₀ _ _ h5 h3
  rw [sub₂, Finset.sum_congr rfl (fun w _ => (Pk₂.s n w X).map_sub _ _), Finset.sum_sub_distrib, sub_eq_zero] at h4
  rw [hv₂, h4]
set_option maxHeartbeats 1000000 in
theorem addU (R : ∀ n, ∃ Y, TraceMapCharacterisation.IsRep Λ₂ m n Y)
    (On : ∀ n X Y, TraceMapCharacterisation.IsRep Λ₂ m n Y → ∀ x, ∃ x₂, IsTraceOf₂ hD Pk Pk₂ n X Y x x₂) (n : ℕ) (X : ModuleCat.{0} A)
    (g : ((Pk.𝒟.F n).obj X).V → ((Pk₂.𝒟.F n).obj X).V) (hg : ∀ v, SpU hD Pk Pk₂ n X v (g v)) (a b) :
    g (a + b) = g a + g b := by
  apply Pk₂.hD.inj n X
  obtain ⟨Y₀, hY₀⟩ := R n
  obtain ⟨ua, hua⟩ := (Pk.hD.rng n X (Pk.i n X a)).1 ⟨a, rfl⟩
  obtain ⟨ub, hub⟩ := (Pk.hD.rng n X (Pk.i n X b)).1 ⟨b, rfl⟩
  obtain ⟨xa, hxa⟩ := QuotientClassAdditivity.cls_surj Pk.hE n X ua
  obtain ⟨xb, hxb⟩ := QuotientClassAdditivity.cls_surj Pk.hE n X ub
  obtain ⟨xa₂, ha⟩ := On n X Y₀ hY₀ xa
  obtain ⟨xb₂, hb⟩ := On n X Y₀ hY₀ xb
  have ea : Pk.i n X a = ∑ w, Pk.s n w X (eliminationClass Pk.hE n X xa) := by rw [hxa, hua]
  have eb : Pk.i n X b = ∑ w, Pk.s n w X (eliminationClass Pk.hE n X xb) := by rw [hxb, hub]
  have eab : Pk.i n X (a + b) = ∑ w, Pk.s n w X (eliminationClass Pk.hE n X (xa + xb)) := by
    rw [(Pk.i n X).map_add, ea, eb, add₁]
    simp only [map_add, Finset.sum_add_distrib]
  rw [(Pk₂.i n X).map_add, hg (a + b) Y₀ _ _ hY₀ eab (isTraceOf_add ha hb), hg a Y₀ _ _ hY₀ ea ha, hg b Y₀ _ _ hY₀ eb hb, add₂]
  simp only [map_add, Finset.sum_add_distrib]
theorem core (R : ∀ n, ∃ Y, TraceMapCharacterisation.IsRep Λ₂ m n Y)
    (In : ∀ n X Y, TraceMapCharacterisation.IsRep Λ₂ m n Y → ∀ x₂, ∃ x, IsTraceOf₂ hD Pk Pk₂ n X Y x x₂)
    (On : ∀ n X Y, TraceMapCharacterisation.IsRep Λ₂ m n Y → ∀ x, ∃ x₂, IsTraceOf₂ hD Pk Pk₂ n X Y x x₂)
    (Yi : ∀ n X Y Y', TraceMapCharacterisation.IsRep Λ₂ m n Y → TraceMapCharacterisation.IsRep Λ₂ m n Y' → ∀ x₂ z,
      TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) z = TraceMapCharacterisation.trZ 𝒬₂ n Y' (Pk₂.e n X x₂) z)
    (Ke : ∀ n X Y, TraceMapCharacterisation.IsRep Λ₂ m n Y → ∀ x₂ x, eliminationClass Pk₂.hE n X x₂ = 0 → IsTraceOf₂ hD Pk Pk₂ n X Y x x₂ → eliminationClass Pk.hE n X x = 0)
    (Dn : ∀ n X Y, TraceMapCharacterisation.IsRep Λ₂ m n Y → ∀ x₂ x, (∃ v₂, Pk₂.i n X v₂ = eliminationClass Pk₂.hE n X x₂) → IsTraceOf₂ hD Pk Pk₂ n X Y x x₂ →
      ∃ v, Pk.i n X v = eliminationClass Pk.hE n X x)
    (Up : ∀ n X Y, TraceMapCharacterisation.IsRep Λ₂ m n Y → ∀ x x₂, ∑ w, Pk.s n w X (eliminationClass Pk.hE n X x) = 0 → IsTraceOf₂ hD Pk Pk₂ n X Y x x₂ →
      ∑ w, Pk₂.s n w X (eliminationClass Pk₂.hE n X x₂) = 0) :
    ∃ τ τ', TraceMapCharacterisation.IsTr hD Pk Pk₂ τ τ' := by
  choose f hf using exD hD Pk Pk₂ R In Yi Ke Dn
  choose g hg using exU hD Pk Pk₂ R On Yi Up
  exact ⟨fun n X => AddMonoidHom.mk' (g n X) (addU hD Pk Pk₂ R On n X (g n X) (hg n X)),
    fun n X => AddMonoidHom.mk' (f n X) (addD hD Pk Pk₂ R In n X (f n X) (hf n X)),
    { rep := R
      tr := fun n X Y hY x₂ => In n X Y hY x₂
      onto := fun n X Y hY x => On n X Y hY x
      dn := fun n X Y hY v₂ x₂ x h1 h2 => hf n X v₂ Y x₂ x hY h1 h2
      up := fun n X Y hY v x x₂ h1 h2 => hg n X v Y x x₂ hY h1 h2 }⟩
end
open TraceRepresentativeProperties in
theorem asm (h₁ : TrRep) (h₂ : TrIn) (h₃ : TrOnto) (h₄ : TraceIndepOfRepresentatives) (h₅ : TrKer) (h₆ : TrDn) (h₇ : TrUp) : TraceMapCharacterisation.TrEx := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
  exact core hD Pk Pk₂
    (h₁ L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc)
    (h₂ L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc)
    (h₃ L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc)
    (h₄ L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc)
    (h₅ L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc)
    (h₆ L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc)
    (h₇ L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc)
end TraceDownConstruction
end Classicality
end
end
section

open NormFunctor (MaximalCompactAtQ IwahoriPowerSubgroupPi GQ)
open CharactersWithLocalConditions (Fld)
open NumberField
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace TraceRepresentativeIndependence
section
variable {L : Fld} [NumberField L] [IsCMField L] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ₂ : AuxiliaryLocalData L l (q + q) U} (n : ℕ)

def qc : GQ (Λ₂.w n) m →* GQ (Λ₂.w n) m where
  toFun x j := if (j : ℕ) < q then 1 else x j
  map_one' := by funext j; by_cases h : (j : ℕ) < q <;> simp [h]
  map_mul' x y := by funext j; by_cases h : (j : ℕ) < q <;> simp [h]

def Adm (a : GQ (Λ₂.w n) m) : Prop :=
  a ∈ MaximalCompactAtQ (Λ₂.w n) m ∧ ∀ j : Fin (q + q), (j : ℕ) < q → a j ∈ NormFunctor.IwahoriPowerSubgroup (Λ₂.w n j) m (l ^ n)

theorem mem_maximalCompactPi_iff {x : GQ (Λ₂.w n) m} : x ∈ MaximalCompactAtQ (Λ₂.w n) m ↔ ∀ j, x j ∈ TameTaylorWilesSystems.Kx (Λ₂.w n j) m := by
  simp [Subgroup.mem_pi]
theorem mem_iwahoriPowerSubgroupPi_iff {x : GQ (Λ₂.w n) m} : x ∈ IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n) ↔ ∀ j, x j ∈ NormFunctor.IwahoriPowerSubgroup (Λ₂.w n j) m (l ^ n) := by
  simp [Subgroup.mem_pi]

theorem adm_inv {a : GQ (Λ₂.w n) m} (ha : Adm n a) : Adm n a⁻¹ :=
  ⟨inv_mem ha.1, fun j hj => by simpa using inv_mem (ha.2 j hj)⟩

theorem one_at {x : GQ (Λ₂.w n) m} (hx : ∀ i, x (Fin.castAdd q i) = 1) (j : Fin (q + q)) (hj : (j : ℕ) < q) : x j = 1 := by
  have := hx (Fin.castLT j hj)
  rwa [Fin.castAdd_castLT] at this

theorem ex_rel {Y : Finset (GQ (Λ₂.w n) m)} (hY : TraceMapCharacterisation.IsRep Λ₂ m n Y) {a : GQ (Λ₂.w n) m} (ha : Adm n a)
    {y : GQ (Λ₂.w n) m} (hy : y ∈ MaximalCompactAtQ (Λ₂.w n) m ∧ ∀ i, y (Fin.castAdd q i) = 1) :
    ∃ y' ∈ Y, y'⁻¹ * a⁻¹ * y ∈ IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n) := by
  have hK : qc n (a⁻¹ * y) ∈ MaximalCompactAtQ (Λ₂.w n) m := (mem_maximalCompactPi_iff n).2 fun j => by
    by_cases h : (j : ℕ) < q
    · simp [qc, h]
    · simpa [qc, h] using mul_mem (inv_mem ((mem_maximalCompactPi_iff n).1 ha.1 j)) ((mem_maximalCompactPi_iff n).1 hy.1 j)
  have h1 : ∀ i, qc n (a⁻¹ * y) (Fin.castAdd q i) = 1 := fun i => by simp [qc]
  obtain ⟨y', ⟨hy'Y, hy'⟩, -⟩ := hY.2 _ hK h1
  refine ⟨y', hy'Y, (mem_iwahoriPowerSubgroupPi_iff n).2 fun j => ?_⟩
  by_cases hj : (j : ℕ) < q
  · rw [Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, Pi.inv_apply, one_at n (hY.1 y' hy'Y).2 j hj, one_at n hy.2 j hj]
    simpa using inv_mem (ha.2 j hj)
  · have := (mem_iwahoriPowerSubgroupPi_iff n).1 hy' j
    simpa [qc, hj, mul_assoc] using this

theorem uq {Y : Finset (GQ (Λ₂.w n) m)} (hY : TraceMapCharacterisation.IsRep Λ₂ m n Y) {y₁ y₂ : GQ (Λ₂.w n) m} (h₁ : y₁ ∈ Y) (h₂ : y₂ ∈ Y)
    (h : y₁⁻¹ * y₂ ∈ IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) : y₁ = y₂ := by
  obtain ⟨y, -, hu⟩ := hY.2 y₁ (hY.1 y₁ h₁).1 (hY.1 y₁ h₁).2
  have a₁ := hu y₁ ⟨h₁, by rw [inv_mul_cancel]; exact one_mem _⟩
  have a₂ := hu y₂ ⟨h₂, by have := inv_mem h; rwa [mul_inv_rev, inv_inv] at this⟩
  rw [a₁, a₂]
end
section
variable {L : Fld} [NumberField L] [IsCMField L] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ₂ : AuxiliaryLocalData L l (q + q) U} (n : ℕ)
  {ℋ Z V : Type} [Group ℋ] [MulAction ℋ Z] [AddCommMonoid V] (𝒬₂ : GlobalLevelData Λ₂ m ℋ)
theorem sum_eq {Y Y' : Finset (GQ (Λ₂.w n) m)} (hY : TraceMapCharacterisation.IsRep Λ₂ m n Y) (hY' : TraceMapCharacterisation.IsRep Λ₂ m n Y') {g : ℋ}
    (hg : g ∈ 𝒬₂.K) (ha : Adm n ((𝒬₂.D n).p g)) (f : Z → V)
    (hf : ∀ k ∈ (𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)), ∀ z, f (k • z) = f z) (z : Z) :
    ∑ y ∈ Y, f (((𝒬₂.D n).j y)⁻¹ • g • z) = ∑ y ∈ Y', f (((𝒬₂.D n).j y)⁻¹ • z) := by
  have hφ : ∀ y ∈ Y, ∃ y' ∈ Y', y'⁻¹ * ((𝒬₂.D n).p g)⁻¹ * y ∈ IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n) :=
    fun y hy => ex_rel n hY' ha (hY.1 y hy)
  have hψ : ∀ y' ∈ Y', ∃ y ∈ Y, y⁻¹ * ((𝒬₂.D n).p g)⁻¹⁻¹ * y' ∈ IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n) :=
    fun y hy => ex_rel n hY (adm_inv n ha) (hY'.1 y hy)
  let φ : GQ (Λ₂.w n) m → GQ (Λ₂.w n) m := fun y =>
    if h : ∃ y' ∈ Y', y'⁻¹ * ((𝒬₂.D n).p g)⁻¹ * y ∈ IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n) then h.choose else 1
  let ψ : GQ (Λ₂.w n) m → GQ (Λ₂.w n) m := fun y' =>
    if h : ∃ y ∈ Y, y⁻¹ * ((𝒬₂.D n).p g)⁻¹⁻¹ * y' ∈ IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n) then h.choose else 1
  have hφ' : ∀ y ∈ Y, φ y ∈ Y' ∧ (φ y)⁻¹ * ((𝒬₂.D n).p g)⁻¹ * y ∈ IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n) := fun y hy => by
    simp only [φ, dif_pos (hφ y hy)]; exact (hφ y hy).choose_spec
  have hψ' : ∀ y' ∈ Y', ψ y' ∈ Y ∧ (ψ y')⁻¹ * ((𝒬₂.D n).p g)⁻¹⁻¹ * y' ∈ IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n) := fun y hy => by
    simp only [ψ, dif_pos (hψ y hy)]; exact (hψ y hy).choose_spec
  refine Finset.sum_nbij' φ ψ (fun y hy => (hφ' y hy).1) (fun y hy => (hψ' y hy).1) (fun y hy => ?_) (fun y hy => ?_)
    (fun y hy => ?_)
  · have h1 := (hψ' _ (hφ' y hy).1).2
    have h2 := (hφ' y hy).2
    exact uq n hY (hψ' _ (hφ' y hy).1).1 hy (by simpa [mul_assoc] using mul_mem h1 h2)
  · have h1 := (hφ' _ (hψ' y hy).1).2
    have h2 := (hψ' y hy).2
    exact uq n hY' (hφ' _ (hψ' y hy).1).1 hy (by simpa [mul_assoc] using mul_mem h1 h2)
  · obtain ⟨hy'Y, hrel⟩ := hφ' y hy
    have hkL : ((𝒬₂.D n).j (φ y))⁻¹ * g⁻¹ * (𝒬₂.D n).j y ∈ (𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) := by
      unfold NormFunctor.HyperspecialFactorData.lev
      rw [Subgroup.mem_inf, Subgroup.mem_comap]
      refine ⟨mul_mem (mul_mem (inv_mem ((𝒬₂.D n).jK _ (hY'.1 _ hy'Y).1)) (inv_mem hg)) ((𝒬₂.D n).jK _ (hY.1 y hy).1), ?_⟩
      rw [map_mul, map_mul, map_inv, map_inv, (𝒬₂.D n).pj, (𝒬₂.D n).pj]
      exact hrel
    rw [← hf _ (inv_mem hkL) (((𝒬₂.D n).j (φ y))⁻¹ • z), smul_smul, smul_smul]
    congr 2
    group
end
section
open T
theorem traceIndepOfRepresentatives_holds : TraceRepresentativeProperties.TraceIndepOfRepresentatives := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
    n X Y Y' hY hY' x₂ z
  have h1 : Adm n ((𝒬₂.D n).p 1) := by
    rw [map_one]; exact ⟨one_mem _, fun j _ => one_mem _⟩
  have := sum_eq n 𝒬₂ hY hY' (one_mem _) h1 (Pk₂.e n X x₂) ((Pk₂.hC.rng n X _).1 ⟨x₂, rfl⟩) z
  unfold TraceMapCharacterisation.trZ
  rw [← this]
  simp only [one_smul]
end
end TraceRepresentativeIndependence
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open NormFunctor (MaximalCompactAtQ IwahoriPowerSubgroupPi GQ LvJ)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace TraceLevelInvariance
open T TraceRepresentativeIndependence
section
variable {L : Fld} [NumberField L] [IsCMField L] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {Jl : LvJ L m} {ix₂ : ∀ n, 𝒬₂.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool}
theorem tr_w {k : GLa L m} {M : ℕ} : ∀ {w w' : AdelicSymplecticBasics.Pl L} (e : w = w'), ArithmeticGroupCohomology.localComponentGL w k ∈ NormFunctor.IwahoriPowerSubgroup w m M → ArithmeticGroupCohomology.localComponentGL w' k ∈ NormFunctor.IwahoriPowerSubgroup w' m M := by
  rintro _ _ rfl h; exact h
theorem proj_mem_maximalCompact (hG₂ : GeneralLinearGlobalData 𝒬₂ Jl ix₂) (n : ℕ) {k : GLa L m} (hk : k ∈ 𝒬₂.K) (j) : (𝒬₂.D n).p k j ∈ TameTaylorWilesSystems.Kx (Λ₂.w n j) m := by
  rw [hG₂.proj, ← NormFunctor.LocalComponentCommutation.integralGL_eq_Kx]
  rw [hG₂.K] at hk
  unfold NormFunctor.levelAwayFromPrime ArithmeticGroupCohomology.prodGL at hk
  have := Subgroup.mem_iInf.1 hk (Λ₂.w n j)
  rw [Subgroup.mem_comap] at this
  dsimp only at this
  rw [if_neg (hG₂.off n j).1, (hG₂.off n j).2] at this
  exact this
end
theorem traceRepresentativeProperty_holds : TraceRepresentativeProperties.TrIn := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
    n X Y hY x₂
  have key : ∀ k ∈ (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)), ∀ z,
      TraceMapCharacterisation.xc hD J n X (TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) (k • z)) = TraceMapCharacterisation.xc hD J n X (TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) z) := by
    intro k hk z
    unfold NormFunctor.HyperspecialFactorData.lev at hk
    rw [Subgroup.mem_inf, Subgroup.mem_comap] at hk
    have hk₂ : k ∈ 𝒬₂.K := by rw [hG₂.K, ← hG.K]; exact hk.1
    have ha : Adm n ((𝒬₂.D n).p k) := ⟨(mem_maximalCompactPi_iff n).2 fun j => proj_mem_maximalCompact hG₂ n hk₂ j, fun j hj => by
      rw [hG₂.proj]
      have hi := (Subgroup.mem_pi _).1 hk.2 (Fin.castLT j hj) (Set.mem_univ _)
      rw [hG.proj] at hi
      obtain ⟨e, -⟩ := hD.fst n (Fin.castLT j hj)
      rw [Fin.castAdd_castLT] at e
      exact tr_w e hi⟩
    congr 1
    exact sum_eq n 𝒬₂ hY hY hk₂ ha _ ((Pk₂.hC.rng n X _).1 ⟨x₂, rfl⟩) z
  obtain ⟨x, hx⟩ := (Pk.hC.rng n X (fun z => TraceMapCharacterisation.xc hD J n X (TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X x₂) z))).2 key
  exact ⟨x, fun z => congrFun hx z⟩
end TraceLevelInvariance
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open NormFunctor (MaximalCompactAtQ IwahoriPowerSubgroupPi GQ LvJ)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace TraceRepresentativeExistence
open T
section
variable {L : Fld} [NumberField L] [IsCMField L] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ₂ : AuxiliaryLocalData L l (q + q) U} (n : ℕ)
def MaximalCompactTrivialAtAuxiliary : Subgroup (GQ (Λ₂.w n) m) := MaximalCompactAtQ (Λ₂.w n) m ⊓ Subgroup.pi (Set.range (Fin.castAdd q)) fun _ => ⊥
theorem mem_maximalCompactTrivialAtAuxiliary_iff {x : GQ (Λ₂.w n) m} : x ∈ MaximalCompactTrivialAtAuxiliary n ↔ x ∈ MaximalCompactAtQ (Λ₂.w n) m ∧ ∀ i, x (Fin.castAdd q i) = 1 := by
  unfold MaximalCompactTrivialAtAuxiliary
  rw [Subgroup.mem_inf, Subgroup.mem_pi]
  refine and_congr Iff.rfl ⟨fun h i => Subgroup.mem_bot.1 (h _ ⟨i, rfl⟩), ?_⟩
  rintro h _ ⟨i, rfl⟩
  exact Subgroup.mem_bot.2 (h i)
theorem rep_of (hf : Finite (MaximalCompactAtQ (Λ₂.w n) m ⧸ TameTaylorWilesSystems.cap (MaximalCompactAtQ (Λ₂.w n) m) (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) 1)) :
    ∃ Y, TraceMapCharacterisation.IsRep Λ₂ m n Y := by
  have hc : (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)).map (MulAut.conj (1 : GQ (Λ₂.w n) m)).toMonoidHom = IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n) := by
    ext x; simp
  rw [TameTaylorWilesSystems.cap, hc] at hf
  have hf' : Finite (MaximalCompactTrivialAtAuxiliary n ⧸ (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)).subgroupOf (MaximalCompactTrivialAtAuxiliary n)) :=
    Finite.of_injective _ (Subgroup.quotientSubgroupOfEmbeddingOfLE (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) (inf_le_left : MaximalCompactTrivialAtAuxiliary n ≤ _)).injective
  have := Fintype.ofFinite (MaximalCompactTrivialAtAuxiliary n ⧸ (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)).subgroupOf (MaximalCompactTrivialAtAuxiliary n))
  refine ⟨Finset.univ.image fun c : MaximalCompactTrivialAtAuxiliary n ⧸ (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)).subgroupOf (MaximalCompactTrivialAtAuxiliary n) => ((Quotient.out c : MaximalCompactTrivialAtAuxiliary n) : GQ (Λ₂.w n) m),
    fun y hy => ?_, fun k hk hk1 => ?_⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy
    exact (mem_maximalCompactTrivialAtAuxiliary_iff n).1 (Quotient.out c).2
  · let kk : MaximalCompactTrivialAtAuxiliary n := ⟨k, (mem_maximalCompactTrivialAtAuxiliary_iff n).2 ⟨hk, hk1⟩⟩
    refine ⟨((Quotient.out (QuotientGroup.mk kk : MaximalCompactTrivialAtAuxiliary n ⧸ (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)).subgroupOf (MaximalCompactTrivialAtAuxiliary n)) : MaximalCompactTrivialAtAuxiliary n) : GQ (Λ₂.w n) m),
      ⟨Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩, ?_⟩
    · have := QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk kk : MaximalCompactTrivialAtAuxiliary n ⧸ (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)).subgroupOf (MaximalCompactTrivialAtAuxiliary n)))
      rw [Subgroup.mem_subgroupOf] at this
      simpa [kk] using this
    · rintro y' ⟨hy', h⟩
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy'
      have : c = QuotientGroup.mk kk := by
        rw [← QuotientGroup.out_eq' c]
        exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (by simpa [kk] using h))
      rw [this]
end
theorem rep : TraceRepresentativeProperties.TrRep := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc n
  have hg : HeckeValueSums.Good 𝒬₂ J := ⟨hm, fun n => by
    have h0 : ((l ^ n : ℕ) : A ⧸ J ^ Λ₂.κ n) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk (J ^ Λ₂.κ n)), Ideal.Quotient.eq_zero_iff_mem, congrFun hD.κ n]
      rcases hκ n with h0 | h1
      · rw [h0, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
      · push_cast; exact h1
    show ((l ^ n : ℕ) : MvPolynomial (𝒬₂.I n) (A ⧸ J ^ Λ₂.κ n)) = 0
    rw [← MvPolynomial.C_eq_coe_nat, h0, map_zero]⟩
  exact rep_of n ((HeckeValueSums.hyp 𝒬₂ J PUnit hg n (ModuleCat.of A A)).exact.1 _ (by simp) _ (by simp) 1).1
end TraceRepresentativeExistence
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace AdelicLocalProjection
section
variable {L : Fld} [NumberField L] {m l q : ℕ} {U : Ultrafilter ℕ}

theorem glExt (g h : GLa L m) (H : ∀ w, localComponentGL w g = localComponentGL w h) : g = h := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  exact AutomorphicRepresentationsGL.ext_ev fun v => congrArg (fun x : GL (Fin m) _ => x.val a b) (H v)

theorem localEmbedding_projection_eq {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ m (GLa L m)} {Jl : LvJ L m} {ix} (hG : GeneralLinearGlobalData 𝒬 Jl ix) (n : ℕ) (g : GLa L m)
    (H : ∀ w', (∀ i, w' ≠ Λ.w n i) → localComponentGL w' g = 1) : (𝒬.D n).j ((𝒬.D n).p g) = g := by
  refine glExt _ _ fun w' => ?_
  by_cases hw : ∃ i, Λ.w n i = w'
  · obtain ⟨i, rfl⟩ := hw
    rw [← hG.proj n _ i, ← hG.proj n g i, (𝒬.D n).pj]
  · simp only [not_exists] at hw
    rw [hG.emb n _ w' (fun i h => hw i h.symm), H w' (fun i h => hw i h.symm)]
end
end AdelicLocalProjection
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace DoubleCosetSystemLemmas
theorem ext_holds : Ext := by
  intro L _ _ m l q U Λ Λ₂ 𝒬 𝒬₂ Jl ix ix₂ hG hG₂ hD n M
  have eN : ∀ z i, (𝒬₂.D n).p ((𝒬.D n).j z) (Fin.natAdd q i) = 1 := by
    intro z i
    rw [hG₂.proj]
    obtain ⟨h, -⟩ := hD.snd n i
    rw [← h]
    exact hG.emb n z _ (fun j => hD.sep n i j)
  refine ⟨(𝒬₂.D n).p.comp (𝒬.D n).j, fun z => ?_, fun z i => eN z i, fun x => ?_, fun z => ?_, fun s => ?_⟩
  · refine AdelicLocalProjection.localEmbedding_projection_eq hG₂ n _ fun w' hw => hG.emb n z w' fun i h => hw _ (h.trans (hD.fst n i).fst)
  · refine ⟨(𝒬.D n).p ((𝒬₂.D n).j x), fun i => ?_⟩
    show (𝒬₂.D n).p ((𝒬.D n).j ((𝒬.D n).p ((𝒬₂.D n).j x))) (Fin.castAdd q i) = x (Fin.castAdd q i)
    conv_rhs => rw [← (𝒬₂.D n).pj x]
    rw [hG₂.proj, hG₂.proj, ← (hD.fst n i).fst, ← hG.proj, ← hG.proj, (𝒬.D n).pj]
  · simp only [NormFunctor.IwahoriPowerSubgroupPi, Subgroup.mem_pi, Set.mem_univ, true_implies, MonoidHom.comp_apply]
    constructor
    · intro h k
      induction k using Fin.addCases with
      | left i =>
        rw [hG₂.proj, ← (hD.fst n i).fst, ← hG.proj, (𝒬.D n).pj]
        exact h i
      | right i =>
        rw [eN]
        exact one_mem _
    · intro h i
      have := h (Fin.castAdd q i)
      rw [hG₂.proj, ← (hD.fst n i).fst, ← hG.proj, (𝒬.D n).pj] at this
      exact this
  · funext k
    induction k using Fin.addCases with
    | left i =>
      show (𝒬₂.D n).p ((𝒬.D n).j (NormFunctor.permElementPi s)) (Fin.castAdd q i) = NormFunctor.permutationElement₂ _ (Fin.append s 1 (Fin.castAdd q i))
      rw [Fin.append_left, hG₂.proj, ← (hD.fst n i).fst, ← hG.proj, (𝒬.D n).pj]
      rfl
    | right i =>
      show (𝒬₂.D n).p ((𝒬.D n).j (NormFunctor.permElementPi s)) (Fin.natAdd q i) = NormFunctor.permutationElement₂ _ (Fin.append s 1 (Fin.natAdd q i))
      rw [Fin.append_right, eN]
      apply Units.ext
      simp [NormFunctor.permutationElement₂]
end DoubleCosetSystemLemmas
end Classicality
end
end
