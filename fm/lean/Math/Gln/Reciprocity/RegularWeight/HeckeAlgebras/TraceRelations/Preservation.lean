import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.TraceCharacterisation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TraceRelations.TraceSurjective
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.TorusGenerators
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TraceRelations.NormaliserInvariance
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.UProductsTraceRelation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TraceRelations.IwahoriTrace
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.ConjugatePlacesInclusion
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TraceRelations.DoubleCosetSystems
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.BruhatDecomposition
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.FunctionSpaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.TraceWeylLift
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.DoubleCosets.ProductSystems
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
namespace TraceRelationPreservation
open T TracePreservingOperators
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A}
  {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} {c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m}
def PreservesTraceRelation (hD : IsDbl Λ Λ₂) (Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (n : ℕ)
    (R : Finset (GQ (Λ₂.w n) m) → Prop) (a : 𝒬.R J n) (a' : 𝒬₂.R J n) : Prop :=
  ∀ X Y, R Y → ∀ x x₂, Rel hD Pk Pk₂ n X Y x x₂ → Rel hD Pk Pk₂ n X Y (a • x) (a' • x₂)
variable {hD : IsDbl Λ Λ₂} {Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c} {Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂} {n : ℕ}
  {R : Finset (GQ (Λ₂.w n) m) → Prop}

theorem preservesTraceRelation_add {a b : 𝒬.R J n} {a' b' : 𝒬₂.R J n} (ha : PreservesTraceRelation hD Pk Pk₂ n R a a') (hb : PreservesTraceRelation hD Pk Pk₂ n R b b') :
    PreservesTraceRelation hD Pk Pk₂ n R (a + b) (a' + b') := fun X Y hY x x₂ hx => by
  rw [add_smul, add_smul]; exact TraceIntertwiningNorm.rel_add (ha X Y hY x x₂ hx) (hb X Y hY x x₂ hx)

theorem preservesTraceRelation_mul {a b : 𝒬.R J n} {a' b' : 𝒬₂.R J n} (ha : PreservesTraceRelation hD Pk Pk₂ n R a a') (hb : PreservesTraceRelation hD Pk Pk₂ n R b b') :
    PreservesTraceRelation hD Pk Pk₂ n R (a * b) (a' * b') := fun X Y hY x x₂ hx => by
  rw [mul_smul, mul_smul]; exact ha X Y hY _ _ (hb X Y hY x x₂ hx)

theorem preservesTraceRelation_one : PreservesTraceRelation hD Pk Pk₂ n R 1 1 := fun X Y hY x x₂ hx => by
  rw [one_smul, one_smul]; exact hx

theorem preservesTraceRelation_zero (hO : ∀ a, PreservesTraceRelation hD Pk Pk₂ n R (𝒬.o J n a) (𝒬₂.o J n a)) : PreservesTraceRelation hD Pk Pk₂ n R 0 0 := by
  have h0 := hO 0
  rwa [map_zero, map_zero] at h0

theorem preservesTraceRelation_neg (hO : ∀ a, PreservesTraceRelation hD Pk Pk₂ n R (𝒬.o J n a) (𝒬₂.o J n a)) {a : 𝒬.R J n} {a' : 𝒬₂.R J n}
    (ha : PreservesTraceRelation hD Pk Pk₂ n R a a') : PreservesTraceRelation hD Pk Pk₂ n R (-a) (-a') := by
  have h1 := preservesTraceRelation_mul (hO (-1)) ha
  rwa [map_neg, map_neg, map_one, map_one, neg_one_mul, neg_one_mul] at h1

theorem preservesTraceRelation_sub (hO : ∀ a, PreservesTraceRelation hD Pk Pk₂ n R (𝒬.o J n a) (𝒬₂.o J n a)) {a b : 𝒬.R J n} {a' b' : 𝒬₂.R J n}
    (ha : PreservesTraceRelation hD Pk Pk₂ n R a a') (hb : PreservesTraceRelation hD Pk Pk₂ n R b b') : PreservesTraceRelation hD Pk Pk₂ n R (a - b) (a' - b') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact preservesTraceRelation_add ha (preservesTraceRelation_neg hO hb)

theorem preservesTraceRelation_sum (hO : ∀ a, PreservesTraceRelation hD Pk Pk₂ n R (𝒬.o J n a) (𝒬₂.o J n a)) {ι : Type} (s : Finset ι)
    (f : ι → 𝒬.R J n) (g : ι → 𝒬₂.R J n) (hfg : ∀ i, PreservesTraceRelation hD Pk Pk₂ n R (f i) (g i)) :
    PreservesTraceRelation hD Pk Pk₂ n R (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact preservesTraceRelation_zero hO
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact preservesTraceRelation_add (hfg i) ih

theorem preservesTraceRelation_prod {ι : Type} (s : Finset ι) (f : ι → 𝒬.R J n) (g : ι → 𝒬₂.R J n)
    (hfg : ∀ i, PreservesTraceRelation hD Pk Pk₂ n R (f i) (g i)) : PreservesTraceRelation hD Pk Pk₂ n R (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact preservesTraceRelation_one
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi]; exact preservesTraceRelation_mul (hfg i) ih

theorem preservesTraceRelation_pow {a : 𝒬.R J n} {a' : 𝒬₂.R J n} (ha : PreservesTraceRelation hD Pk Pk₂ n R a a') (k : ℕ) :
    PreservesTraceRelation hD Pk Pk₂ n R (a ^ k) (a' ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact preservesTraceRelation_one
  | succ k ih => rw [pow_succ, pow_succ]; exact preservesTraceRelation_mul ih ha

theorem preservesTraceRelation_zpow {u : (𝒬.R J n)ˣ} {u' : (𝒬₂.R J n)ˣ} (hu : PreservesTraceRelation hD Pk Pk₂ n R u u')
    (hv : PreservesTraceRelation hD Pk Pk₂ n R ↑u⁻¹ ↑u'⁻¹) (k : ℤ) : PreservesTraceRelation hD Pk Pk₂ n R ↑(u ^ k) ↑(u' ^ k) := by
  cases k with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    exact preservesTraceRelation_pow hu k
  | negSucc k =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    exact preservesTraceRelation_pow hv (k + 1)
end
end TraceRelationPreservation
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
namespace LaurentTracePreservation
open T TracePreservingOperators TraceRelationPreservation
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A}
  {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} {c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m}
  {hD : IsDbl Λ Λ₂} {Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c} {Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂} {n : ℕ}
  {R : Finset (GQ (Λ₂.w n) m) → Prop}

theorem presG_lau_extL (hO : ∀ a, PreservesTraceRelation hD Pk Pk₂ n R (𝒬.o J n a) (𝒬₂.o J n a))
    (ht : ∀ z : PlaceRankIndex q m, PreservesTraceRelation hD Pk Pk₂ n R ↑(𝒬.t J n z) ↑(𝒬₂.t J n (Fin.castAdd q z.1, z.2)))
    (hti : ∀ z : PlaceRankIndex q m, PreservesTraceRelation hD Pk Pk₂ n R ↑(𝒬.t J n z)⁻¹ ↑(𝒬₂.t J n (Fin.castAdd q z.1, z.2))⁻¹) (x : LaurentRingAtQ O q m) :
    PreservesTraceRelation hD Pk Pk₂ n R (𝒬.laurentToHecke J n x) (𝒬₂.laurentToHecke J n (extendLaurent x)) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero =>
    rw [extendLaurent, AddMonoidAlgebra.mapDomain_zero, map_zero, map_zero]; exact preservesTraceRelation_zero hO
  | add x y hx hy =>
    rw [extendLaurent, AddMonoidAlgebra.mapDomain_add, map_add, map_add]; exact preservesTraceRelation_add hx hy
  | single e a =>
    have key : PreservesTraceRelation hD Pk Pk₂ n R ↑(∏ z, 𝒬.t J n z ^ e z)
        ↑(∏ y, 𝒬₂.t J n y ^ (Fin.addCases (motive := fun _ => ℤ) (fun i => e (i, y.2)) (fun _ => 0) y.1)) := by
      rw [TracePreservingUnits.prod_split]
      simp only [Fin.addCases_left, Fin.addCases_right, zpow_zero, Finset.prod_const_one, mul_one]
      rw [Units.coe_prod, Units.coe_prod]
      exact preservesTraceRelation_prod _ _ _ fun z => preservesTraceRelation_zpow (ht z) (hti z) (e z)
    rw [extendLaurent, AddMonoidAlgebra.mapDomain_single, GlobalLevelData.laurentToHecke, GlobalLevelData.laurentToHecke, AddMonoidAlgebra.liftNCRingHom_single,
      AddMonoidAlgebra.liftNCRingHom_single]
    exact preservesTraceRelation_mul (hO _) key

theorem preservesTraceRelation_diamond_sub_one_sub (hO : ∀ a, PreservesTraceRelation hD Pk Pk₂ n R (𝒬.o J n a) (𝒬₂.o J n a))
    (hd : ∀ z : PlaceRankIndex q m, PreservesTraceRelation hD Pk Pk₂ n R ↑(𝒬.δ J n z) ↑(𝒬₂.δ J n (Fin.castAdd q z.1, z.2)))
    (ht : ∀ z : PlaceRankIndex q m, PreservesTraceRelation hD Pk Pk₂ n R ↑(𝒬.t J n z) ↑(𝒬₂.t J n (Fin.castAdd q z.1, z.2)))
    (hti : ∀ z : PlaceRankIndex q m, PreservesTraceRelation hD Pk Pk₂ n R ↑(𝒬.t J n z)⁻¹ ↑(𝒬₂.t J n (Fin.castAdd q z.1, z.2))⁻¹)
    (hc : ∀ i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a)) (z : PlaceRankIndex q m) :
    PreservesTraceRelation hD Pk Pk₂ n R ((𝒬.δ J n z : 𝒬.R J n) - 1 - 𝒬.P J η c n z)
      ((𝒬₂.δ J n (Fin.castAdd q z.1, z.2) : 𝒬₂.R J n) - 1 - 𝒬₂.P J η c₂ n (Fin.castAdd q z.1, z.2)) := by
  obtain ⟨i, b⟩ := z
  refine preservesTraceRelation_sub hO (preservesTraceRelation_sub hO (hd (i, b)) preservesTraceRelation_one) ?_
  simp only [GlobalLevelData.P]
  refine preservesTraceRelation_sum hO _ _ _ fun a => ?_
  rw [hc i b a]
  exact preservesTraceRelation_mul (hO _) (presG_lau_extL hO ht hti _)
end
end LaurentTracePreservation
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
noncomputable section
namespace Classicality
namespace TraceRelationsAtQ
open T
theorem trGenQ (hU : HeckeProductPreservesTrace.UOperatorsPreserveTrace) : TraceRelations.TrGenQ := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
    n X Y hY i b x x₂ hR
  have hO := TracePreservingScalars.scalarsPreserveTrace₂ L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂
    hD hG₂ hκ hix hcp hc n
  have hd := TracePreservingOperators.diamondsPreserveTrace_holds L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂
    hD hG₂ hκ hix hcp hc n
  have ht := SingleHeckePreservesTrace.torusOperatorsPreserveTrace_of TraceRepresentativeProperties.trIn_holds hU L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂
    ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc n
  have hr := TraceRepresentativeProperties.trIn_holds L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂
    hD hG₂ hκ hix hcp hc n
  exact LaurentTracePreservation.preservesTraceRelation_diamond_sub_one_sub (R := TraceMapCharacterisation.IsRep Λ₂ m n) hO hd ht (fun z => SingleHeckePreservesTrace.presInv hr (ht z))
    (fun i b a => (hc n i b a).1) (i, b) X Y hY x x₂ hR

end TraceRelationsAtQ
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
namespace UOperatorRecursion
open T TracePreservingOperators TraceRelationPreservation

theorem eqA {G : Type} [CommGroup G] {W U U' E t : G} (hW : W = U' * E) (hU : U = t * U') : W * t = E * U := by
  rw [hW, hU, mul_comm U' E, mul_assoc, mul_comm U' t]

theorem eqB {G : Type} [CommGroup G] {W U U' E t : G} (hW : W = U * E) (hU : U = t * U') : W * t⁻¹ = E * U' := by
  rw [hW, hU, mul_comm (t * U') E, mul_assoc, mul_comm t U', mul_assoc, mul_inv_cancel, mul_one]

theorem eqC {G : Type} [CommGroup G] {W U E t : G} (hW : W = U * E) (hU : U = t) : W * t⁻¹ = E := by
  rw [hW, hU, mul_comm t E, mul_assoc, mul_inv_cancel, mul_one]

section
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  (𝒬 : GlobalLevelData Λ m ℋ) {A : Type} [CommRing A] (J : Ideal A) (n : ℕ)
def uQ (z : PlaceRankIndex q m) : (𝒬.R J n)ˣ := ∏ i ∈ TameTaylorWilesSystems.firstS m (z.2.val + 1), 𝒬.t J n (z.1, i)

theorem uQ_of_val_eq_zero (a : Fin q) (k : Fin m) (hk : k.val = 0) : uQ 𝒬 J n (a, k) = 𝒬.t J n (a, k) := by
  unfold uQ; rw [SingleHeckePreservesTrace.first_zero k hk, Finset.prod_singleton]

theorem uQ_of_val_eq_succ (a : Fin q) (k : Fin m) (j : ℕ) (hk : k.val = j + 1) :
    uQ 𝒬 J n (a, k) = 𝒬.t J n (a, k) * uQ 𝒬 J n (a, ⟨j, by omega⟩) := by
  unfold uQ
  obtain ⟨h1, h2⟩ := SingleHeckePreservesTrace.first_succ k j hk
  rw [h1, Finset.prod_insert h2]
end
end UOperatorRecursion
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
namespace TracePreservationProducts
open T TracePreservingOperators TraceRelationPreservation UOperatorRecursion
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A}
  {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} {c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m}
  {hD : IsDbl Λ Λ₂} {Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c} {Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂} {n : ℕ}
  {R : Finset (GQ (Λ₂.w n) m) → Prop}

def initialProductsUnit (𝒬 : GlobalLevelData Λ m (GLa L m)) (J : Ideal A) (n : ℕ) : (𝒬.R J n)ˣ := ∏ z : PlaceRankIndex q m, uQ 𝒬 J n z
def wE (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) (J : Ideal A) (n : ℕ) : (𝒬₂.R J n)ˣ :=
  ∏ z : PlaceRankIndex q m, uQ 𝒬₂ J n (Fin.castAdd q z.1, z.2)

theorem w_split (z0 : PlaceRankIndex q m) : initialProductsUnit 𝒬 J n = uQ 𝒬 J n z0 * ∏ z ∈ Finset.univ.erase z0, uQ 𝒬 J n z :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ _)).symm

theorem e_split (z0 : PlaceRankIndex q m) : wE 𝒬₂ J n = uQ 𝒬₂ J n (Fin.castAdd q z0.1, z0.2) *
    ∏ z ∈ Finset.univ.erase z0, uQ 𝒬₂ J n (Fin.castAdd q z.1, z.2) :=
  (Finset.mul_prod_erase _ (fun z : PlaceRankIndex q m => uQ 𝒬₂ J n (Fin.castAdd q z.1, z.2)) (Finset.mem_univ _)).symm

variable (hU : ∀ z : PlaceRankIndex q m, PreservesTraceRelation hD Pk Pk₂ n R ↑(uQ 𝒬 J n z) ↑(uQ 𝒬₂ J n (Fin.castAdd q z.1, z.2)))
include hU

theorem preservesTraceRelation_wQ : PreservesTraceRelation hD Pk Pk₂ n R ↑(initialProductsUnit 𝒬 J n) ↑(wE 𝒬₂ J n) := by
  unfold initialProductsUnit wE; rw [Units.coe_prod, Units.coe_prod]; exact preservesTraceRelation_prod _ _ _ hU

theorem preservesTraceRelation_prod_erase (z0 : PlaceRankIndex q m) : PreservesTraceRelation hD Pk Pk₂ n R ↑(∏ z ∈ Finset.univ.erase z0, uQ 𝒬 J n z)
    ↑(∏ z ∈ Finset.univ.erase z0, uQ 𝒬₂ J n (Fin.castAdd q z.1, z.2)) := by
  rw [Units.coe_prod, Units.coe_prod]; exact preservesTraceRelation_prod _ _ _ hU

theorem goodPow (k : ℕ) : PreservesTraceRelation hD Pk Pk₂ n R ↑(initialProductsUnit 𝒬 J n ^ k) ↑(wE 𝒬₂ J n ^ k) := by
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]; exact preservesTraceRelation_pow (preservesTraceRelation_wQ hU) k

theorem preservesTraceRelation_t_and_wQ_mul_inv (z : PlaceRankIndex q m) :
    PreservesTraceRelation hD Pk Pk₂ n R ↑(initialProductsUnit 𝒬 J n * 𝒬.t J n z) ↑(wE 𝒬₂ J n * 𝒬₂.t J n (Fin.castAdd q z.1, z.2)) ∧
    PreservesTraceRelation hD Pk Pk₂ n R ↑(initialProductsUnit 𝒬 J n * (𝒬.t J n z)⁻¹) ↑(wE 𝒬₂ J n * (𝒬₂.t J n (Fin.castAdd q z.1, z.2))⁻¹) := by
  obtain ⟨a, k⟩ := z
  dsimp only
  cases hk : k.val with
  | zero =>
    have e1 := uQ_of_val_eq_zero 𝒬 J n a k hk
    have e2 := uQ_of_val_eq_zero 𝒬₂ J n (Fin.castAdd q a) k hk
    refine ⟨?_, ?_⟩
    · rw [← e1, ← e2, Units.val_mul, Units.val_mul]; exact preservesTraceRelation_mul (preservesTraceRelation_wQ hU) (hU (a, k))
    · rw [eqC (w_split (a, k)) e1, eqC (e_split (a, k)) e2]; exact preservesTraceRelation_prod_erase hU (a, k)
  | succ j =>
    have e1 := uQ_of_val_eq_succ 𝒬 J n a k j hk
    have e2 := uQ_of_val_eq_succ 𝒬₂ J n (Fin.castAdd q a) k j hk
    refine ⟨?_, ?_⟩
    · rw [eqA (w_split (a, ⟨j, by omega⟩)) e1, eqA (e_split (a, ⟨j, by omega⟩)) e2, Units.val_mul, Units.val_mul]
      exact preservesTraceRelation_mul (preservesTraceRelation_prod_erase hU (a, ⟨j, by omega⟩)) (hU (a, k))
    · rw [eqB (w_split (a, k)) e1, eqB (e_split (a, k)) e2, Units.val_mul, Units.val_mul]
      exact preservesTraceRelation_mul (preservesTraceRelation_prod_erase hU (a, k)) (hU (a, ⟨j, by omega⟩))

theorem exists_preservesTraceRelation_pow_mul_zpow (z : PlaceRankIndex q m) (k : ℤ) : ∃ N : ℕ, PreservesTraceRelation hD Pk Pk₂ n R ↑(initialProductsUnit 𝒬 J n ^ N * 𝒬.t J n z ^ k)
    ↑(wE 𝒬₂ J n ^ N * 𝒬₂.t J n (Fin.castAdd q z.1, z.2) ^ k) := by
  cases k with
  | ofNat k =>
    refine ⟨k, ?_⟩
    rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, ← mul_pow, ← mul_pow, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val]
    exact preservesTraceRelation_pow (preservesTraceRelation_t_and_wQ_mul_inv hU z).1 k
  | negSucc k =>
    refine ⟨k + 1, ?_⟩
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow, ← mul_pow, ← mul_pow, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val]
    exact preservesTraceRelation_pow (preservesTraceRelation_t_and_wQ_mul_inv hU z).2 (k + 1)

theorem goodProd (e : PlaceRankIndex q m → ℤ) (s : Finset (PlaceRankIndex q m)) : ∃ N : ℕ, PreservesTraceRelation hD Pk Pk₂ n R
    ↑(initialProductsUnit 𝒬 J n ^ N * ∏ z ∈ s, 𝒬.t J n z ^ e z) ↑(wE 𝒬₂ J n ^ N * ∏ z ∈ s, 𝒬₂.t J n (Fin.castAdd q z.1, z.2) ^ e z) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_⟩
    rw [Finset.prod_empty, Finset.prod_empty, pow_zero, pow_zero, mul_one, mul_one, Units.val_one, Units.val_one]
    exact preservesTraceRelation_one
  | insert z s hz ih =>
    obtain ⟨N₁, h₁⟩ := exists_preservesTraceRelation_pow_mul_zpow hU z (e z)
    obtain ⟨N₂, h₂⟩ := ih
    refine ⟨N₁ + N₂, ?_⟩
    rw [Finset.prod_insert hz, Finset.prod_insert hz, pow_add, pow_add, mul_mul_mul_comm (initialProductsUnit 𝒬 J n ^ N₁),
      mul_mul_mul_comm (wE 𝒬₂ J n ^ N₁), Units.val_mul, Units.val_mul]
    exact preservesTraceRelation_mul h₁ h₂
end
end TracePreservationProducts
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
namespace TracePreservationSums
open T TracePreservingOperators TraceRelationPreservation UOperatorRecursion TracePreservationProducts
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A}
  {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} {c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m}
  {hD : IsDbl Λ Λ₂} {Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c} {Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂} {n : ℕ}
  {R : Finset (GQ (Λ₂.w n) m) → Prop}
  (hO : ∀ a, PreservesTraceRelation hD Pk Pk₂ n R (𝒬.o J n a) (𝒬₂.o J n a))
  (hU : ∀ z : PlaceRankIndex q m, PreservesTraceRelation hD Pk Pk₂ n R ↑(uQ 𝒬 J n z) ↑(uQ 𝒬₂ J n (Fin.castAdd q z.1, z.2)))
include hO hU

theorem comb {N₁ N₂ : ℕ} {a b : 𝒬.R J n} {a' b' : 𝒬₂.R J n}
    (h₁ : PreservesTraceRelation hD Pk Pk₂ n R (↑(initialProductsUnit 𝒬 J n ^ N₁) * a) (↑(wE 𝒬₂ J n ^ N₁) * a'))
    (h₂ : PreservesTraceRelation hD Pk Pk₂ n R (↑(initialProductsUnit 𝒬 J n ^ N₂) * b) (↑(wE 𝒬₂ J n ^ N₂) * b')) :
    PreservesTraceRelation hD Pk Pk₂ n R (↑(initialProductsUnit 𝒬 J n ^ (N₁ + N₂)) * (a + b)) (↑(wE 𝒬₂ J n ^ (N₁ + N₂)) * (a' + b')) := by
  have e : ∀ {S : Type} [CommRing S] (w : Sˣ) (a b : S),
      ↑(w ^ (N₁ + N₂)) * (a + b) = ↑(w ^ N₂) * (↑(w ^ N₁) * a) + ↑(w ^ N₁) * (↑(w ^ N₂) * b) := by
    intro S _ w a b; rw [pow_add, Units.val_mul]; ring
  rw [e, e]
  exact preservesTraceRelation_add (preservesTraceRelation_mul (goodPow hU N₂) h₁) (preservesTraceRelation_mul (goodPow hU N₁) h₂)

theorem oMul {N : ℕ} (r : A) {a : 𝒬.R J n} {a' : 𝒬₂.R J n}
    (h₁ : PreservesTraceRelation hD Pk Pk₂ n R (↑(initialProductsUnit 𝒬 J n ^ N) * a) (↑(wE 𝒬₂ J n ^ N) * a')) :
    PreservesTraceRelation hD Pk Pk₂ n R (↑(initialProductsUnit 𝒬 J n ^ N) * (𝒬.o J n r * a)) (↑(wE 𝒬₂ J n ^ N) * (𝒬₂.o J n r * a')) := by
  rw [mul_left_comm, mul_left_comm (↑(wE 𝒬₂ J n ^ N) : 𝒬₂.R J n)]
  exact preservesTraceRelation_mul (hO r) h₁

theorem exists_pow_preserves_trace_laurent (x : LaurentRingAtQ O q m) : ∃ N : ℕ,
    PreservesTraceRelation hD Pk Pk₂ n R (↑(initialProductsUnit 𝒬 J n ^ N) * 𝒬.laurentToHecke J n x) (↑(wE 𝒬₂ J n ^ N) * 𝒬₂.laurentToHecke J n (extendLaurent x)) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero =>
    refine ⟨0, ?_⟩
    rw [extendLaurent, AddMonoidAlgebra.mapDomain_zero, map_zero, map_zero, mul_zero, mul_zero]; exact preservesTraceRelation_zero hO
  | add x y hx hy =>
    obtain ⟨N₁, h₁⟩ := hx
    obtain ⟨N₂, h₂⟩ := hy
    refine ⟨N₁ + N₂, ?_⟩
    rw [extendLaurent, AddMonoidAlgebra.mapDomain_add, map_add, map_add]; exact comb hO hU h₁ h₂
  | single e a =>
    obtain ⟨N, hN⟩ := goodProd hU e Finset.univ
    have key : PreservesTraceRelation hD Pk Pk₂ n R ↑(initialProductsUnit 𝒬 J n ^ N * ∏ z, 𝒬.t J n z ^ e z)
        ↑(wE 𝒬₂ J n ^ N * ∏ y, 𝒬₂.t J n y ^ (Fin.addCases (motive := fun _ => ℤ) (fun i => e (i, y.2)) (fun _ => 0) y.1)) := by
      rw [TracePreservingUnits.prod_split]
      simp only [Fin.addCases_left, Fin.addCases_right, zpow_zero, Finset.prod_const_one, mul_one]
      exact hN
    rw [Units.val_mul, Units.val_mul] at key
    refine ⟨N, ?_⟩
    rw [extendLaurent, AddMonoidAlgebra.mapDomain_single, GlobalLevelData.laurentToHecke, GlobalLevelData.laurentToHecke, AddMonoidAlgebra.liftNCRingHom_single,
      AddMonoidAlgebra.liftNCRingHom_single]
    rw [mul_left_comm, mul_left_comm (↑(wE 𝒬₂ J n ^ N) : 𝒬₂.R J n)]
    exact preservesTraceRelation_mul (hO _) key

theorem goodSum (hc : ∀ i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a)) (i : Fin q) (b : Fin m)
    (s : Finset (Fin h)) : ∃ N : ℕ, PreservesTraceRelation hD Pk Pk₂ n R
      (↑(initialProductsUnit 𝒬 J n ^ N) * ∑ a ∈ s, 𝒬.o J n (η a) * 𝒬.laurentToHecke J n (c n (i, b) a))
      (↑(wE 𝒬₂ J n ^ N) * ∑ a ∈ s, 𝒬₂.o J n (η a) * 𝒬₂.laurentToHecke J n (c₂ n (Fin.castAdd q i, b) a)) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_⟩
    rw [Finset.sum_empty, Finset.sum_empty, mul_zero, mul_zero]; exact preservesTraceRelation_zero hO
  | insert a s ha ih =>
    obtain ⟨N₁, h₁⟩ := exists_pow_preserves_trace_laurent hO hU (c n (i, b) a)
    obtain ⟨N₂, h₂⟩ := ih
    refine ⟨N₁ + N₂, ?_⟩
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hc]
    exact comb hO hU (oMul hO hU (η a) h₁) h₂

theorem preservesTraceRelation_pow_mul_diamond_sub (hd : ∀ z : PlaceRankIndex q m, PreservesTraceRelation hD Pk Pk₂ n R ↑(𝒬.δ J n z) ↑(𝒬₂.δ J n (Fin.castAdd q z.1, z.2)))
    (hc : ∀ i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a)) (z : PlaceRankIndex q m) : ∃ N : ℕ, PreservesTraceRelation hD Pk Pk₂ n R
      (↑(initialProductsUnit 𝒬 J n ^ N) * ((𝒬.δ J n z : 𝒬.R J n) - 1 - 𝒬.P J η c n z))
      (↑(wE 𝒬₂ J n ^ N) * ((𝒬₂.δ J n (Fin.castAdd q z.1, z.2) : 𝒬₂.R J n) - 1 - 𝒬₂.P J η c₂ n (Fin.castAdd q z.1, z.2))) := by
  obtain ⟨i, b⟩ := z
  obtain ⟨N, hN⟩ := goodSum hO hU hc i b Finset.univ
  refine ⟨N, ?_⟩
  simp only [GlobalLevelData.P]
  rw [mul_sub, mul_sub, mul_sub, mul_sub, mul_one, mul_one]
  exact preservesTraceRelation_sub hO (preservesTraceRelation_sub hO (preservesTraceRelation_mul (goodPow hU N) (hd (i, b))) (goodPow hU N)) hN
end
end TracePreservationSums
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory IsDedekindDomain
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ diamondElementPi diagonalUnitAt)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace IwahoriRelationsPreservation
open T CoefficientCastHom BottomLevelComparison DiamondPreservesTrace
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A}
  {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} {c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m}
  {hD : IsDbl Λ Λ₂} {Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c} {Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂} {n : ℕ}

theorem preservesTraceRelation_scalar (R : Finset (GQ (Λ₂.w n) m) → Prop) (a : A) :
    TraceRelationPreservation.PreservesTraceRelation hD Pk Pk₂ n R (𝒬.o J n a) (𝒬₂.o J n a) := by
  intro X Y hY x x₂ hx z
  rw [TracePreservingScalars.e_o Pk.hC n X a x z, hx z]
  simp only [TraceMapCharacterisation.trZ, TracePreservingScalars.e_o Pk₂.hC, ← Finset.smul_sum]
  exact (TracePreservingScalars.cast_smul (J := J) (X := X) _ _ (congrFun hD.κ n) a _).symm

theorem preservesTraceRelation_diamond {Jl : LvJ L m} {ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool} {ix₂ : ∀ n, 𝒬₂.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool}
    (hG : GeneralLinearGlobalData 𝒬 Jl ix) (hG₂ : GeneralLinearGlobalData 𝒬₂ Jl ix₂) (R : Finset (GQ (Λ₂.w n) m) → Prop)
    (hRY : ∀ Y, R Y → ∀ y ∈ Y, ∀ i, y (Fin.castAdd q i) = 1) (z : PlaceRankIndex q m) :
    TraceRelationPreservation.PreservesTraceRelation hD Pk Pk₂ n R (𝒬.δ J n z : 𝒬.R J n) (𝒬₂.δ J n (Fin.castAdd q z.1, z.2) : 𝒬₂.R J n) := by
  intro X Y hY x x₂ hR g0
  rw [← toZ_ofZ g0]
  generalize ofZ g0 = g
  rw [Pk.hC.dia, smul_toZ, hR]
  congr 1
  have hu := u_mem hG hG₂ hD n z
  have e1 := inv1 hD Pk Pk₂ n X Y x x₂ hR _ (inv_mem hu) (g * (𝒬₂.D n).j (diamondElementPi (Λ₂.u n) (Fin.castAdd q z.1, z.2)))
  have e0 : ∀ a b : GLa L m, g * b * (a⁻¹ * b)⁻¹ = g * a := fun a b => by group
  rw [e0] at e1
  change trF Pk₂ n X Y x₂ (g * (𝒬.D n).j (diamondElementPi (Λ.u n) z)) = _
  rw [e1]
  unfold trF TraceMapCharacterisation.trZ
  apply Finset.sum_congr rfl
  intro y hy
  rw [smul_toZ, smul_toZ, Pk₂.hC.dia, smul_toZ, mul_assoc, mul_assoc, ← map_mul, ← map_mul,
    (comm_y Λ₂ n y (hRY Y hY y hy) z).eq]
end
theorem relationsCommuteWithIwahoriTrace_of_torusOperators (hT : IwahoriTorusOperators.TorusOperatorsPreserveIwahoriTrace) : IwahoriTrace.RelationsCommuteWithIwahoriTrace := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
    n z
  have ht := hT L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc n
  exact LaurentTracePreservation.preservesTraceRelation_diamond_sub_one_sub (R := IwahoriTrace.IsRepI Λ₂ m n) (preservesTraceRelation_scalar _) (preservesTraceRelation_diamond hG hG₂ _ fun Y hY y hy => (hY.1 y hy).2)
    (fun z => (ht z).1) (fun z => (ht z).2) (fun i b a => (hc n i b a).1) z

end IwahoriRelationsPreservation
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
noncomputable section
namespace Classicality
namespace IwahoriRelationsExistential
open T TracePreservingOperators TraceRelationPreservation UOperatorRecursion TracePreservationProducts
theorem iwGenE (hU : IwahoriTorusOperators.UPresQc) : IwahoriTrace.IwahoriTraceRelationsExist := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
    n z X Y hY x
  have hO : ∀ a, PreservesTraceRelation hD Pk Pk₂ n (IwahoriTrace.IsRepI Λ₂ m n) (𝒬.o J n a) (𝒬₂.o J n a) := IwahoriRelationsPreservation.preservesTraceRelation_scalar _
  have hd := IwahoriRelationsPreservation.preservesTraceRelation_diamond (hD := hD) (Pk := Pk) (Pk₂ := Pk₂) (n := n) hG hG₂ (IwahoriTrace.IsRepI Λ₂ m n)
    (fun Y hY y hy => (hY.1 y hy).2)
  have hUz : ∀ z : PlaceRankIndex q m, PreservesTraceRelation hD Pk Pk₂ n (IwahoriTrace.IsRepI Λ₂ m n) ↑(uQ 𝒬 J n z)
      ↑(uQ 𝒬₂ J n (Fin.castAdd q z.1, z.2)) := fun z X Y hY x x₂ hx => by
    have := hU L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
      n z X Y (fun y hy => (hY.1 y hy).2) x x₂ hx
    unfold uQ; rw [Units.coe_prod, Units.coe_prod]; exact this
  obtain ⟨N, hN⟩ := TracePreservationSums.preservesTraceRelation_pow_mul_diamond_sub hO hUz hd (fun i b a => (hc n i b a).1) z
  set y := ((↑(initialProductsUnit 𝒬 J n ^ N)⁻¹ : 𝒬.R J n) • x) with hyd
  have ex : x = (↑(initialProductsUnit 𝒬 J n ^ N) : 𝒬.R J n) • y := by rw [hyd, smul_smul, Units.mul_inv, one_smul]
  clear_value y
  obtain ⟨y₂, hy⟩ := IwahoriTraceOnto.iwOnto L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂
    hD hG₂ hκ hix hcp hc n X Y hY y
  refine ⟨(↑(wE 𝒬₂ J n ^ N) : 𝒬₂.R J n) • y₂, ?_⟩
  have h3 := hN X Y hY _ _ hy
  subst ex
  rw [smul_smul, smul_smul, mul_comm _ (↑(initialProductsUnit 𝒬 J n ^ N) : 𝒬.R J n), mul_comm _ (↑(wE 𝒬₂ J n ^ N) : 𝒬₂.R J n)]
  exact h3

end IwahoriRelationsExistential
end Classicality
end
end
section

open NumberField
open NormFunctor (IwahoriPowerSubgroupPi GQ MaximalCompactAtQ IwQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace BruhatTransversal
section
variable {F : Type} [Field F] [NumberField F] {q m M : ℕ} {w : Fin (q + q) → IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
abbrev gs (s : NormFunctor.WQ q m) : GQ w m := NormFunctor.permElementPi (Fin.append (1 : NormFunctor.WQ q m) s)

theorem ex1 {k : GQ w m} (hk : k ∈ MaximalCompactAtQ w m) (hP : ∀ j, k (Fin.castAdd q j) = 1) :
    ∃ (s : NormFunctor.WQ q m) (x c : GQ w m), x ∈ IwQ w m ∧ (∀ j, x (Fin.castAdd q j) = 1) ∧ c ∈ IwahoriPowerSubgroupPi w m M ∧
      k = x * gs s * c := by
  obtain ⟨σ, u, hu, v, hv, e⟩ := NormFunctor.PermutationDoubleCosets.q3 hk
  have e1 : k = CosetRepresentativeSum.cut u * NormFunctor.permElementPi (w := w) (Fin.append (1 : NormFunctor.WQ q m) fun j => σ (Fin.natAdd q j)) *
      CosetRepresentativeSum.cut v := by
    rw [← CosetRepresentativeSum.cut_permElementPi, ← CosetRepresentativeSum.cut_mul, ← CosetRepresentativeSum.cut_mul, ← e, CosetRepresentativeSum.cut_eq hP]
  obtain ⟨u₂, hu₂, k₂, hk₂, e2⟩ := NormFunctor.PermutationDoubleCosets.q2 (M := M)
    (g := NormFunctor.permElementPi (w := w) (Fin.append (1 : NormFunctor.WQ q m) fun j => σ (Fin.natAdd q j))) (x := CosetRepresentativeSum.cut v)
    (NormFunctor.DiagonalPermutationIdentities.mon_permElementPi _) (CosetRepresentativeSum.cut_mem hv)
  have e3 := congrArg CosetRepresentativeSum.cut e2
  rw [CosetRepresentativeSum.cut_mul, CosetRepresentativeSum.cut_mul, CosetRepresentativeSum.cut_mul, CosetRepresentativeSum.cut_cut,
    CosetRepresentativeSum.cut_eq (CosetRepresentativeSum.permElementPi_one₂ (w := w) (fun j => σ (Fin.natAdd q j)))] at e3
  refine ⟨fun j => σ (Fin.natAdd q j), CosetRepresentativeSum.cut (u * u₂), CosetRepresentativeSum.cut k₂,
    CosetRepresentativeSum.cut_mem ((IwQ w m).mul_mem hu hu₂), CosetRepresentativeSum.cut_one _, CosetRepresentativeSum.cut_mem hk₂, ?_⟩
  rw [e1, mul_assoc (CosetRepresentativeSum.cut u), e3, CosetRepresentativeSum.cut_mul]
  simp only [mul_assoc]

theorem ex2 {Y' : Finset (GQ w m)} {Zb : NormFunctor.WQ q m → Finset (GQ w m)}
    (hY' : ∀ k ∈ IwQ w m, (∀ i, k (Fin.castAdd q i) = 1) → ∃! y, y ∈ Y' ∧ y⁻¹ * k ∈ IwahoriPowerSubgroupPi w m M)
    (hZ : ∀ s, DoubleCosetSystemLemmas.IsDoubleCosetTransversal (IwahoriPowerSubgroupPi w m M) (gs s) (Zb s)) (s : NormFunctor.WQ q m) {x c k : GQ w m}
    (hx : x ∈ IwQ w m) (hxP : ∀ j, x (Fin.castAdd q j) = 1) (hc : c ∈ IwahoriPowerSubgroupPi w m M) (e : k = x * gs s * c) :
    ∃ y ∈ Y', ∃ b ∈ Zb s, (y * b)⁻¹ * k ∈ IwahoriPowerSubgroupPi w m M := by
  obtain ⟨y, ⟨hyY, hyx⟩, -⟩ := hY' x hx hxP
  obtain ⟨b, ⟨hb, hbc⟩, -⟩ := (hZ s).2 _ hyx
  refine ⟨y, hyY, b, hb, ?_⟩
  have : (y * b)⁻¹ * k = b⁻¹ * (y⁻¹ * x * gs s) * c := by rw [e]; group
  rw [this]; exact (IwahoriPowerSubgroupPi w m M).mul_mem hbc hc

theorem un {Y' : Finset (GQ w m)} {Zb : NormFunctor.WQ q m → Finset (GQ w m)}
    (hY'1 : ∀ y ∈ Y', y ∈ IwQ w m ∧ ∀ i, y (Fin.castAdd q i) = 1)
    (hY' : ∀ k ∈ IwQ w m, (∀ i, k (Fin.castAdd q i) = 1) → ∃! y, y ∈ Y' ∧ y⁻¹ * k ∈ IwahoriPowerSubgroupPi w m M)
    (hZ : ∀ s, DoubleCosetSystemLemmas.IsDoubleCosetTransversal (IwahoriPowerSubgroupPi w m M) (gs s) (Zb s)) {s s' : NormFunctor.WQ q m} {y y' b b' : GQ w m}
    (hy : y ∈ Y') (hy' : y' ∈ Y') (hb : b ∈ Zb s) (hb' : b' ∈ Zb s')
    (h : (y * b)⁻¹ * (y' * b') ∈ IwahoriPowerSubgroupPi w m M) : s = s' ∧ y = y' ∧ b = b' := by
  have kI : ∀ {z : GQ w m}, z ∈ IwahoriPowerSubgroupPi w m M → z ∈ IwQ w m := fun hz => NormFunctor.PermutationDoubleCosets.iwahoriPowerSubgroupPi_le_iwahoriPi M hz
  obtain ⟨c₁, hc₁, c₂, hc₂, e⟩ := (hZ s).1 b hb
  obtain ⟨c₁', hc₁', c₂', hc₂', e'⟩ := (hZ s').1 b' hb'
  obtain ⟨k₃, hk₃, ek⟩ : ∃ k₃ ∈ IwahoriPowerSubgroupPi w m M, y' * b' = y * b * k₃ := ⟨_, h, by group⟩
  have e1 : y * c₁ * gs s * (c₂ * k₃) = y' * c₁' * gs s' * c₂' := by
    calc y * c₁ * gs s * (c₂ * k₃) = y * (c₁ * gs s * c₂) * k₃ := by group
      _ = y' * (c₁' * gs s' * c₂') := by rw [← e, ← e', ek]
      _ = _ := by group
  have hs := NormFunctor.PermutationDoubleCosets.q4 ((IwQ w m).mul_mem (hY'1 y hy).1 (kI hc₁)) ((IwQ w m).mul_mem (kI hc₂) (kI hk₃))
    ((IwQ w m).mul_mem (hY'1 y' hy').1 (kI hc₁')) (kI hc₂') e1
  have hss : s = s' := by
    funext j; have := congrFun hs (Fin.natAdd q j); rw [Fin.append_right, Fin.append_right] at this; exact this
  subst hss
  have hh : (y * c₁)⁻¹ * (y' * c₁') ∈ IwQ w m :=
    (IwQ w m).mul_mem ((IwQ w m).inv_mem ((IwQ w m).mul_mem (hY'1 y hy).1 (kI hc₁)))
      ((IwQ w m).mul_mem (hY'1 y' hy').1 (kI hc₁'))
  have d : (gs s)⁻¹ * ((y * c₁)⁻¹ * (y' * c₁')) * gs s ∈ IwahoriPowerSubgroupPi w m M := by
    have eB : y' * c₁' = y * c₁ * gs s * (c₂ * k₃) * c₂'⁻¹ * (gs s)⁻¹ := by rw [e1]; group
    rw [eB]
    have : (gs s)⁻¹ * ((y * c₁)⁻¹ * (y * c₁ * gs s * (c₂ * k₃) * c₂'⁻¹ * (gs s)⁻¹)) * gs s =
      c₂ * k₃ * c₂'⁻¹ := by group
    rw [this]
    exact (IwahoriPowerSubgroupPi w m M).mul_mem ((IwahoriPowerSubgroupPi w m M).mul_mem hc₂ hk₃) ((IwahoriPowerSubgroupPi w m M).inv_mem hc₂')
  have h0 := NormFunctor.PermutationDoubleCosets.q1 (NormFunctor.DiagonalPermutationIdentities.mon_permElementPi (Fin.append (1 : NormFunctor.WQ q m) s)) hh d
  have hyy' : y⁻¹ * y' ∈ IwahoriPowerSubgroupPi w m M := by
    have : y⁻¹ * y' = c₁ * ((y * c₁)⁻¹ * (y' * c₁')) * c₁'⁻¹ := by group
    rw [this]; exact (IwahoriPowerSubgroupPi w m M).mul_mem ((IwahoriPowerSubgroupPi w m M).mul_mem hc₁ h0) ((IwahoriPowerSubgroupPi w m M).inv_mem hc₁')
  have hyy : y = y' := (hY' y' (hY'1 y' hy').1 (hY'1 y' hy').2).unique ⟨hy, hyy'⟩
    ⟨hy', by rw [inv_mul_cancel]; exact (IwahoriPowerSubgroupPi w m M).one_mem⟩
  subst hyy
  have eb : b' = b * k₃ := by
    have := ek; rw [mul_assoc] at this; exact mul_left_cancel this
  have hbb : b = b' := ((hZ s).2 c₁ hc₁).unique
    ⟨hb, by have : b⁻¹ * (c₁ * gs s) = c₂⁻¹ := by rw [e]; group
            rw [this]; exact (IwahoriPowerSubgroupPi w m M).inv_mem hc₂⟩
    ⟨hb', by have : b'⁻¹ * (c₁ * gs s) = k₃⁻¹ * c₂⁻¹ := by rw [eb, e]; group
             rw [this]; exact (IwahoriPowerSubgroupPi w m M).mul_mem ((IwahoriPowerSubgroupPi w m M).inv_mem hk₃) ((IwahoriPowerSubgroupPi w m M).inv_mem hc₂)⟩
  exact ⟨rfl, rfl, hbb⟩
end

theorem bruhatTransversalProduct_holds : IwahoriRepresentativeSystems.BruhatTransversalProduct := by
  intro F _ _ q m M w Y Y' Zb V _ φ hY hY' hZP hZ hφ
  have e0 : ∑ s, ∑ y ∈ Y', ∑ b ∈ Zb s, φ (y * b) =
      ∑ t ∈ Finset.univ.sigma (fun s => Y' ×ˢ Zb s), φ (t.2.1 * t.2.2) := by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun s _ => ?_; rw [Finset.sum_product]
  rw [e0]
  have h1 : ∀ t ∈ Finset.univ.sigma (fun s => Y' ×ˢ Zb s), t.2.1 * t.2.2 ∈ {k | k ∈ MaximalCompactAtQ w m ∧ ∀ j, k (Fin.castAdd q j) = 1} := by
    rintro ⟨s, y, b⟩ ht
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_univ, true_and] at ht
    obtain ⟨c₁, hc₁, c₂, hc₂, e⟩ := (hZ s).1 b ht.2
    have kK : ∀ {z : GQ w m}, z ∈ IwahoriPowerSubgroupPi w m M → z ∈ MaximalCompactAtQ w m := fun hz => NormFunctor.PermutationDoubleCosets.iwahoriPi_le_maximalCompactAtQ (NormFunctor.PermutationDoubleCosets.iwahoriPowerSubgroupPi_le_iwahoriPi M hz)
    refine ⟨(MaximalCompactAtQ w m).mul_mem (NormFunctor.PermutationDoubleCosets.iwahoriPi_le_maximalCompactAtQ (hY'.1 y ht.1).1) ?_, CosetRepresentativeSum.mul_one_at (hY'.1 y ht.1).2 (hZP s b ht.2)⟩
    rw [e]; exact (MaximalCompactAtQ w m).mul_mem ((MaximalCompactAtQ w m).mul_mem (kK hc₁) (NormFunctor.PermutationDoubleCosets.permElementPi_mem _)) (kK hc₂)
  have h2 : ∀ k ∈ {k | k ∈ MaximalCompactAtQ w m ∧ ∀ j, k (Fin.castAdd q j) = 1}, ∃ t ∈ Finset.univ.sigma (fun s => Y' ×ˢ Zb s),
      (t.2.1 * t.2.2)⁻¹ * k ∈ IwahoriPowerSubgroupPi w m M := by
    rintro k ⟨hk, hP⟩
    obtain ⟨s, x, c, hx, hxP, hc, e⟩ := BruhatTransversal.ex1 (M := M) hk hP
    obtain ⟨y, hy, b, hb, h⟩ := BruhatTransversal.ex2 hY'.2 hZ s hx hxP hc e
    exact ⟨⟨s, y, b⟩, by simp [hy, hb], h⟩
  have h3 : ∀ t ∈ Finset.univ.sigma (fun s => Y' ×ˢ Zb s), ∀ t' ∈ Finset.univ.sigma (fun s => Y' ×ˢ Zb s),
      (t.2.1 * t.2.2)⁻¹ * (t'.2.1 * t'.2.2) ∈ IwahoriPowerSubgroupPi w m M → t = t' := by
    rintro ⟨s, y, b⟩ ht ⟨s', y', b'⟩ ht' h
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_univ, true_and] at ht ht'
    obtain ⟨rfl, rfl, rfl⟩ := BruhatTransversal.un hY'.1 hY'.2 hZ ht.1 ht'.1 ht.2 ht'.2 h
    rfl
  have h4 : ∀ y ∈ Y, y ∈ {k | k ∈ MaximalCompactAtQ w m ∧ ∀ j, k (Fin.castAdd q j) = 1} := fun y hy => hY.1 y hy
  have h5 : ∀ k ∈ {k | k ∈ MaximalCompactAtQ w m ∧ ∀ j, k (Fin.castAdd q j) = 1}, ∃! y, y ∈ Y ∧ y⁻¹ * k ∈ IwahoriPowerSubgroupPi w m M :=
    fun k hk => hY.2 k hk.1 hk.2
  exact CosetRepresentativeSum.sum_reps (IwahoriPowerSubgroupPi w m M) {k | k ∈ MaximalCompactAtQ w m ∧ ∀ j, k (Fin.castAdd q j) = 1} (Finset.univ.sigma (fun s => Y' ×ˢ Zb s)) (fun t => t.2.1 * t.2.2) Y φ hφ h1 h2 h3 h4 h5
end BruhatTransversal
end Classicality
end
end
section

open NumberField
open NormFunctor (IwahoriPowerSubgroupPi GQ MaximalCompactAtQ IwQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TransversalPushforward
theorem embeddingMapsTransversals_holds : IwahoriRepresentativeSystems.EmbeddingMapsTransversals := by
  intro F _ _ q m M w w₂ e h1 hsurj hK g Z hZ
  refine ⟨?_, ?_⟩
  · intro z' hz'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'
    obtain ⟨c, hc, c', hc', rfl⟩ := hZ.1 z hz
    exact ⟨e c, (hK c).1 hc, e c', (hK c').1 hc', by simp only [map_mul]⟩
  · intro c hc
    obtain ⟨z₀, hz₀⟩ := hsurj c
    have hz₀K : e z₀ ∈ IwahoriPowerSubgroupPi w₂ m M := by
      intro i _
      induction i using Fin.addCases with
      | left j => rw [hz₀ j]; exact hc _ trivial
      | right j => rw [h1 z₀ j]; exact Subgroup.one_mem _
    have hz₀J : z₀ ∈ IwahoriPowerSubgroupPi w m M := (hK z₀).2 hz₀K
    have hd : (e z₀)⁻¹ * c ∈ IwahoriPowerSubgroupPi w₂ m M := (IwahoriPowerSubgroupPi w₂ m M).mul_mem ((IwahoriPowerSubgroupPi w₂ m M).inv_mem hz₀K) hc
    have hcomm : (e z₀)⁻¹ * c * e g = e g * ((e z₀)⁻¹ * c) := by
      funext i
      induction i using Fin.addCases with
      | left j => simp only [Pi.mul_apply, Pi.inv_apply, hz₀ j, inv_mul_cancel, one_mul, mul_one]
      | right j => simp only [Pi.mul_apply, h1 g j, one_mul, mul_one]
    have ec : c * e g = e z₀ * e g * ((e z₀)⁻¹ * c) := by
      calc c * e g = e z₀ * ((e z₀)⁻¹ * c * e g) := by group
        _ = e z₀ * (e g * ((e z₀)⁻¹ * c)) := by rw [hcomm]
        _ = _ := by group
    obtain ⟨z, ⟨hz, hzJ⟩, hzu⟩ := hZ.2 z₀ hz₀J
    refine ⟨e z, ⟨Finset.mem_image_of_mem e hz, ?_⟩, ?_⟩
    · have : (e z)⁻¹ * (c * e g) = e (z⁻¹ * (z₀ * g)) * ((e z₀)⁻¹ * c) := by
        rw [ec]; simp only [map_mul, map_inv]; group
      rw [this]; exact (IwahoriPowerSubgroupPi w₂ m M).mul_mem ((hK _).1 hzJ) hd
    · rintro y ⟨hy, hyJ⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      have : e (a⁻¹ * (z₀ * g)) = (e a)⁻¹ * (c * e g) * ((e z₀)⁻¹ * c)⁻¹ := by
        rw [ec]; simp only [map_mul, map_inv]; group
      have ha' : a⁻¹ * (z₀ * g) ∈ IwahoriPowerSubgroupPi w m M := by
        rw [hK, this]; exact (IwahoriPowerSubgroupPi w₂ m M).mul_mem hyJ ((IwahoriPowerSubgroupPi w₂ m M).inv_mem hd)
      rw [hzu a ⟨ha, ha'⟩]
end TransversalPushforward
end Classicality
end
end
section

namespace Classicality
namespace IwahoriRepresentativeSystems
theorem bruhatTransversalProduct_holds : BruhatTransversalProduct := Classicality.BruhatTransversal.bruhatTransversalProduct_holds
theorem embeddingMapsTransversals_holds : EmbeddingMapsTransversals := Classicality.TransversalPushforward.embeddingMapsTransversals_holds
end IwahoriRepresentativeSystems
end Classicality
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ IwQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace IwahoriHeckeTrace
open T
def HkI : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
  ∀ n, ∃ Y', IwahoriTrace.IsRepI Λ₂ m n Y' ∧ ∀ Y, TraceMapCharacterisation.IsRep Λ₂ m n Y →
    ∃ (Y₂ : NormFunctor.WQ (q + q) m → Multiset (GLa L m)) (Y₁ : NormFunctor.WQ q m → Multiset (GLa L m)),
    (∀ s, (𝒬₂.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) (NormFunctor.permElementPi s) (Y₂ s)) ∧ (∀ s, (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (NormFunctor.permElementPi s) (Y₁ s)) ∧
    ∀ X (f₂ : AdelicGLBiSet L m → CoefficientReduction Λ₂ J n X), (∀ k ∈ (𝒬₂.D n).lev (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)), ∀ z, f₂ (k • z) = f₂ z) → ∀ z,
      TraceMapCharacterisation.xc hD J n X (TraceMapCharacterisation.trZ 𝒬₂ n Y' (fun z' => ∑ s, ((Y₂ s).map fun g => f₂ (g⁻¹ • z')).sum) z) =
        ∑ s, ((Y₁ s).map fun g => TraceMapCharacterisation.xc hD J n X (TraceMapCharacterisation.trZ 𝒬₂ n Y f₂ (g⁻¹ • z))).sum
theorem weylIwahoriTraceOfNormLift_of (hH : HkI) : IwahoriTrace.WeylIwahoriTraceOfNormLift := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc n
  obtain ⟨Y', hY', hH'⟩ := hH L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂
    hD hG₂ hκ hix hcp hc n
  refine ⟨Y', hY', ?_⟩
  intro X Y hY x x₂ hx
  obtain ⟨Y₂, Y₁, h₂, h₁, hid⟩ := hH' Y hY
  choose a ha using fun s => DoubleCosetTranslateLift.weyLift 𝒬₂ J η c₂ Pk₂ n s (Y₂ s) (h₂ s) X x₂
  choose b hb using fun s => DoubleCosetTranslateLift.weyLift 𝒬 J η c Pk n s (Y₁ s) (h₁ s) X x
  have hinv := (Pk₂.hC.rng n X (Pk₂.e n X x₂)).1 ⟨x₂, rfl⟩
  have he₂ : Pk₂.e n X (∑ s, a s) = fun z' => ∑ s, ((Y₂ s).map fun g => Pk₂.e n X x₂ (g⁻¹ • z')).sum := by
    funext z'
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun s _ => ha s z'
  refine ⟨∑ s, a s, ∑ s, b s, ?_, ?_, ?_⟩
  · change TraceHeckeCompatibility.eliminationClassHom Pk₂.hE n X (∑ s, a s) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ => (Pk₂.weylOperator₃ n s X x₂ (a s) (Y₂ s) (h₂ s) (ha s)).symm
  · change TraceHeckeCompatibility.eliminationClassHom Pk.hE n X _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ => (Pk.weylOperator₃ n s X x (b s) (Y₁ s) (h₁ s) (hb s)).symm
  · intro z
    rw [he₂, hid X _ hinv z, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hb s z]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun g _ => hx _)
end IwahoriHeckeTrace
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (IwahoriPowerSubgroupPi GQ MaximalCompactAtQ IwQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace IwahoriSupportCast
open T
section
variable {A : Type} [CommRing A] (J : Ideal A) (X : ModuleCat.{0} A)
theorem castHom {k k' : ℕ} (h : k = k') : ∃ f : ((moduleReductionFunctor (J ^ k)).obj X : Type) →+ ((moduleReductionFunctor (J ^ k')).obj X : Type),
    ∀ a, f a = cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) h) a := by
  subst h; exact ⟨AddMonoidHom.id _, fun a => rfl⟩
end
section
variable {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {A : Type} [CommRing A]
theorem exists_addMonoidHom_eq_traceMap (hD : IsDbl Λ Λ₂) (J : Ideal A) (n : ℕ) (X : ModuleCat.{0} A) :
    ∃ f : CoefficientReduction Λ₂ J n X →+ CoefficientReduction Λ J n X, ∀ a, f a = TraceMapCharacterisation.xc hD J n X a :=
  castHom J X (congrFun hD.κ n)
theorem coeffReductionMap_sum (hD : IsDbl Λ Λ₂) (J : Ideal A) (n : ℕ) (X : ModuleCat.{0} A) {ι : Type} (s : Finset ι)
    (f : ι → CoefficientReduction Λ₂ J n X) : TraceMapCharacterisation.xc hD J n X (∑ i ∈ s, f i) = ∑ i ∈ s, TraceMapCharacterisation.xc hD J n X (f i) := by
  obtain ⟨g, hg⟩ := exists_addMonoidHom_eq_traceMap hD J n X
  simp only [← hg]; exact map_sum g f s
theorem xc_multiset_sum (hD : IsDbl Λ Λ₂) (J : Ideal A) (n : ℕ) (X : ModuleCat.{0} A) {ι : Type} (s : Multiset ι)
    (f : ι → CoefficientReduction Λ₂ J n X) : TraceMapCharacterisation.xc hD J n X (s.map f).sum = (s.map fun i => TraceMapCharacterisation.xc hD J n X (f i)).sum := by
  obtain ⟨g, hg⟩ := exists_addMonoidHom_eq_traceMap hD J n X
  simp only [← hg]; rw [map_multiset_sum, Multiset.map_map]; rfl
end
section
variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin (q + q) → IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
theorem ext2 {x y : GQ w m} (h₁ : ∀ i, x (Fin.castAdd q i) = y (Fin.castAdd q i))
    (h₂ : ∀ i, x (Fin.natAdd q i) = y (Fin.natAdd q i)) : x = y := by
  funext k
  induction k using Fin.addCases with
  | left i => exact h₁ i
  | right i => exact h₂ i
theorem comm2 {a b : GQ w m} (ha : ∀ i, a (Fin.natAdd q i) = 1) (hb : ∀ i, b (Fin.castAdd q i) = 1) : a * b = b * a :=
  ext2 (fun i => by simp [Pi.mul_apply, hb i]) (fun i => by simp [Pi.mul_apply, ha i])
theorem mul_inj_of_disjoint_blocks {a b a' b' : GQ w m} (ha : ∀ i, a (Fin.natAdd q i) = 1) (hb : ∀ i, b (Fin.castAdd q i) = 1)
    (ha' : ∀ i, a' (Fin.natAdd q i) = 1) (hb' : ∀ i, b' (Fin.castAdd q i) = 1) (h : a * b = a' * b') : a = a' ∧ b = b' := by
  refine ⟨ext2 (fun i => ?_) (fun i => by rw [ha, ha']), ext2 (fun i => by rw [hb, hb']) (fun i => ?_)⟩
  · have := congrFun h (Fin.castAdd q i); simpa [Pi.mul_apply, hb i, hb' i] using this
  · have := congrFun h (Fin.natAdd q i); simpa [Pi.mul_apply, ha i, ha' i] using this
theorem permElementPi_split (s₁ s₂ : NormFunctor.WQ q m) : NormFunctor.permElementPi (w := w) (Fin.append s₁ s₂) =
    NormFunctor.permElementPi (Fin.append s₁ (1 : NormFunctor.WQ q m)) * NormFunctor.permElementPi (Fin.append (1 : NormFunctor.WQ q m) s₂) := by
  refine ext2 (fun i => ?_) (fun i => ?_)
  · show NormFunctor.permutationElement₂ _ (Fin.append s₁ s₂ (Fin.castAdd q i)) =
      NormFunctor.permutationElement₂ _ (Fin.append s₁ 1 (Fin.castAdd q i)) * NormFunctor.permutationElement₂ _ (Fin.append 1 s₂ (Fin.castAdd q i))
    rw [Fin.append_left, Fin.append_left, Fin.append_left, Pi.one_apply, NormFunctor.ParahoricBruhatDecomposition.permutationElement_one₂, mul_one]
  · show NormFunctor.permutationElement₂ _ (Fin.append s₁ s₂ (Fin.natAdd q i)) =
      NormFunctor.permutationElement₂ _ (Fin.append s₁ 1 (Fin.natAdd q i)) * NormFunctor.permutationElement₂ _ (Fin.append 1 s₂ (Fin.natAdd q i))
    rw [Fin.append_right, Fin.append_right, Fin.append_right, Pi.one_apply, NormFunctor.ParahoricBruhatDecomposition.permutationElement_one₂, one_mul]
theorem ne2 (j i : Fin q) : Fin.castAdd q j ≠ Fin.natAdd q i := by
  intro hj
  have h1 := congrArg Fin.val hj
  rw [Fin.val_castAdd, Fin.val_natAdd] at h1
  have := j.isLt
  omega
theorem sum_split {V : Type} [AddCommMonoid V] (f : NormFunctor.WQ (q + q) m → V) :
    ∑ s, f s = ∑ s₁ : NormFunctor.WQ q m, ∑ s₂ : NormFunctor.WQ q m, f (Fin.append s₁ s₂) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv q q) _ _ (fun p => rfl)).symm
theorem supp_iff (x : GQ w m) : DoubleCosetSystemLemmas.Supp (Set.range (Fin.castAdd q)) x ↔ ∀ i, x (Fin.natAdd q i) = 1 := by
  constructor
  · intro h i; apply h; rintro ⟨j, hj⟩; exact ne2 j i hj
  · intro h k hk
    induction k using Fin.addCases with
    | left i => exact absurd ⟨i, rfl⟩ hk
    | right i => exact h i
theorem supp_iff' (x : GQ w m) : DoubleCosetSystemLemmas.Supp (Set.range (Fin.castAdd q))ᶜ x ↔ ∀ i, x (Fin.castAdd q i) = 1 := by
  constructor
  · intro h i; apply h; simp
  · intro h k hk
    induction k using Fin.addCases with
    | left i => exact h i
    | right i => exact absurd (by rintro ⟨j, hj⟩; exact ne2 j i hj) hk
end
end IwahoriSupportCast
end Classicality
end
end
section

open NumberField
open NormFunctor (IwahoriPowerSubgroupPi GQ MaximalCompactAtQ IwQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace IwahoriHeckeSum
variable {F : Type} [Field F] [NumberField F] {q m M : ℕ} {w : Fin (q + q) → IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
  {𝒢 Zt V : Type} [Group 𝒢] [MulAction 𝒢 Zt] [AddCommMonoid V]
omit [AddCommMonoid V] in
theorem apply_inv_smul_inv_smul (j₂ : GQ w m →* 𝒢) (f₂ : Zt → V) (z : Zt) (u x : GQ w m) :
    f₂ ((j₂ x)⁻¹ • (j₂ u)⁻¹ • z) = f₂ ((j₂ (u * x))⁻¹ • z) := by
  rw [smul_smul, ← mul_inv_rev, ← map_mul]
theorem sum_image2_mul_of_disjoint_blocks (Φ : GQ w m → V) (A B : Finset (GQ w m)) (hA : ∀ a ∈ A, ∀ i, a (Fin.natAdd q i) = 1)
    (hB : ∀ b ∈ B, ∀ i, b (Fin.castAdd q i) = 1) :
    ∑ x ∈ Finset.image₂ (· * ·) A B, Φ x = ∑ a ∈ A, ∑ b ∈ B, Φ (a * b) := by
  rw [← Finset.image_uncurry_product, Finset.sum_image, Finset.sum_product]
  · rfl
  · rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hab hab'
    obtain ⟨h1, h2⟩ := IwahoriSupportCast.mul_inj_of_disjoint_blocks (hA a hab.1) (hB b hab.2) (hA a' hab'.1) (hB b' hab'.2) h
    rw [h1, h2]
theorem core (hBr : IwahoriRepresentativeSystems.BruhatTransversalProduct) (j₂ : GQ w m →* 𝒢) (f₂ : Zt → V) (z : Zt)
    (hf : ∀ k ∈ IwahoriPowerSubgroupPi w m M, ∀ z, f₂ ((j₂ k)⁻¹ • z) = f₂ z) (Y Y' : Finset (GQ w m))
    (hY : (∀ y ∈ Y, y ∈ MaximalCompactAtQ w m ∧ ∀ i, y (Fin.castAdd q i) = 1) ∧
      ∀ k ∈ MaximalCompactAtQ w m, (∀ i, k (Fin.castAdd q i) = 1) → ∃! y, y ∈ Y ∧ y⁻¹ * k ∈ IwahoriPowerSubgroupPi w m M)
    (hY' : (∀ y ∈ Y', y ∈ IwQ w m ∧ ∀ i, y (Fin.castAdd q i) = 1) ∧
      ∀ k ∈ IwQ w m, (∀ i, k (Fin.castAdd q i) = 1) → ∃! y, y ∈ Y' ∧ y⁻¹ * k ∈ IwahoriPowerSubgroupPi w m M)
    (Za Zb : NormFunctor.WQ q m → Finset (GQ w m)) (hZa : ∀ s, ∀ a ∈ Za s, ∀ i, a (Fin.natAdd q i) = 1)
    (hZb : ∀ s, ∀ b ∈ Zb s, ∀ i, b (Fin.castAdd q i) = 1)
    (hZbD : ∀ s, DoubleCosetSystemLemmas.IsDoubleCosetTransversal (IwahoriPowerSubgroupPi w m M) (NormFunctor.permElementPi (Fin.append (1 : NormFunctor.WQ q m) s)) (Zb s)) :
    ∑ y' ∈ Y', ∑ s : NormFunctor.WQ (q + q) m, (((Finset.image₂ (· * ·) (Za fun i => s (Fin.castAdd q i))
      (Zb fun i => s (Fin.natAdd q i))).val.map j₂).map fun g => f₂ (g⁻¹ • (j₂ y')⁻¹ • z)).sum =
    ∑ s₁, ∑ a ∈ Za s₁, ∑ y ∈ Y, f₂ ((j₂ (a * y))⁻¹ • z) := by
  set Φ : GQ w m → V := fun u => f₂ ((j₂ u)⁻¹ • z) with hΦ
  have step : ∀ y' (s : NormFunctor.WQ (q + q) m), (((Finset.image₂ (· * ·) (Za fun i => s (Fin.castAdd q i))
      (Zb fun i => s (Fin.natAdd q i))).val.map j₂).map fun g => f₂ (g⁻¹ • (j₂ y')⁻¹ • z)).sum =
      ∑ a ∈ Za fun i => s (Fin.castAdd q i), ∑ b ∈ Zb fun i => s (Fin.natAdd q i), Φ (y' * (a * b)) := by
    intro y' s
    rw [Multiset.map_map, ← sum_image2_mul_of_disjoint_blocks (fun x => Φ (y' * x)) _ _ (hZa _) (hZb _)]
    rw [Finset.sum_eq_multiset_sum]
    congr 1
    exact Multiset.map_congr rfl fun x _ => apply_inv_smul_inv_smul j₂ f₂ z y' x
  simp only [step]
  rw [Finset.sum_congr rfl fun y' _ => IwahoriSupportCast.sum_split _]
  simp only [Fin.append_left, Fin.append_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₁ _ => ?_
  have hc : ∀ y' ∈ Y', ∀ s₂ : NormFunctor.WQ q m, ∑ a ∈ Za s₁, ∑ b ∈ Zb s₂, Φ (y' * (a * b)) =
      ∑ a ∈ Za s₁, ∑ b ∈ Zb s₂, Φ (a * (y' * b)) := fun y' hy' s₂ =>
    Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b _ => by
      rw [← mul_assoc, ← mul_assoc, IwahoriSupportCast.comm2 (hZa s₁ a ha) (hY'.1 y' hy').2]
  rw [Finset.sum_congr rfl fun y' hy' => Finset.sum_congr rfl fun s₂ _ => hc y' hy' s₂]
  calc ∑ y' ∈ Y', ∑ s₂ : NormFunctor.WQ q m, ∑ a ∈ Za s₁, ∑ b ∈ Zb s₂, Φ (a * (y' * b))
      = ∑ y' ∈ Y', ∑ a ∈ Za s₁, ∑ s₂ : NormFunctor.WQ q m, ∑ b ∈ Zb s₂, Φ (a * (y' * b)) :=
        Finset.sum_congr rfl fun y' _ => Finset.sum_comm
    _ = ∑ a ∈ Za s₁, ∑ y' ∈ Y', ∑ s₂ : NormFunctor.WQ q m, ∑ b ∈ Zb s₂, Φ (a * (y' * b)) := Finset.sum_comm
    _ = ∑ a ∈ Za s₁, ∑ s₂ : NormFunctor.WQ q m, ∑ y' ∈ Y', ∑ b ∈ Zb s₂, Φ (a * (y' * b)) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a ∈ Za s₁, ∑ y ∈ Y, Φ (a * y) := Finset.sum_congr rfl fun a _ =>
        hBr F q m M w Y Y' Zb V (fun u => Φ (a * u)) hY hY' hZb hZbD fun u k hk => by
          simp only [hΦ]
          rw [← mul_assoc, ← apply_inv_smul_inv_smul j₂ f₂ z (a * u) k, hf k hk]
end IwahoriHeckeSum
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ IwQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace IwahoriHeckeAssembly
open T
theorem iwahoriHeckeTrace_of_transversals (hE : DoubleCosetSystemLemmas.Ext) (hP : DoubleCosetSystemLemmas.Prod) (hT : DoubleCosetSystemLemmas.Trim) (hR : IwahoriRepresentativeSystems.IwahoriRepresentativesExist) (hBr : IwahoriRepresentativeSystems.BruhatTransversalProduct)
    (hPu : IwahoriRepresentativeSystems.EmbeddingMapsTransversals) : IwahoriHeckeTrace.HkI := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc n
  obtain ⟨Y', hY'⟩ := hR _ q m (l ^ n) (Λ₂.w n)
  refine ⟨Y', hY', fun Y hY => ?_⟩
  obtain ⟨e, hej, hen, hec, heK, hep⟩ := hE L m l q U Λ Λ₂ 𝒬 𝒬₂ Jl ix ix₂ hG hG₂ hD n (l ^ n)
  have heI : Function.Injective e := fun a b hab => by
    have h1 := congrArg (𝒬₂.D n).j hab
    rw [hej, hej] at h1
    have h2 := congrArg (𝒬.D n).p h1
    rwa [(𝒬.D n).pj, (𝒬.D n).pj] at h2
  have hZ1 : ∀ s₁ : NormFunctor.WQ q m, ∃ Z : Finset (GQ (Λ.w n) m),
      DoubleCosetSystemLemmas.IsDoubleCosetTransversal (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (NormFunctor.permElementPi s₁) Z := fun s₁ => by
    obtain ⟨X, Z, -, h1, h2⟩ := NormFunctor.SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite (𝒬.D n) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (NormFunctor.permElementPi s₁) (NormFunctor.AntitoneHeckeRelation.finite_heckeQuotient_iwahoriPowerSubgroupPi _)
    exact ⟨Z, h1, h2⟩
  choose Z₁ hZ₁ using hZ1
  have hZb : ∀ s₂ : NormFunctor.WQ q m, ∃ Z : Finset (GQ (Λ₂.w n) m), (∀ z ∈ Z, ∀ i, z (Fin.castAdd q i) = 1) ∧
      DoubleCosetSystemLemmas.IsDoubleCosetTransversal (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) (NormFunctor.permElementPi (Fin.append (1 : NormFunctor.WQ q m) s₂)) Z := fun s₂ => by
    obtain ⟨X, Z, -, h1, h2⟩ := NormFunctor.SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite (𝒬₂.D n) (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n))
      (NormFunctor.permElementPi (Fin.append (1 : NormFunctor.WQ q m) s₂)) (NormFunctor.AntitoneHeckeRelation.finite_heckeQuotient_iwahoriPowerSubgroupPi _)
    have hs : DoubleCosetSystemLemmas.Supp (Set.range (Fin.castAdd q))ᶜ (NormFunctor.permElementPi (w := Λ₂.w n) (Fin.append (1 : NormFunctor.WQ q m) s₂)) :=
      (IwahoriSupportCast.supp_iff' _).2 fun i => by
        show NormFunctor.permutationElement₂ _ (Fin.append 1 s₂ (Fin.castAdd q i)) = 1
        rw [Fin.append_left, Pi.one_apply, NormFunctor.ParahoricBruhatDecomposition.permutationElement_one₂]
    obtain ⟨Z', hZs, hZ'⟩ := hT _ _ _ _ _ _ _ Z hs ⟨h1, h2⟩
    exact ⟨Z', fun z hz => (IwahoriSupportCast.supp_iff' z).1 (hZs z hz), hZ'⟩
  choose Zb hZbS hZbD using hZb
  set Za : NormFunctor.WQ q m → Finset (GQ (Λ₂.w n) m) := fun s₁ => (Z₁ s₁).image e with hZa
  have hZaS : ∀ s₁, ∀ a ∈ Za s₁, ∀ i, a (Fin.natAdd q i) = 1 := fun s₁ a ha i => by
    obtain ⟨a₀, -, rfl⟩ := Finset.mem_image.1 ha
    exact hen a₀ i
  have hZaD : ∀ s₁, DoubleCosetSystemLemmas.IsDoubleCosetTransversal (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) (NormFunctor.permElementPi (Fin.append s₁ (1 : NormFunctor.WQ q m))) (Za s₁) :=
    fun s₁ => by
      have h1 := hPu _ _ _ _ (Λ.w n) (Λ₂.w n) e hen hec heK _ _ (hZ₁ s₁)
      rwa [hep] at h1
  refine ⟨fun s => (Finset.image₂ (· * ·) (Za fun i => s (Fin.castAdd q i)) (Zb fun i => s (Fin.natAdd q i))).val.map
    (𝒬₂.D n).j, fun s₁ => (Z₁ s₁).val.map (𝒬.D n).j, fun s => ?_, fun s₁ => ⟨Z₁ s₁, rfl, hZ₁ s₁⟩, ?_⟩
  · have hs : s = Fin.append (fun i => s (Fin.castAdd q i)) (fun i => s (Fin.natAdd q i)) :=
      Fin.append_castAdd_natAdd.symm
    have ha : DoubleCosetSystemLemmas.Supp (Set.range (Fin.castAdd q))
        (NormFunctor.permElementPi (w := Λ₂.w n) (Fin.append (fun i => s (Fin.castAdd q i)) (1 : NormFunctor.WQ q m))) :=
      (IwahoriSupportCast.supp_iff _).2 fun i => by
        show NormFunctor.permutationElement₂ _ (Fin.append _ 1 (Fin.natAdd q i)) = 1
        rw [Fin.append_right, Pi.one_apply, NormFunctor.ParahoricBruhatDecomposition.permutationElement_one₂]
    have hb : DoubleCosetSystemLemmas.Supp (Set.range (Fin.castAdd q))ᶜ
        (NormFunctor.permElementPi (w := Λ₂.w n) (Fin.append (1 : NormFunctor.WQ q m) (fun i => s (Fin.natAdd q i)))) :=
      (IwahoriSupportCast.supp_iff' _).2 fun i => by
        show NormFunctor.permutationElement₂ _ (Fin.append 1 _ (Fin.castAdd q i)) = 1
        rw [Fin.append_left, Pi.one_apply, NormFunctor.ParahoricBruhatDecomposition.permutationElement_one₂]
    have h1 := hP _ _ _ _ (Λ₂.w n) (Set.range (Fin.castAdd q)) _ _ _ _ ha hb
      (fun z hz => (IwahoriSupportCast.supp_iff z).2 (hZaS _ z hz)) (fun z hz => (IwahoriSupportCast.supp_iff' z).2 (hZbS _ z hz))
      (hZaD _) (hZbD _)
    rw [← IwahoriSupportCast.permElementPi_split, ← hs] at h1
    exact ⟨_, rfl, h1⟩
  · intro X f₂ hf z
    have hf' : ∀ k ∈ IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n), ∀ z, f₂ (((𝒬₂.D n).j k)⁻¹ • z) = f₂ z := fun k hk z => by
      have hk' : k⁻¹ ∈ IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n) := inv_mem hk
      have hK : IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n) ≤ MaximalCompactAtQ (Λ₂.w n) m := (NormFunctor.PermutationDoubleCosets.iwahoriPowerSubgroupPi_le_iwahoriPi _).trans NormFunctor.PermutationDoubleCosets.iwahoriPi_le_maximalCompactAtQ
      rw [← map_inv]
      refine hf _ (Subgroup.mem_inf.2 ⟨(𝒬₂.D n).jK _ (hK hk'), ?_⟩) z
      rw [Subgroup.mem_comap, (𝒬₂.D n).pj]
      exact hk'
    have key := IwahoriHeckeSum.core hBr (𝒬₂.D n).j f₂ z hf' Y Y' hY hY' Za Zb hZaS hZbS hZbD
    obtain ⟨g, hg⟩ := IwahoriSupportCast.exists_addMonoidHom_eq_traceMap hD J n X
    simp only [← hg, TraceMapCharacterisation.trZ]
    rw [key, map_sum]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [Finset.sum_image fun a _ b _ hab => heI hab, map_sum, Multiset.map_map, Finset.sum_eq_multiset_sum]
    congr 1
    refine Multiset.map_congr rfl fun a₀ _ => ?_
    show g (∑ y ∈ Y, f₂ (((𝒬₂.D n).j (e a₀ * y))⁻¹ • z)) = g (∑ y ∈ Y, f₂ (((𝒬₂.D n).j y)⁻¹ • ((𝒬.D n).j a₀)⁻¹ • z))
    rw [← hej a₀]
    simp only [IwahoriHeckeSum.apply_inv_smul_inv_smul]
end IwahoriHeckeAssembly
end Classicality
end
end
section

namespace Classicality
namespace IwahoriRepresentativeSystems
theorem iwahori_representatives_exist : IwahoriRepresentativesExist := IwahoriRepresentativeCut.iwahoriRepresentativesExist_holds
end IwahoriRepresentativeSystems
namespace IwahoriHeckeTrace
theorem iwahoriHeckeTrace_holds : HkI :=
  IwahoriHeckeAssembly.iwahoriHeckeTrace_of_transversals DoubleCosetSystemLemmas.ext_holds DoubleCosetSystemLemmas.prod_holds DoubleCosetSystemLemmas.trim_holds IwahoriRepresentativeSystems.iwahori_representatives_exist IwahoriRepresentativeSystems.bruhatTransversalProduct_holds
    IwahoriRepresentativeSystems.embeddingMapsTransversals_holds
end IwahoriHeckeTrace
namespace IwahoriTrace
theorem weylIwahoriTraceOfNormLift_holds : WeylIwahoriTraceOfNormLift := IwahoriHeckeTrace.weylIwahoriTraceOfNormLift_of IwahoriHeckeTrace.iwahoriHeckeTrace_holds
end IwahoriTrace
end Classicality

end
section

namespace Classicality
namespace TraceRelations
theorem trGenQ_holds : TrGenQ := TraceRelationsAtQ.trGenQ HeckeProductPreservesTrace.uPres_holds
theorem trGenC_holds : TrGenC := TraceRelationsConjugate.trGenC
end TraceRelations
namespace IwahoriTorusOperators
theorem uPresQc_holds : UPresQc := UOperatorTracePreservation.uPresQc
end IwahoriTorusOperators
namespace IwahoriTrace
theorem iwGenE_holds : IwahoriTraceRelationsExist := IwahoriRelationsExistential.iwGenE IwahoriTorusOperators.uPresQc_holds
end IwahoriTrace
end Classicality

end
