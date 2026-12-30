import Gln.Results.Clauses.AutomorphicForms.Functoriality.Statement

set_option autoImplicit false

open NumberField Filter Matrix Complex
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory Transfer
open CharactersWithLocalConditions (Fld Gal GalOver)
open AutomorphicTensorProduct (CF Isob twI cf)
open BaseChangeAndInduction (cjI)

def Extension : Prop := ForAll fun k K _ _ h => ∀ B : Isob K, (∀ A, IsBaseChange h A B → (AutomorphicTensorProduct.Unit B → AutomorphicTensorProduct.Unit A) ∧ (IsLAlgebraic B → IsLAlgebraic A)) ∧
  (∀ D : Datum, D.IsLanglands → ∀ n (r : D.Z → LocalLanglandsTheory.Mat n), AutomorphicTensorProduct.Unit B → D.IsRep (inc K) r → Compatible B D r →
    ((∃ A, IsBaseChange h A B) ↔ ∃ ρ, D.IsRep (inc k) ρ ∧ ∀ g, D.H (inc K) g → ρ g = r g)) ∧
  ∀ (j : Qb ≃ₐ[K] AlgebraicClosure K) (ℓ n : ℕ) [Fact ℓ.Prime] σ (τ : FunctorialOperations.Rep K ℓ n) res, IsRestriction h res → FunctorialOperations.Corresponds j σ τ B →
    ((∃ A, IsBaseChange h A B) ↔ ∃ ρ : FunctorialOperations.Rep k ℓ n, ρ.comp res = τ) ∧ ∀ ρ : FunctorialOperations.Rep k ℓ n, ρ.comp res = τ → IsGeometric ρ ∧ IsSemisimple ρ

def CyclicDescent : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K] d s σ η (C : CycExt k K d s σ η),
  (∀ B : Isob K, (∃ A, IsBaseChange C.le A B) ↔ cjI σ B = B) ∧ ∀ A : Isob k, (∃ B, IsInduction C.le B A) ↔ twI η A = A

def Clifford : Prop := ForAll fun k K _ _ h => GalOver k K → ∀ π : CF K, let O := (aut h).image fun σ => cf (π.f.cj σ.toRingEquiv) π.2
  (∃ (τ : CF k) (B : _), IsBaseChange h {τ} B ∧ π ∈ B) ∧
  (∀ (τ : CF k) B A, IsBaseChange h {τ} B → IsInduction h {π} A → B.count π = A.count τ ∧ (π ∈ B → B = B.count π • O.val ∧ B.count π ^ 2 * O.card ≤ k.relfinrank K)) ∧
  ∀ τ : CF k, IsBaseChange h {τ} {π} → (∀ ξ : CF k, IsBaseChange h {ξ} (ξ.rk • {normPower K 0}) → ∃ τ' : CF k, FunctorialOperations.IsProduct {τ} {ξ} {τ'}) ∧ ∀ (τ' : CF k) B, IsBaseChange h {τ'} B →
    (π ∈ B ↔ ∃! ξ : CF k, IsBaseChange h {ξ} (ξ.rk • {normPower K 0}) ∧ FunctorialOperations.IsProduct {τ} {ξ} {τ'}) ∧
    (B = {π} ↔ ∃ χ : Hecke k, IsBaseChange h (isobaricOfHecke χ) {normPower K 0} ∧ {τ'} = twI χ {τ})

def OtherForms : Prop := ∀ D : Datum, D.IsLanglands → ∀ (k : Fld) [NumberField k] (s : ℕ) (E : Fin s → Fld) [∀ i, NumberField (E i)] (f : ∀ i, Isob (E i)), (∀ i, k ≤ E i ∧ AutomorphicTensorProduct.Unit (f i)) →
  ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] (w : Grp D k →* Γ) (p : Γ →* Gal k), Continuous w → (∀ z, (p (w z) : GQ) = D.gal z) →
  ∀ (m : ℕ) (r : Dual k E (fun i => AutomorphicTensorProduct.rank (f i)) ⋊[(permute k E _).comp p] Γ →* Lift.U m), (Continuous fun a : Dual k E (fun i => AutomorphicTensorProduct.rank (f i)) × Γ => r ⟨a.1, a.2⟩) →
    ∃ Y : Isob k, AutomorphicTensorProduct.rank Y = m ∧ Riemann Y 0 (poles Y) ∧ ∀ φ (ρ : D.Z → LocalLanglandsTheory.Mat m), IsGlobal D k f φ → (∀ z : Grp D k, ρ z = (r ⟨(φ z).left, w z⟩).val) →
      D.IsRep (inc k) ρ ∧ (Y.card = 1 ↔ LocalLanglandsTheory.Irreducible k D ρ) ∧ ∀ Y' : Isob k, AutomorphicTensorProduct.Unit Y' ∧ Compatible Y' D ρ ↔ Y' = Y

def Descents : Prop := Transfers ∧ FunctorialOperations.ExactOperations ∧ Extension ∧ CyclicDescent ∧ Clifford ∧ OtherForms

end MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
