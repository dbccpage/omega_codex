import Gln.Results.AllFields.ZerosAndPoles.Steps
import Gln.Results.Clauses.LFunctions.Growth.Statement
import Gln.Results.Clauses.AutomorphicForms.Functoriality.Statement
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.Defs

set_option autoImplicit false

open NumberField Filter Matrix Complex
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry.Growth
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob dualI)
open Transfer (Grp IsGlobal IsNorm)

variable {k : Fld} [NumberField k]

def Continues (L : AutomorphicTensorProduct.Pl k → ℂ → ℂ) (G : ℂ → ℂ) (H : Set ℂ) (Λ : ℂ → ℂ) : Prop := Meromorphic Λ ∧ ∀ s ∈ H, G s ≠ 0 ∧ HasProd (fun v => (L v s)⁻¹) (Λ s * G s)
def IsComplete (A : Isob k) : (ℂ → ℂ) → Prop := Continues (localLFactorInv A) (inverseArchimedeanLFactor A) {s | ∀ x ∈ exponents A, 1 - x < s.re}
def polesAt (A : Isob k) (s : ℂ) : ℕ := A.count (normPower k (-s)) + A.count (normPower k (1 - s))
def part (A : Isob k) (x : ℝ) : Isob k := A.filter fun π => x ∈ exponents {π}

structure IsOrder (ord : Isob k → ℂ → ℤ) : Prop where
  order (A) : (∃ Λ, IsComplete A Λ) ∧ ∀ Λ, IsComplete A Λ → ∀ s, meromorphicOrderAt Λ s = ord A s
  members (A s) : ord A s = (A.map fun π => ord {π} s).sum
  dual (A s) : ord (dualI A) (1 - s) = ord A s
  twist (A s) (x : ℝ) : ord (A.map (normTwist x)) s = ord A (s + x)
  formula (A s) : 0 ≤ ord (part A (1 / 2 - s.re)) s ∧ ord A s = ord (part A (1 / 2 - s.re)) s - polesAt A s
  zeros (A) (x : ℝ) : (x ∈ exponents A ↔ {s | s.re = 1 / 2 - x ∧ 0 < ord A s}.Infinite) ∧ (x ∈ exponents A ↔ ∃ s, s.re = 1 / 2 - x ∧ 0 < ord A s)
  apart (A) : (∀ x ∈ exponents A, x + 1 / 2 ∉ exponents A) → ∀ s, 0 < polesAt A s → ord A s = -polesAt A s
  cancel : (∀ π : CF k, {s | 0 ≤ ord {π, normPower k (1 - s)} s}.Infinite) ∧ ∀ s, ord {normPower k (1 - s)} s = -1

def Orders : Prop := ∀ (k : Fld) [NumberField k], (∃! ord : Isob k → ℂ → ℤ, IsOrder ord) ∧ ∀ (A : Isob k) Ξ f, IsContinuation A Ξ f →
  IsComplete A (fun s => Ξ s / ((allPoles A).map fun z => (s - z) * (s - 1 - z)).prod) ∧ (A ≠ 0 → ¬OrderLtOne Ξ) ∧ (∀ Ξ' f', IsContinuation A Ξ' f' → Ξ' = Ξ ∧ f' = f) ∧
  ∀ B Ξ' f', IsContinuation B Ξ' f' → IsContinuation (A + B) (Ξ * Ξ') (f * f')

def ForParameters (P : ∀ {D : Datum} {k : Fld} [NumberField k] {s : ℕ} {E : Fin s → Fld} [∀ i, NumberField (E i)] {f : ∀ i, Isob (E i)}, (Grp D k →* Lift.L k f) → Prop) : Prop :=
  ∀ D : Datum, D.IsLanglands → ∀ (k : Fld) [NumberField k] (s : ℕ) (E : Fin s → Fld) [∀ i, NumberField (E i)] (f : ∀ i, Isob (E i)), (∀ i, k ≤ E i ∧ AutomorphicTensorProduct.Unit (f i)) →
    ∀ φ, IsGlobal D k f φ → P φ

def Lifts : Prop := ForParameters fun {D k} _ _ {E} _ {f} φ => ∀ (m : ℕ) (r : Lift.L k f →* Lift.U m) (l : Lift.Parameters k f) (F : Lift.Constituents k),
  (Continuous fun a : Dual k E (fun i => AutomorphicTensorProduct.rank (f i)) × Gal k => r ⟨a.1, a.2⟩) → F.ListsConstituents r l → let C := Continues (fun v => euler (RamanujanSelberg.q v) (F.artin v)) F.archimedeanLFactorInv {s | 1 < s.re}
  let a (v : AutomorphicTensorProduct.Pl k) (Φ : WW k (ptV k v).P) := (r (l.fin v (Φ, 1))).val.trace
  ∃ T : Multiset ℝ, (∀ (τ : ℝ) ν, IsNorm D k (-(τ * I)) ν → T.count τ = Transfer.multiplicity (r.comp φ) ν) ∧ T.count 0 = Transfer.multiplicity (r.comp φ) 1 ∧
    (1 < m → Irred ((Submonoid.subtype _).comp (r.comp φ)) → T = 0) ∧
    ((∃ Λ, C Λ) ∧ ∀ Λ, C Λ → (∀ τ : ℝ, meromorphicOrderAt Λ (1 + τ * I) = (-T.count τ : ℤ) ∧ meromorphicOrderAt Λ (τ * I) = (-T.count τ : ℤ)) ∧
      (∀ s, (meromorphicOrderAt Λ s < 0 → s.re = 0 ∨ s.re = 1) ∧ (0 < meromorphicOrderAt Λ s → s.re = 1 / 2)) ∧ (0 < m → {s | 0 < meromorphicOrderAt Λ s}.Infinite)) ∧
    ∀ Φ : ∀ v, WW k (ptV k v).P, (∀ v, deg k (ptV k v).P (Φ v) = -1) →
      GeneralLinearForms.MainStatements₂.PrimeSum (fun v => a v (Φ v)) (Joint.primeNumberMainTerm T) ∧ Joint.HasLogarithmicMean (fun v => a v (Φ v)) (T.count 0)

open FunctorialOperations in
def ComplexLifts : Prop := ForParameters fun {D k} _ _ _ _ {f} φ => ∀ x m (r : _ →* GL (Fin m) ℂ) Y (y : ℝ), IsHolomorphic r → IsComplexLift f x r Y →
  let V : Submodule ℂ (Fin m → ℂ) := ⨅ z, LinearMap.ker ((r (central x z)).val - exp (z * y) • 1).mulVecLin
  AutomorphicTensorProduct.rank (part Y y) = Module.finrank ℂ V ∧ ∀ (τ : ℝ) ν, IsNorm D k (-(τ * I)) ν →
    Y.count (normPower k (y - τ * I)) = Module.finrank ℂ (V ⊓ ⨅ g, LinearMap.ker ((r (compact (φ g))).val - ν g • 1).mulVecLin : Submodule ℂ (Fin m → ℂ))

def Result : Prop := Growth.Result ∧ Transfers ∧ Lift.GrandRiemann ∧ FunctorialOperations.ComplexLifts ∧ Orders ∧ Lifts ∧ ComplexLifts

end MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles
