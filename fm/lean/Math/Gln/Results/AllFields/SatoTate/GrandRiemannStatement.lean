import Gln.Results.AllFields.Lifts.Defs
import Gln.Results.AllFields.NonUnitaryPairs.Statement

set_option autoImplicit false

open NumberField Matrix Complex
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.Gb
open MainClauses.ArithmeticGeometry FunctorialLifts
open AutomorphicRepresentation (Rep Fam)
open Model (Isobaric)

variable (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) {F : Type} [Field F] [NumberField F]

def HasExponents {n : ℕ} (ψ : Fam F n) (ξ : Fin n → ℝ) : Prop :=
  ∃ (c : ℕ) (d : Fin c → ℕ) (π : ∀ j, Rep F (d j)) (x : Fin c → ℝ), ψ.IsIsobaricSum rec π x ∧ Finset.univ.val.map ξ = ∑ j, Multiset.replicate (d j) (x j)

variable {s m : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ}

structure IsLFunction (r : LGroup ℂ F E n →* GL (Fin m) ℂ) (ψ : ∀ i, Fam (E i) (n i)) (χ : Fam F m) : Prop where
  riemann : ∃ (c : ℕ) (d : Fin c → ℕ) (π : ∀ j, Rep F (d j)) (y : _) (φ : _) (P : _), χ.IsIsobaricSum rec π y ∧ Isobaric rec χ (Set.range y) ∧ (∀ j, (π j).Rec rec (φ j)) ∧
    NonUnitaryPairs.Mixed ε χ φ y P ∧ ∀ j z, (P j).count z = if NonUnitaryPairs.IsAbs (π j) z then 1 else 0
  exponents (ξ : ∀ i, Fin (n i) → ℝ) (η : Fin m → ℝ) : (∀ i, HasExponents rec (ψ i) (ξ i)) → HasExponents rec χ η → ∀ (z : ℂ) (a : Dual ℂ F E n), (∀ i t, (a i t).val = diagonal fun b => exp (z * ξ i b)) →
    (r ⟨a, 1⟩).val.trace = ∑ b, exp (z * η b)
  line (x : Fin s → ℝ) (y : ℝ) : (∀ i, Isobaric rec (ψ i) {x i}) → (∀ z, (r (central x z)).val = exp (z * y) • 1) → Isobaric rec χ {y} ∧ ∃ P, NonUnitaryPairs.Riemann ε χ {y} P (CompletedLFunctionResults.globalConductorNorm χ ^ (-y))
  unitary : (∀ i, Isobaric rec (ψ i) {0}) → Isobaric rec χ {0} ∧ ∃ T, HasPoles ε χ T
  contragredient (χ') : CompletedLFunctionResults.IsDualParameterFamily χ χ' ↔ IsFunctorialLift (dual r) ψ χ'

variable (F) in
def GrandRiemann : Prop := (∀ n (ψ : Fam F n), Isobaric rec ψ .univ → ∃ ξ, HasExponents rec ψ ξ) ∧
  ∀ (s : ℕ) (E : Fin s → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] (n : Fin s → ℕ) (ψ : ∀ i, Fam (E i) (n i)), (∀ i, Isobaric rec (ψ i) .univ) →
    (∀ v : RamanujanSelberg.Pl F, (∃ ι, IsOver v ι) ∧ ∀ ι, IsOver v ι → ∃ l N, IsFin ψ v ι l N) ∧ (∀ θ : AlgebraicClosure F →+* ℂ, ∃ l, IsInf ψ θ l) ∧
    ∀ (m : ℕ) (r : LGroup ℂ F E n →* GL (Fin m) ℂ), IsHolomorphic r → IsHolomorphic (dual r) ∧ (IsIrreducible r → ∀ x, ∃ y : ℝ, ∀ z, (r (central x z)).val = exp (z * y) • 1) ∧
      One (IsFunctorialLift r ψ) ∧ ∀ χ, IsFunctorialLift r ψ χ → IsLFunction ε rec r ψ χ

end SectionsAndComplements.Close.Gb
