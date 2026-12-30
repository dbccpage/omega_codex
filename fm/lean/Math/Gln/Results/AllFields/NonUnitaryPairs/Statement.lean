import Gln.Results.Clauses.AutomorphicForms.AbstractNumberField.Statement
import Gln.Results.Clauses.LFunctions.Growth.Statement

set_option autoImplicit false

open NumberField Filter Complex
open scoped Classical Pointwise

noncomputable section
namespace SectionsAndComplements.Close.NonUnitaryPairs
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model
open AutomorphicRepresentation (Rep Fam)
open CompletedLFunctionResults (Aux InverseLocalLFactor₂ epsAt globalEpsilon HasCompletedEulerProduct globalConductorNorm pol)

section
variable {F : Type} [Field F] [NumberField F] {n n' : ℕ}

def contra (z : ℂ) (a : RamanujanSelberg.Pl F → Multiset ℂ) (v : RamanujanSelberg.Pl F) : Multiset ℂ := (a v).map fun c => (RamanujanSelberg.q v : ℂ) ^ z / c
def Contra (π : Rep F n) (π' : Rep F n') (z : ℂ) : Prop := ∃ a, π.HasSatakeFamily a ∧ π'.HasSatakeFamily (contra z a)
def IsAbs (π : Rep F n) (z : ℂ) : Prop := π.HasSatakeFamily (contra z fun _ => {1})
def edge (P : Multiset ℂ) : Multiset ℂ := P.bind fun z => {z, 1 + z}

def IsEntireXiFunction (X : Aux F) (ψ : Fam F n) (u : Set ℝ) (P : Multiset ℂ) (E : ℂ → ℂ) : Prop := Differentiable ℂ E ∧ OrderLeOne E ∧ CompletedLFunctionResults.Growth E 0 ∧
  ∀ s : ℂ, (∀ x ∈ u, 1 - x < s.re) → ∃ y, HasCompletedEulerProduct X ψ s y ∧ E s = pol (edge P) s * y

variable (ε : LocalCorrespondence.EpsilonFactorFunction) (ψ : Fam F n)

structure Riemann (u : Set ℝ) (P : Multiset ℂ) (w : ℝ) : Prop where
  poles : ∀ z ∈ P, -z.re ∈ u
  equation (X : Aux F) (ψ') : CompletedLFunctionResults.IsDualParameterFamily ψ ψ' → ∃ E E', IsEntireXiFunction X ψ u P E ∧ IsEntireXiFunction X ψ' (-u) (P.map Neg.neg) E' ∧ (∀ s, E s = globalEpsilon ε X ψ s * E' (1 - s)) ∧
    ∀ s, E s = 0 → ∃ x ∈ u, s.re = 1 / 2 - x
  unramified : (∀ X : Aux F, ∀ᶠ v in cofinite, epsAt ε X ψ v = 1) ∧ ∀ᶠ v in cofinite, WeilDeligneDictionary.cond (ψ.fin v) = 0
  root : ∃ W : ℂ, ‖W‖ = w ∧ ∀ X s, globalEpsilon ε X ψ s = W * (globalConductorNorm ψ : ℂ) ^ (1 / 2 - s)

structure Mixed {ι : Type} [Fintype ι] {m : ι → ℕ} (φ : ∀ i, Fam F (m i)) (x : ι → ℝ) (P : ι → Multiset ℂ) : Prop where
  part (i) : Riemann ε (φ i) {x i} (P i) (globalConductorNorm (φ i) ^ (-x i))
  whole : Riemann ε ψ (Set.range x) (∑ i, P i) (∏ i, globalConductorNorm (φ i) ^ (-x i))
  factors (X : Aux F) (s) : (∀ v, InverseLocalLFactor₂ X ψ v s = ∏ i, InverseLocalLFactor₂ X (φ i) v s) ∧ globalEpsilon ε X ψ s = ∏ i, globalEpsilon ε X (φ i) s
  conductor : globalConductorNorm ψ = ∏ i, globalConductorNorm (φ i) ∧ ∀ i, 0 < globalConductorNorm (φ i)
  product (X : Aux F) (E) (E' : ι → ℂ → ℂ) : IsEntireXiFunction X ψ (Set.range x) (∑ i, P i) E → (∀ i, IsEntireXiFunction X (φ i) {x i} (P i) (E' i)) → ∀ s, E s = ∏ i, E' i s
end

section
variable (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) (F : Type) [Field F] [NumberField F]

def GrandRiemann : Prop := ∀ n r (m : Fin r → ℕ) (π : ∀ i, Rep F (m i)) (ψ : Fam F n) x (φ : ∀ i, Fam F (m i)), ψ.IsIsobaricSum rec π x → (∀ i, (π i).Rec rec (φ i)) →
  (∀ u, Isobaric rec ψ u ↔ Set.range x ⊆ u) ∧ (∃ P, Mixed ε ψ φ x P ∧ ∀ i z, (P i).count z = if IsAbs (π i) z then 1 else 0) ∧
  ∀ n' r' (m' : Fin r' → ℕ) (π' : ∀ j, Rep F (m' j)) (ψ' : Fam F n') x' (φ' : ∀ j, Fam F (m' j)) χ (τ : ∀ p : Fin r × Fin r', Fam F (m p.1 * m' p.2)),
    ψ'.IsIsobaricSum rec π' x' → (∀ j, (π' j).Rec rec (φ' j)) → ψ.IsTensorFamily ψ' χ → (∀ p, (φ p.1).IsTensorFamily (φ' p.2) (τ p)) →
    (∀ u, Isobaric rec χ u ↔ Set.range x + Set.range x' ⊆ u) ∧ (∀ p, Isobaric rec (τ p) {x p.1 + x' p.2}) ∧
      ∃ P, Mixed ε χ τ (fun p => x p.1 + x' p.2) P ∧ ∀ p z, (P p).count z = if Contra (π p.1) (π' p.2) z then 1 else 0

structure Exist : Prop where
  exponent (n) (π : Rep F n) : π.Cuspidal → ∃! x, π.HasCentralExponent₃ x
  sums (r) (m : Fin r → ℕ) (π : ∀ i, Rep F (m i)) : (∀ i, (π i).Cuspidal) →
    ∃ (ψ : Fam F (∑ i, m i)) (x : _) (φ : ∀ i, Fam F (m i)), ψ.IsIsobaricSum rec π x ∧ ∀ i, (π i).Rec rec (φ i)
  abs (z : ℂ) : ∃ π : Rep F 1, π.Cuspidal ∧ π.HasCentralExponent₃ (-z.re) ∧ IsAbs π z
  contra (n) (π : Rep F n) (x) (z : ℂ) : π.Cuspidal → π.HasCentralExponent₃ x → ∃ π' : Rep F n, π'.Cuspidal ∧ π'.HasCentralExponent₃ (-x - z.re) ∧ Contra π π' z

def AutomorphicFormDictionary : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (σ : k ≃+* F) n (ψ : Fam F n) A, Has σ ψ A →
  (∀ X, globalEpsilon ε X ψ = epsilon A) ∧ IsConductor A (globalConductorNorm ψ) ∧ (∀ u, Isobaric rec ψ u ↔ Growth.exponents A ⊆ u) ∧
    Riemann ε ψ (Growth.exponents A) (Growth.allPoles A) ‖epsilon A (1 / 2)‖
end

def Result : Prop := MainClauses.ArithmeticGeometry.Models ∧
  (∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], GrandRiemann ε rec F ∧ Exist rec F ∧ AutomorphicFormDictionary ε rec F) ∧
  Growth.Exponents ∧ Growth.AllSums ∧ Growth.AllPairs

end SectionsAndComplements.Close.NonUnitaryPairs
