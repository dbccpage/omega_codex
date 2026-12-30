import Gln.Results.Clauses.LFunctions.LanglandsLifts.Defs
import Gln.Results.Clauses.LFunctions.Poles.Statement

set_option autoImplicit false

open NumberField Filter Matrix Complex
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Lift
open LocalLanglandsTheory AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)

def GrandRiemann : Prop := IsRecs rec' ∧ ∀ (k : Fld) [NumberField k] (s : ℕ) (E : Fin s → Fld) [∀ i, NumberField (E i)] (f : ∀ i, Isob (E i)), (∀ i, k ≤ E i ∧ AutomorphicTensorProduct.Unit (f i)) →
  LocalParameters k f ∧ Nonempty (Parameters k f) ∧
  ∀ (m : ℕ) (r : L k f →* U m), (Continuous fun a : Dual k E (fun i => AutomorphicTensorProduct.rank (f i)) × Gal k => r ⟨a.1, a.2⟩) →
  ∃ (F : Constituents k) (Y : Isob k) (μ : Multiset ℂ) (C : ℝ) (η : ℂ) (Λ : ℂ → ℂ), (∀ (l : Parameters k f) (F' : Constituents k), F'.ListsConstituents r l ↔ F' = F) ∧
    Completes (fun v => euler (RamanujanSelberg.q v) (F.artin v)) μ (poles Y) C η Λ ∧ (∀ z, (μ.map fun x => (Gammaℝ (z + x))⁻¹).prod = F.archimedeanLFactorInv z) ∧
    (∀ z, Λ z = 0 → z.re = 1 / 2) ∧
    (∀ᶠ v in cofinite, F.deligneLanglandsEpsilonFactor v = 1) ∧ (∀ z, η * (C : ℂ) ^ (1 / 2 - z) = F.epsInf * ∏ᶠ v, F.deligneLanglandsEpsilonFactor v z) ∧
    (∀ v z, euler (RamanujanSelberg.q v) (F.artin v) z = ParameterLFactorInv (F.fin v) z) ∧
    AutomorphicTensorProduct.Unit Y ∧ AutomorphicTensorProduct.rank Y = m ∧ (∀ v, finiteParameter (ptV k v) Y = F.fin v) ∧ realParameter Y = F.real ∧ complexParameter Y = F.complex ∧
    ∀ Y' : Isob k, AutomorphicTensorProduct.Unit Y' → (∀ᶠ v in cofinite, finiteParameter (ptV k v) Y' = F.fin v) → Y' = Y

end MainClauses.ArithmeticGeometry.Lift
