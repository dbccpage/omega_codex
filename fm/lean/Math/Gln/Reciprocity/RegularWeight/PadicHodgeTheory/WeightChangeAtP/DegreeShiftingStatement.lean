import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.NonpolarisedIwahoriLifting
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.DegreeShifting

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AdelicSymplecticBasics (Pl Fv)
open NormFunctor ChangeOfWeight
set_option linter.unusedVariables false

noncomputable section
namespace SemistableCompatibility.T
def IwahoriDegreeShifting : Prop := ∀ m : ℕ, 1 < m → ∃ lo hi : ℕ → ℤ, (∀ A, lo A ≤ hi A) ∧ ∀ (l : ℕ) [Fact l.Prime],
  ∃ rad : ℕ → ℝ → ℝ → ℝ, (∀ a δ₀ ε, 0 < δ₀ → 0 < ε → 0 < rad a δ₀ ε) ∧
  ∀ (L : Fld) [NumberField L] [IsCMField L] (ι : Ql l ≃+* ℂ) (J : LvJ L m) (S : Finset (Pl L)) (E₀ : Fld)
    (R' : Rep m (Ol l)) (a : ℕ) (δ₀ : ℝ), AdmissibleFieldData l m L E₀ S → (∀ z : Qb, z ^ l = 1 → z ∈ L) → IsHyperspecialOutsideLevel l J S →
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → 2 * m ≤ PerfectRingCohomology.deg l L P) →
    (∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w m) → IsPrincipalCongruenceLevel l J → IsRep (Gal L) R' →
    (∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → Unram L P R') → CyclotomicGramBound L a R' → 0 < δ₀ →
    DegreeShiftingAllWeights ι J S E₀ (fun A => torBoxS l m (lo A) (hi A)) R' δ₀ (rad a δ₀)
end SemistableCompatibility.T
