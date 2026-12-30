import Gln.ZilberPink.SiegelEffective.ScaleArithmetic
import Gln.ZilberPink.Siegel.HeightBound.EquationStatements

set_option autoImplicit false
namespace SiegelEffective.Q
open MvPolynomial SiegelZilberPink SiegelZilberPink.ScaleAuxiliaryFunction

def SmallRelationsSuffice : Prop := ∀ (κ ι : Type) [Fintype κ] (S : κ → ℂ) (j : ι → κ) (R : ℕ), Big R → Fintype.card κ ≤ R →
  AlgebraicIndependent ℚ (S ∘ j) →
  (∀ i, ∃ P : MvPolynomial (Option ι) ℤ, P ≠ 0 ∧ PS P R (2 ^ R) ∧ aeval (fun o => S (o.elim i j)) P = 0) →
  ∃ 𝓔 : Finset (MvPolynomial κ ℤ), (∀ f ∈ 𝓔, PS f (E 5 R) (2 ^ E 5 R) ∧ aeval S f = 0) ∧
    ∀ x : κ → ℂ, (∀ f ∈ 𝓔, aeval x f = 0) → ∀ f : MvPolynomial κ ℤ, aeval S f = 0 → aeval x f = 0
def ThetaEquationsOfInputs : Prop := SiegelHeightBound.ThetaRelationsFinitelyGenerated → SmallRelationsSuffice → EffectiveThetaEquations

end SiegelEffective.Q
