import Gln.ZilberPink.SiegelEffective.ScaleArithmetic
import Gln.ZilberPink.Siegel.HeightBound.ArithmeticStatements
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex
open SiegelZilberPink.ScaleAuxiliaryFunction (AZ IntegralClosureRat K0 val intPolyEval Model Sep Sat HasPolyHouseBound PS)
open SiegelZilberPink.MumfordTateComplexityBound (Fld ThetaPointInField House)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def EffectiveAuxiliaryPrime : Prop := ∀ R₀ : ℕ, SiegelEffective.Big R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 0 R₀ ∧
  ∀ Y Nb : ℕ, 2 ≤ Y → 0 < Nb → Nb ≤ 2 ^ Y → ∃ l : ℕ, l.Prime ∧ Y < l ∧ l ≤ Y ^ c ∧ ¬ l ∣ Nb
def EffectiveDiscriminantBound : Prop := ∀ R₀ : ℕ, SiegelEffective.Big R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 0 R₀ ∧
  ∀ (k : Type) [Field k] [NumberField k], Real.log |(NumberField.discr k : ℝ)| ≤
  (Module.finrank ℚ k : ℝ) ^ c * ∑ p ∈ (NumberField.discr k).natAbs.primeFactors, Real.log p

end SiegelZilberPink.SiegelHeightBound
