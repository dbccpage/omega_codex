import Gln.ZilberPink.SiegelEffective.ScaleArithmetic
import Gln.ZilberPink.Siegel.SiegelMethodStatements
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def A1n : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, SiegelEffective.Big R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ c' η : ℝ, c'⁻¹ ≤ SiegelEffective.E 4 R₀ ∧
  0 < c' ∧ c' ≤ c ∧ 0 < η ∧ Ray g c c' η

end SiegelZilberPink
