import Mathlib
import Gln.ZilberPink.ModularEffective.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularEffective.C

open MvPolynomial
open ZilberPinkTori (td)

noncomputable section

def PrimeRelationsBaseChange : Prop :=
  ∀ (n : ℕ) (k0 : IntermediateField ℚ ℂ), (∀ z : ℂ, IsAlgebraic k0 z → z ∈ k0) → ∀ ξ : Fin n → ℂ,
    (Ideal.map (MvPolynomial.map (algebraMap k0 ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) k0 →ₐ[k0] ℂ))).IsPrime ∧
    ZilberPinkModular.transcendenceDimension (Ideal.map (MvPolynomial.map (algebraMap k0 ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) k0 →ₐ[k0] ℂ))) = td k0 ξ

end

end ModularEffective.C
