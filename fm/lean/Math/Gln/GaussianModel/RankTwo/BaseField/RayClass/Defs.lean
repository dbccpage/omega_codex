import Gln.GaussianModel.MaassForms.TwoLegs.Covers.LargeCovers
import Gln.GaussianModel.MaassForms.TwoLegs.Covers.PlacesOverPrimes
import Gln.GaussianModel.Foundations.Motives.NumberFields.Statement
import Gln.GaussianModel.Foundations.Theta.FaithfulCodes

noncomputable section
namespace RayClassTheory
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Motives Filter Topology
open GaussianFoundations.Ideles (Place pnorm DegOne)
open GaussianFoundations.Theta (IsTheta)
open Maass.Legs (Factors Selects)
variable {L : Lin} [World L] {F : Type} [Field F] [NumberField F] {Θ : Integers.Theta L} {Z : Flow}

structure IdeleCode (div : Place F → L.Div) (N : ℕ) where
  D : PrimeDivisors L (Spot F)
  div_eq (𝔭) : D.div (some 𝔭) = (Module.finrank ℚ F : ℝ) • div 𝔭
  level : ℕ
  A : Ideles.Class F → L.Sub Unit
  isTheta : IsTheta D level A
  faithful (u) : (∀ z, A (z * u) = A z) → u ∈ Ideles.U F N

variable [Sheaves L] [Places L]

def HasNumberFields (Θ : Integers.Theta L) : Prop := ∃ M : Cover Θ (.prod GalQ), TrueFrobenius M

structure Part (div : Place F → L.Div) (N : Cover Θ Z) where
  factors : Factors Θ.primes div
  lie : Z.Lie
  S : Subgroup Z
  isOpen : IsOpen (S : Set Z)
  index : S.index = Module.finrank ℚ F
  Fr : DegOne F → S
  pos_Fr (𝔭) : Z.pos (Fr 𝔭) = Real.log (pnorm 𝔭.1)
  period : ∀ᶠ x in likely Θ.primes, ∀ 𝔭 : DegOne F, Selects Θ.primes div x.1 x.2 𝔭 → ∃ u : S, IsConj (Fr 𝔭) u ∧ u.1 ∈ N.act.periods x.2
  exists_prime : ∀ᶠ x in likely Θ.primes, ∀ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 → ∀ w : S, IsConj u w → ∃ 𝔭, IsConj (Fr 𝔭) w
  eq_of_isConj : ∀ᶠ 𝔭 in cofinite, ∀ 𝔮, IsConj (Fr 𝔭) (Fr 𝔮) → 𝔭 = 𝔮
  mem_of_commute : ∀ᶠ 𝔭 in cofinite, ∀ g, Commute g (Fr 𝔭).1 → g ∈ S

end RayClassTheory
