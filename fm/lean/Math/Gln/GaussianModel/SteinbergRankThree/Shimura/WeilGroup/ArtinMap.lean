import Gln.GaussianModel.SteinbergRankThree.Shimura.WeilGroup.Defs
import Gln.GaussianModel.MaassForms.TwoLegs.Square.ThetaCodes

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Motives Filter Topology
open GaussianFoundations.Ideles (Place pnorm primeClass)
open Maass.Legs (Factors Selects)
open Maass.Legs.Square (IsThetaCode selecting)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z : Flow} {F : Type} [Field F] [NumberField F]

structure Artin.IsTrue (A : Artin Z F) (N : Cover Θ Z) (div : Place F → L.Div) : Prop where
  factors : Factors Θ.primes div
  index : A.group.index = Module.finrank ℚ F
  frobenius {M : ℕ} : M ≠ 0 → ∀ᶠ x in likely Θ.primes, ∀ 𝔭, Selects Θ.primes div x.1 x.2 𝔭 →
    ∀ z ∈ N.act.periods x.2, Z.pos z = Real.log (pnorm 𝔭) → ∃ u ∈ Ideles.U F M, (z, primeClass 𝔭 * u) ∈ A.rel
  theta {B : Ideles.Class F → L.Sub Unit} {z c} : IsThetaCode div B → (∀ d, N.field (B d)) → (z, c) ∈ A.rel → ∀ d, N.act z (B d) = B (d * c)
  code {Y : Flow} {ι : Type} [Finite ι] {θ : Classes Θ.primes Y} {B : Y → L.Sub ι} : θ.IsCode B → (∀ y, N.field (B y)) →
    (∀ᶠ 𝔭 in cofinite, selecting Θ.primes div 𝔭 ⊆ θ.given) → ∀ z ∈ A.group, ∃ w, Y.pos w = Z.pos z ∧ ∀ y, N.act z (B y) = B (y * w)

end SteinbergRankThree
