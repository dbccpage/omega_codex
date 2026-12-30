import Gln.Motives.AbelianVarieties.Model.UltraMatrices
import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.Covers
import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.Defs
import Gln.GaussianModel.Foundations.Motives.Conductors.Main

noncomputable section
namespace ShtukaTheory.ModelOverPrimes
open GaussianFoundations (Lin Sheaves Places Flow)
open GaussianFoundations.Integers (placesOver)
open MeasureTheory

structure Tied {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] (Zn : Zones L) {Z : Flow} (c : GaussianFoundations.Curve L Z) (γ : Z →ₜ* GalQ) : Prop where
  isMatch : GaussianFoundations.Motives.Conductors.Matches γ c
  surjective : Function.Surjective γ
  ord_eq (p : Nat.Primes) : 5 ≤ p.val → Zn.primes.ord p =ᵐ[volume] c.ord p
  frob (p : Nat.Primes) : 5 ≤ p.val → ∀ᵐ v ∂placesOver Zn.primes p, ∀ u : AlgebraicPrime, Zn.Selects v u → ∀ z ∈ c.stab v, Z.pos z = Real.log p →
    ∃ σ, u.IsFrob σ ∧ σ⁻¹ * γ z ∈ GaussianFoundations.Motives.inertia p

end ShtukaTheory.ModelOverPrimes

namespace AbelianMotives
open GaussianFoundations ShtukaTheory.ModelOverPrimes

structure Base where
  L₀ : Lin
  [baseModelZero : World L₀]
  [sheaves₀ : Sheaves L₀]
  [places₀ : Places L₀]
  Θ : Integers.Theta L₀
  F : Motives.Frobenii Θ.primes
  ground : SlidingFunctions.Ground Θ F
  spread : Motives.GaloisCurveConstruction.Spread Θ Θ.primes
  Z : Flow
  E : SlidingFunctions.Extension Θ F Z
  packets : SlidingFunctions.HasPackets (ground.tower E)
  L : Lin
  [world : World L]
  [sheaves : Sheaves L]
  [places : Places L]
  R : Integers.Realisation E.toCover L
  zones : Zones L
  mx : Mx zones
  tied : Tied zones R.curve E.galois

attribute [instance] Base.baseModelZero Base.sheaves₀ Base.places₀ Base.world Base.sheaves Base.places

def ModelBaseHypothesis : Prop := Nonempty Base

end AbelianMotives
