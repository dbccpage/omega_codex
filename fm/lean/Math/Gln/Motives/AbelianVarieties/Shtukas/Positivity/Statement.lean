import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AnchoredPlaces

namespace ShtukaTheory.Positive
open Filter

structure Motive where
  O : Type
  [ring : Ring O]
  [algebra : Algebra ℤ_[2] O]
  V : GalRep ℤ_[2] O
  tr : O →ₗ[ℤ_[2]] ℤ_[2]
  small (I : Index) : Shtuka.Small (fun _ : I => V) tr
  character : ∃ (n : ℕ) (ι : O →ₐ[ℤ_[2]] Matrix (Fin n) (Fin n) ℚ_[2]), ∀ x, (ι x).trace = tr x
  d : O →ₗ[ℤ_[2]] O
  d_d (x) : d (d x) = x
  d_mul (x y) : d (x * y) = d y * d x
  tr_d (x) : tr (d x) = tr x
  scalar : ∀ g ∈ V.G, ∃ c : ℤ_[2], V.ρ g * d (V.ρ g) = c • 1
  frob (v : AlgebraicPrime) : v.p.Prime → v.p ∉ V.S → v.frob ∈ V.G → V.ρ v.frob * d (V.ρ v.frob) = (v.p : O) ^ 2
  traces : ∃ C : ℝ, ∀ v : AlgebraicPrime, v.p.Prime → C ≤ v.p → v.p ∉ V.S → v.frob ∈ V.G →
    ∃ u : ℤ, tr (V.ρ v.frob) = u ∧ |(u : ℝ)| ≤ C * v.p

attribute [instance] Motive.ring Motive.algebra

structure Motive.Fixed (m : Motive) (W : HeightedPlaceSystem) {I : Index} (v : Spot) (x : I → m.O) (q : I → ℤ) : Prop where
  prime : v.p.Prime
  notMem : v.p ∉ m.V.S
  degOne : v.frob ∈ m.V.G
  commute : ∀ᶠ i in I.𝒰, Commute (m.V.ρ v.frob) (x i)
  vec : ∀ᶠ ω in I.nearly fun _ => W.anchored m.V.G v,
    (W.fibre I ω 0).Vec (Shtuka.Z W (fun _ => m.V) 1) (fun i => m.V.conj (W.mover v (ω i)) (x i)) 0
  negligible : I.Negligible fun i => q i
  norm (n : I → ℕ) : I.Modulus n → ∀ᶠ i in I.𝒰, m.tr (m.d (x i) * x i) - q i ∈ mults ℤ_[2] ℤ_[2] (n i)

def Motive.IsPositive (m : Motive) (W : HeightedPlaceSystem) : Prop :=
  ∀ (I : Index) (v : Spot) (x : I → m.O) (q : I → ℤ), m.Fixed W v x q → ∀ᶠ i in I.𝒰, 0 ≤ q i

end ShtukaTheory.Positive
