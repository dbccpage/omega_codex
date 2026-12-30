import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Defs
import Gln.Motives.AbelianVarieties.Covers.Group

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Positive.Cover
open AbelianMotives MeasureTheory Set

variable {𝒲 : HeightedPlaceSystem} (X : Colours 𝒲)

structure Stage (k : ℕ) (p : Nat.Primes) (N : OpenNormalSubgroup GalQ) where
  Pl : Nat.Primes → Type 1
  [measurableSpace : ∀ q, MeasurableSpace (Pl q)]
  law (q) : Measure (Pl q)
  [probability : ∀ q, IsProbabilityMeasure (law q)]
  pl {q} : Pl q → 𝒲.Place
  charPlace {q} (x : Pl q) : 𝒲.char (pl x) = q.val
  measurePreservingPlace (q) : MeasurePreserving pl (law q) (𝒲.above q.val)
  L : CompositumGroupData X.G (GalQ ⧸ N.toSubgroup)
  Good : Set Nat.Primes
  g (q) : Pl q → L.G
  measurable (q) : Measurable (g q)
  central {q} : q ∈ Good → ∀ γ, (law q).map (fun x => γ * g q x * γ⁻¹) = (law q).map (g q)
  Meets (x : Pl p) (c : Z L.G) (r h Δ : ℝ) : Prop
  good (q : Nat.Primes) : X.q₀ ≤ q.val → q ∈ Good
  frob (q : Nat.Primes) : X.q₀ ≤ q.val → ∀ᵐ x ∂law q, L.φ (g q x) = X.g (pl x) ∧ L.κ (g q x) = 𝒲.frob (pl x)

attribute [instance] Stage.measurableSpace Stage.probability

end ShtukaTheory.Positive.Cover
