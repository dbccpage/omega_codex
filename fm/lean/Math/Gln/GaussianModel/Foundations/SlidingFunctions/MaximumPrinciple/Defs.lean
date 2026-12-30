import Gln.GaussianModel.Foundations.SlidingFunctions.Box.Defs

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window HoldsForMostPlaces)
variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) (M : Coefs ℓ)

variable {M} in
class Maximum (B : Frame M) : Prop where
  out : ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, ∀ (t) (p : Nat.Primes) (k : ℕ), M.Good p → High n (k * log p - 2) → ∀ᵐ v ∂placesOver D p, ∀ᶠ a in 𝓝[>] 0,
    3 / 4 ≤ response v a (T.box c B N n 0 t (Z.real (k * log p - 1))) (T.natural c M N n 0 0 (T.θ (p, v) ^ k))

class TraceLocalUpperBound : Prop where
  out : ∃ δ > (0 : ℝ), ∀ᶠ p : Nat.Primes in cofinite, ∀ᵐ v ∂placesOver D p, .ofReal δ ≤
    window D 1 (log p - 1) {ω | δ * |(M.int M.f 0 (T.galois (T.θ (p, v))) : ℝ)| ≤ |(M.int M.f 0 (T.galois (T.θ ω)) : ℝ)|}

class EveryPrime : Prop where
  out {r β Q x} {Φ : Z → ℝ} : M.Pure r β Q → M.IsIntegral x → Continuous Φ → T.Slide c M (fun _ => Φ) → (∃ C, ∀ ζ, |Φ ζ| ≤ C * exp (β * Z.pos ζ)) →
    (∀ ε > 0, HoldsForMostPlaces D fun ω => |M.int x 0 (T.galois (T.θ ω)) - Φ (T.θ ω)| ≤ ε * (ω.1 : ℝ) ^ β) →
    ∀ p : Nat.Primes, M.Good p → (∀ u ∈ T.inertia p, ∀ ζ, Φ (ζ * u) = Φ ζ) → ∀ᵐ v ∂placesOver D p,
      (∃ C : ℝ, ∀ k > 0, M.Small x (T.galois (T.θ (p, v) ^ k)) (C ^ k)) →
        Tendsto (fun k : ℕ => (M.int x 0 (T.galois (T.θ (p, v) ^ k)) - Φ (T.θ (p, v) ^ k)) / (p : ℝ) ^ (k * β)) atTop (𝓝 0)

end GaussianFoundations.SlidingFunctions
