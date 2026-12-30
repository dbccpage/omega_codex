import Gln.GaussianModel.Foundations.SlidingFunctions.Defs

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ}

def Digits.low (R : Digits L ℓ) (s j n : ℕ) : L.SubspaceFlag := R.q (ones (({0} ×ˢ Finset.range s ×ˢ Finset.Ico j n).map .inl))

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) (c : Lead R) (M : Coefs ℓ)

class WeakBound : Prop where
  out (B K : ℝ) : ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, n ≤ K * N → ∀ A : Style M Z, A.Fits B N → A.shift = 0 → ∀ t z, High n (Z.pos z) →
    T.load A z / √M.s - ε ≤ ‖T.narrow c N n A t z‖

class Ladder : Prop where
  lower (B : ℝ) : ∃ κ > (0 : ℝ), ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ N > 0, 10 * N ≤ j → ∀ n ∈ Icc j (2 * j), ∀ A : Style M Z, A.Fits B j →
    ∀ t z, High n (Z.pos z) → d2 (T.narrow c N n A t z + κ • R.low M.s j n) (T.narrow c N j A t z + κ • R.low M.s j n) ≤ ε j
  norm (B : ℝ) : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ N > 0, 10 * N ≤ j → ∀ n ≥ j, ∀ A : Style M Z, A.Fits B j → ∀ t z, High n (Z.pos z) →
    |‖T.narrow c N n A t z‖ ^ 2 - ‖T.narrow c N j A t z‖ ^ 2| ≤ ε j
  window (B : ℝ) (C : ℕ) : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ N > 0, 10 * N ≤ j → ∀ n ≥ j, ∀ A A' : Style M Z, A.Fits B j → A'.Fits B j →
    ∀ h ∈ Icc ((j : ℝ) ^ C)⁻¹ (j ^ C), ∀ t z P, High n (Z.pos z) → High n P →
      let δ (l ω) := rampDist ω.2 (D.thick h (Z.pos z - t) ω) (T.narrow c N l A t z) (T.narrow c N l A' t (z * T.θ ω))
      ∫ ω, |δ n ω - δ j ω| ∂window D 1 P ≤ ε j
  prime (B : ℝ) (C : ℕ) : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ N > 0, 10 * N ≤ j → ∀ n ≥ j, ∀ (t ξ) (p : Nat.Primes), M.Good p → High n ξ →
    2 * log p ≤ ξ → WithError D p (ε j) fun v η => ∀ a ≥ exp (ξ - t) / j ^ C * D.ord p v, ∀ A A' : Style M Z, A.Fits B j → A'.Fits B j →
      ∀ z z', Z.pos z = ξ ∨ Z.pos z = ξ + log p → Z.pos z' = ξ ∨ Z.pos z' = ξ + log p →
        let δ (l) := rampDist v a (T.narrow c N l A t z) (T.narrow c N l A' t z')
        δ j ≤ δ n + η ∧ (z = z' → δ n ≤ δ j + η)
  le_norm (B : ℝ) : ∃ C, ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, ∀ A : Style M Z, A.Fits B N → A.shift = 0 → ∀ t z, High n (Z.pos z) →
    T.load A z / √M.s - C / √N ≤ ‖T.narrow c N n A t z‖

end GaussianFoundations.SlidingFunctions
