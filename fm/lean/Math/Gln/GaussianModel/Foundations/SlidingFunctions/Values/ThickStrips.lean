import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Defs

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z)

structure IsConstant (S : Set Site) (B : ℝ) (y : L.SubspaceFlag) : Prop where
  neutral : y.In (Neutral ·)
  on : y.In (On S ·)
  mean_eq : y.mean = 0
  moment : y.MomentLE B

structure Tower.IsValue (Y : Z → L.SubspaceFlag) (S : Set Site) (B C h δ ε t P₀ P : ℝ) (v : L.Place) (z z' : Z) (Λ : L.SubspaceFlag → ℝ) : Prop where
  isPairing : IsPairing C Λ
  holds {y} {r : ℝ} : IsConstant S B y → window D 1 P₀ {ω | response ω.2 (D.thick h (Z.pos z - t) ω) y (Y (z * T.θ ω)) < r} ≤ 2⁻¹ → r - ε ≤ Λ y
  fixed {y} {γ : Aut L} : IsConstant S B y → On S (Aut.graph γ) →
    window D 1 P {ω | δ < rampDist ω.2 (D.thick h (Z.pos z' - t) ω) (γ • Y (z' * T.θ ω)) (Y (z' * T.θ ω))} ≤ 2⁻¹ → |Λ (γ • y) - Λ y| ≤ ε
  le_rampPairing_of_small_defect {y} : IsConstant S B y → window D 1 P {ω | δ < rampDist ω.2 (D.thick h (Z.pos z' - t) ω) (Y z') (Y (z' * T.θ ω))} ≤ 2⁻¹ →
    ∀ᶠ a in 𝓝[>] 0, Λ y ≤ response v a (Y z') y + ε

class Thick : Prop where
  thin (B : ℝ) : ∀ ε > 0, ∃ δ > 0, ∀ U ∈ 𝓝 (1 : Z), ∀ᶠ j : ℕ in atTop, ∀ H m, Tame j H → IsMarking B (1 / 2) m → T.Steady U H δ m →
    ∀ t, ∀ ξ ≥ log j ^ 2, ∀ P ≥ log j ^ 2, ∫ z in unitBand Z ξ,
      ∫ ω, rampDist ω.2 (D.thick (exp (-log j ^ 2)) (Z.pos z - t) ω) (T.avg m t z) (T.avg m t (z * T.θ ω)) ∂window D 1 P ≤ ε
  thick (B : ℝ) : ∃ C, ∀ ε > 0, ∃ h > 0, ∃ δ > 0, ∀ U ∈ 𝓝 (1 : Z), ∀ᶠ j : ℕ in atTop, ∀ H m, Tame j H → IsMarking B (1 / 2) m → T.Steady U H δ m →
    ∀ S : Set Site, S.Countable → ∀ (t) (p : Nat.Primes), inertia p ≤ H → (∀ u ∈ T.inertia p, ∀ ζ, m (ζ * u) = m ζ) →
      ∀ᵐ v ∂placesOver D p, ∀ k : ℕ, log j ^ 2 ≤ k * log p → ∀ P₀ ≥ log j ^ 2, ∀ P ≥ log j ^ 2,
        volume {z ∈ unitBand Z (-2) | ¬∃ Λ, T.IsValue (T.avg m t) S B C h δ ε t P₀ P v z (z * T.θ (p, v) ^ k) Λ} ≤ .ofReal ε

end GaussianFoundations.SlidingFunctions
