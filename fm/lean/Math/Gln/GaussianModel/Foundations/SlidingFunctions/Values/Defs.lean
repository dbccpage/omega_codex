import Gln.GaussianModel.Foundations.SlidingFunctions.Defs

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z)

def Tower.Steady (U : Set Z) (H : Subgroup GalQ) (δ : ℝ) (m : Z → L.SubspaceFlag) : Prop :=
  ∃ e : Z → ℝ, Integrable e ∧ ∫ ζ, e ζ ≤ δ ∧ ∀ ζ, ∀ u ∈ U, T.galois u ∈ H → d2 (m (ζ * u)) (m ζ) ≤ e ζ

structure Tower.Fine (j : ℕ) (H : Subgroup GalQ) (m : Z → L.SubspaceFlag) : Prop extends IsMarking j (log j) m where
  tame : Tame j H
  steady : T.Steady {u | |Z.pos u| ≤ exp (-j)} H (exp (-√j)) m

class Values : Prop where
  norm : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ H m, T.Fine j H m → ∃ a, ∀ t, ∀ ξ ≥ log j ^ 2, ∫ z in unitBand Z ξ, |‖T.avg m t z‖ ^ 2 - a| ≤ ε j
  limit {B ξ₀ m} : IsMarking B ξ₀ m → ∃ a, ∀ ε > 0, ∀ᶠ ξ in atTop, ∀ t, ∫ z in unitBand Z ξ, |‖T.avg m t z‖ ^ 2 - a| ≤ ε
  responses {B ξ₀ m} {y : L.SubspaceFlag} {h : ℝ} : IsMarking B ξ₀ m → (∀ᵐ ζ, ContinuousAt (fun ζ => Sq.mk (m ζ)) ζ) → y.In (Neutral ·) → 0 < h →
    ∃ r : C(Z, ℝ), ∀ C, Tendsto (fun z => ∫ ω in {ω | |log ω.1 - Z.pos z| ≤ C},
      |response ω.2 (D.thick h (Z.pos z - log ω.1) ω) y (T.avg m 0 z) - r (T.θ ω * z⁻¹)| ∂weights D) (comap Z.pos atTop) (𝓝 0)
  crossing : ∀ᶠ j : ℕ in atTop, ∀ H m, T.Fine j H m → ∀ t, ∀ h ∈ Icc (j : ℝ)⁻¹ j, ∀ ε ≥ (j : ℝ)⁻¹, ∀ ξ ≥ log j ^ 2,
    (∀ ξ' ≥ ξ, ∃ᶠ P in atTop, ∫ z in unitBand Z ξ',
      ∫ ω, flagDist ω.2 (D.thick (4 * h) (Z.pos z - t) ω) (T.avg m t z) (T.avg m t (z * T.θ ω)) ∂window D 1 P ≤ ε) →
    ∀ p : Nat.Primes, inertia p ≤ H → ∀ k : ℕ, ∫ z in unitBand Z ξ,
      ∫ v, flagDist v (D.thick h (Z.pos z - t) (p, v)) (T.avg m t z) (T.avg m t (z * T.θ (p, v) ^ k)) ∂placesOver D p ≤ 100 * ε
  thin (A : ℕ) : ∃ C : ℕ, ∀ᶠ j : ℕ in atTop, ∀ H m, T.Fine j H m → ∀ t, ∀ ξ ≥ log j ^ 2, ∀ p : Nat.Primes, inertia p ≤ H → ∀ k : ℕ,
    ∫ z in unitBand Z ξ, ∫ v, rampDist v (D.thick ((j : ℝ) ^ C)⁻¹ (Z.pos z - t) (p, v)) (T.avg m t z) (T.avg m t (z * T.θ (p, v) ^ k)) ∂placesOver D p ≤
      ((j : ℝ) ^ A)⁻¹
  pairing : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ H m, T.Fine j H m → ∀ (t) (y : L.SubspaceFlag), y.In (Neutral ·) → y.mean = 0 → y.MomentLE j →
    ∃ a, ∀ ξ ≥ log j ^ 2, ∫ z in unitBand Z ξ, |pair (T.avg m t z) y - a| ≤ ε j
  midpoint : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ H m, T.Fine j H m → ∀ (t) (y : L.SubspaceFlag), y.In (Neutral ·) → y.mean = 0 → y.MomentLE j →
    ∀ h ∈ Icc (j : ℝ)⁻¹ j, ∃ a, ∀ ξ ≥ log j ^ 2, ∀ P ≥ log j ^ 2, ∫ z in unitBand Z ξ,
      |(∫ ω, midRampPairing ω.2 (D.thick h (Z.pos z - t) ω) (T.avg m t z) (T.avg m t (z * T.θ ω)) y ∂window D 1 P) - a| ≤ ε j

end GaussianFoundations.SlidingFunctions
