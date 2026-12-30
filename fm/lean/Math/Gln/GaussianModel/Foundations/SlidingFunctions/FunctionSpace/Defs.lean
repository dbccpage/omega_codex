import Gln.GaussianModel.Foundations.SlidingFunctions.Defs

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) (M : Coefs ℓ)

class Space : Prop where
  near (B : ℝ) : ∃ ε, Tiny ε ∧ ∀ᶠ n in atTop, ∀ N > 0, 10 * N ≤ n → ∀ A : Style M Z, A.Fits B n → ∃ a, |a - T.coh c N A| ≤ ε n ∧
    ∀ η > 0, ∀ᶠ ξ in atTop, ∀ t, ∫ z in unitBand Z ξ, |‖T.narrow c N n A t z‖ ^ 2 - a| ≤ η
  push {x} (B : ℝ) : M.IsIntegral x → ∃ ε, Tiny ε ∧ ∀ᶠ n in atTop, ∀ N > 0, 10 * N ≤ n → ∀ᶠ z in comap Z.pos atTop,
    ∀ (A A' : Style M Z) (u : Controls ℓ → ℝ) (t), A.Fits B n → Finitary u → A.Shifted A' (fun i ζ y => u y * M.int x i (T.galois (ζ * z))) →
      |‖T.narrow c N n A' t z‖ ^ 2 - ‖T.narrow c N n A t z‖ ^ 2| ≤ ε n
  zero : T.Slide c M 0
  add {φ ψ} : T.Slide c M φ → T.Slide c M ψ → T.Slide c M (φ + ψ)
  smul (a : ℝ) {φ} : T.Slide c M φ → T.Slide c M (a • φ)
  translate (z : Z) {φ} : T.Slide c M φ → T.Slide c M fun i ζ => φ i (ζ * z)
  congr {φ ψ : M.TypeIndex → Z → ℝ} : T.Slide c M φ → (∀ i, Measurable (ψ i) ∧ IsLocallyBounded (ψ i) ∧ φ i =ᵐ[volume] ψ i) → T.Slide c M ψ
  exists_continuous {φ} : T.Slide c M φ → ∃ ψ : M.TypeIndex → C(Z, ℝ), ∀ i, φ i =ᵐ[volume] ψ i
  finrank_le : ∃ 𝒮 : Submodule ℝ (M.TypeIndex → C(Z, ℝ)), FiniteDimensional ℝ 𝒮 ∧ Module.finrank ℝ 𝒮 ≤ M.s ∧ ∀ ψ, ψ ∈ 𝒮 ↔ T.Slide c M fun i => ψ i

class MeansSlide : Prop where
  out {x} {ξ a : ℕ → ℝ} {φ : M.TypeIndex → Z → ℝ} : M.IsIntegral x → (∀ i, T.HasMean ξ (fun n θ => a n * M.int x i (T.galois θ)) (φ i)) → T.Slide c M φ

end GaussianFoundations.SlidingFunctions
