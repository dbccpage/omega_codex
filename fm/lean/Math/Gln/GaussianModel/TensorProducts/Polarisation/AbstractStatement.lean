import Gln.GaussianModel.TensorProducts.Polarisation.QuadraticErrorBoundsCost.Defs
import Gln.GaussianModel.TensorProducts.LocalCalculus.Global

noncomputable section
namespace GaussianTensorProducts.Theory.Seed
open Grand.Limit Filter Real Polar

variable {I P ι J : Type} {n : I → ℕ} [Fintype I] [Setting I n P] [Fintype J] {R : ι → ℝ} {𝒯 : Theory R P} (s : 𝒯.Seed J)

structure Polarises (𝒮 : Theory R P) (t : Bool → ι → ℝ) (Ω Y Y' : ι → P → ℝ) : Prop where
  base : IsBase R Y
  base' : IsBase R Y'
  fibres : ∃ Q : ι → ℝ, Bounded R Q ∧ ∀ i, Dominates (fun p => Q i * Y' i p) z ∧ Dominates (fun p => Q i * Y' i p) z'
  linear (σ j) : ∀ Z ∈ [Y, Y'], ∃ L, IsLinear R L ∧ NegligibleSize R fun i p => min (max (s.B j i (GaussianTensorProducts.flow (t σ i) p) - Ω i p) 0) |Z i p - L i p|
  own (σ j) : ∃ (g : ι → P → ℝ) (Q : ι → ℝ), Bounded R Q ∧ BoundedSize R g ∧ Over R 𝒮.good g ∧ (∀ i, Dominates (fun p => Q i * Y i p) (g i)) ∧
    NegligibleOn R (fun i => 𝒮.good i ∩ GaussianTensorProducts.flow (t σ i) ⁻¹' s.tube j i) fun i p => g i p - min (s.ϑ j i (GaussianTensorProducts.flow (t σ i) p)) (Ω i p)

def HasSign (Q : ι → ℝ) (𝒮 : Theory R P) (t : Bool → ι → ℝ) (Ω : ι → P → ℝ) (d : J → ι → Cls P) : Prop :=
  ∀ ⦃a : Bool → J → ι → ℂ⦄ ⦃ρ ξ : ι → Cls P⦄ ⦃Y Y' : ι → P → ℝ⦄, (∀ σ j i, ‖a σ j i‖ ^ 2 ≤ exp (half n * t σ i)) →
    (∀ i, ξ i = ∑ σ, ∑ j, a σ j i • (isMap_flow P (t σ i)).pull (d j i) + ρ i) → s.Polarises 𝒮 t Ω Y Y' → (∀ i, ρ i ∈ grade P (half n)) → Bdd R ρ →
    Acts 𝒮 Y ρ → IsNegligibleClass R (fun i => cl (Y' i) * ξ i) →
    (∃ L : Bool → J → ι → P → ℝ, (∀ σ j, IsLinear R (L σ j)) ∧
      IsNegligibleClass R fun i => cl (Y i) * ξ i - ∑ σ, ∑ j, a σ j i • (cl (L σ j i) * (isMap_flow P (t σ i)).pull (d j i))) →
    ∀ᶠ i in Polar.large R, -Q i ≤ (-1) ^ half n * (deg (ξ i * star (ξ i))).re

def Claim : Prop := ∃ (y : J → ι → Cls P) (Q : ι → ℝ), Bounded R Q ∧ (∀ j, Evals R 𝒯.good (s.B j) (s.X j) (s.ϑ j) (y j) ∧ ∀ i, y j i ∈ grade P (half n)) ∧
  ∀ ⦃𝒮 t Ω⦄, s.Apart 𝒮 t Ω → (∀ i, IsConvex (Ω i)) → ∃ d : J → ι → Cls P, s.HasSign Q 𝒮 t Ω d ∧ ∀ j, (∀ i, d j i ∈ grade P (half n)) ∧
    Evals R 𝒯.good (fun i p => max (s.B j i p - Ω i p) 0) (s.X j) (fun i p => max (s.ϑ j i p - Ω i p) 0) (d j) ∧
    Evals R 𝒯.good Ω (s.X j) (fun i p => min (s.ϑ j i p) (Ω i p)) fun i => y j i - d j i

end GaussianTensorProducts.Theory.Seed
