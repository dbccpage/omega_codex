import Gln.Motives.Weights.Statement

noncomputable section
namespace Weights.Purity
open Weights.Statement Filter Polynomial

open Classical in
def weightPart {M : Type} [Field M] (Q : M[X]) (r : ℝ) : M[X] :=
  ((UniqueFactorizationMonoid.normalizedFactors Q).filter fun P => ∀ e, ∀ α ∈ rootsIn e P, ‖α‖ = r).prod

def part {K M : Type} [Field K] [NumberField K] [Field M] (Q : Place K → M[X]) (w : ℕ) (v : Place K) : M[X] :=
  weightPart (Q v) ((ResidueFieldSize v : ℝ) ^ (w / 2 : ℝ))

variable (ℓ : ℕ) [Fact ℓ.Prime]

def SystemPurity : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] (d : ℕ) (Q : Place K → M[X])
    (ρ : Reps ℓ K M d), IsSystem Q ρ → ∀ ι, ∀ A B : Subrepresentation (ρ ι), A ⋖ B →
    ∃ w : ℕ, ∀ᶠ v in cofinite, ∀ σ, IsFrobeniusAt v σ → IsPure A B σ ((ResidueFieldSize v : ℝ) ^ (w / 2 : ℝ))

def WeightDecomposition : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] (d : ℕ) (Q : Place K → M[X])
    (ρ : Reps ℓ K M d), IsSystem Q ρ → ∃ (dim : ℕ → ℕ) (τ : ∀ w, Reps ℓ K M (dim w)),
    (∀ w, IsSystem (part Q w) (τ w)) ∧ (∀ w, HasWeight (part Q w) ∅ w) ∧
    ∀ᶠ n in atTop, dim n = 0 ∧ d = ∑ w ∈ Finset.range n, dim w ∧
      (∀ᶠ v in cofinite, Q v = ∏ w ∈ Finset.range n, part Q w v) ∧
      (∀ ι σ, (ρ ι σ).charpoly = ∏ w ∈ Finset.range n, (τ w ι σ).charpoly) ∧
      ∀ ι σ, LinearMap.trace _ _ (ρ ι σ) = ∑ w ∈ Finset.range n, LinearMap.trace _ _ (τ w ι σ)

end Weights.Purity
