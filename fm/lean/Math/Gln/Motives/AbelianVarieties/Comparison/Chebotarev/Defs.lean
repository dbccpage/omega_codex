import Gln.GaussianModel.Foundations.Statement.GaloisSystems

namespace AbelianMotives.ModelBaseHypothesis
open GaussianFoundations.Motives Real

def Upper {G : Type} [Group G] [Fintype G] (w : Nat.Primes → G → ℝ) (good : Set Nat.Primes) (L : ℝ) : Prop :=
  ∀ A H : Finset G, (∀ τ ∈ A, ∀ σ ∈ H, τ * σ ∈ A) → ∀ u δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
    1 ≤ (H.card / Fintype.card G) ^ 2 * δ ^ 5 * exp u → ∀ s : Finset Nat.Primes,
      (∀ p ∈ s, p ∈ good ∧ u ≤ log p.val ∧ log p.val ≤ u + 1 / 4) →
      ∑ p ∈ s, log p.val / p.val * ∑ τ ∈ A, w p τ ≤ A.card / Fintype.card G / 4 + 30 * (L * δ)

def WindowBounds : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset ℕ) (N : Subgroup GalQ) [N.Normal], IsOpen (N : Set GalQ) →
    (∀ p ∉ S, p.Prime → ∀ σ, InInertia p σ → σ ∈ N) →
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (r : GalQ →* G) (w : Nat.Primes → G → ℝ),
      Function.Surjective r ∧ r.ker = N ∧ (∀ p, ∑ τ, w p τ = 1) ∧
      (∀ p : Nat.Primes, p.val ∉ S → ∀ σ τ, IsFrobenius p.val σ → w p τ ≠ 0 → IsConj (r σ) τ) ∧
      (∀ p : Nat.Primes, p.val ∉ S → ∀ τ τ', IsConj τ τ' → w p τ = w p τ') ∧
      ∀ L, 1 ≤ L → C * (1 + log N.index + ∑ p ∈ S, log p) ≤ L → Upper w {p | p.val ∉ S} L

end AbelianMotives.ModelBaseHypothesis
