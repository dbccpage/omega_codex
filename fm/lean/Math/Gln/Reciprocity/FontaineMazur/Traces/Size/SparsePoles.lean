import Gln.Reciprocity.FontaineMazur.Traces.Representation
import Gln.Reciprocity.FontaineMazur.Traces.Torus.DigitSet

noncomputable section

open Finset Real PadicInt
open scoped Pointwise

namespace FontaineMazurTheory.Traces

def NearlyKeeps {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] (μ : ι → ℤ_[ℓ]) (B ε : ℝ)
    (a : ℤ_[ℓ]) : Prop :=
  ∀ ⦃n ξ⦄ ⦃S : Digits ℓ n⦄, S.IsShort ξ μ B → S.carry (toZModPow n a • S.diff) ≤ ε * S.logCardTops

theorem NearlyKeeps.mono {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] {μ : ι → ℤ_[ℓ]} {B ε ε' : ℝ}
    {a : ℤ_[ℓ]} (h : NearlyKeeps μ B ε a) (le : ε ≤ ε') : NearlyKeeps μ B ε' a :=
  fun _ _ S hS => (h hS).trans (mul_le_mul_of_nonneg_right le S.logCardTops_nonneg)

open Classical in
structure Rep.RarePoles (R : Rep) (C : ℕ) (ε X : ℝ) where
  ι : Type
  [fintype : Fintype ι]
  [nonempty : Nonempty ι]
  μ : ι → ℤ_[R.ℓ]
  B : ℝ
  primes : Finset ℕ
  regular : ℕ → AddSubgroup ℤ_[R.ℓ]
  independent : LinearIndependent ℤ μ
  one_le : 1 ≤ B
  mem : ∀ p ∈ primes, R.Good p ∧ X ≤ p ∧ p ≤ 2 * X
  rank_le : Fintype.card ι ≤ log X ^ C
  log_le : log B ≤ log X ^ C
  le_card : log X ≤ #primes
  card_le : #primes * log (log X) ≤ ε * log B
  keeps_one : NearlyKeeps μ B ε 1
  keeps : ∀ q, R.Good q → log q ≤ log X ^ 2 → NearlyKeeps μ B ε (R.trace q 1)
  cancels : ∀ ψ ∈ boundedSpan μ B, ψ ≠ 0 → #{p ∈ primes | R.trace p 1 * ψ ∈ regular p} ≤ ε * #primes
  rare : ∀ p ∈ primes, ∃ s : Finset ℕ, weight s ≤ ε / #primes ∧
    ∀ q, R.Good q → q ≤ X ^ 2 → q ∉ s → ∀ i, R.trace q 1 * μ i ∈ regular p
  small : IsSmall (X ^ C) {a : ℚ_[R.ℓ] | ∃ q i, R.Good q ∧ q ≤ X ^ 2 ∧ a = ↑(R.trace q 1 * μ i)}

attribute [instance] Rep.RarePoles.fintype Rep.RarePoles.nonempty

end FontaineMazurTheory.Traces
