import Mathlib

open Polynomial Finset

namespace FontaineMazurTheory.DeRham.Algebraic

def polyBox (D β : ℕ) : Set ℤ[X] := {f | f.natDegree < D ∧ ∀ i, |f.coeff i| ≤ 2 ^ β}

structure AreRanks (Big : ℕ → ℕ → ℤ → Prop) (s : Finset ℕ) (F : ℕ → Ideal ℤ[X]) (D β Y : ℕ) (w K : ℝ) :
    Prop where
  chain : ∀ p ∈ s, ∀ (k : ℕ) (I : ℕ → Ideal ℤ[X]), k ≤ D → Antitone I → F p ≤ I k →
    (∀ i < k, ∃ g ∈ I i, g ∈ polyBox D (8 * β) ∧ ∃ l y, l.Prime ∧ l ≤ Y ∧ Big p l y ∧
      ∀ f, g * f ∈ I (i + 1) → (l : ℤ) ^ Nat.log l (2 ^ β) ∣ f.eval y) → k ≤ K
  residues : ∀ l : ℕ, l.Prime → l ≤ Y → ∀ t : Finset (ZMod l),
    (∀ r ∈ t, w ≤ {p | p ∈ s ∧ ∃ y : ℤ, (y : ZMod l) = r ∧ ¬Big p l y}.ncard) → #t < D

end FontaineMazurTheory.DeRham.Algebraic
