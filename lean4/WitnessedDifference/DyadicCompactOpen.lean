import Init.Data.Rat

/-!
# DyadicCompactOpen: Dyadic rational circle points and compact-open neighborhoods
Pure Lean 4 core formalization (0 Mathlib, zero placeholders)
-/

namespace WitnessedDifference.DyadicCompactOpen

/-- A dyadic circle point represented by numerator k and exponent n, representing k / 2^n mod 1. -/
structure DyadicPoint where
  n : Nat
  k : Nat
  hbound : k < 2 ^ n
deriving DecidableEq, Repr

/-- Value as a rational in [0, 1). -/
def toRat (p : DyadicPoint) : Rat :=
  (p.k : Rat) / ((2 ^ p.n : Nat) : Rat)

/-- Predicate for membership in the dyadic circle. -/
def mem_dyadicCircle (q : Rat) : Prop :=
  ∃ n k : Nat, k < 2 ^ n ∧ q = (k : Rat) / ((2 ^ n : Nat) : Rat)

theorem mem_dyadicCircle_iff (q : Rat) :
    mem_dyadicCircle q ↔ ∃ n k : Nat, k < 2 ^ n ∧ q = (k : Rat) / ((2 ^ n : Nat) : Rat) :=
  Iff.rfl

/-- Canonical dyadic points approaching zero: 1 / 2^(n + 1). -/
def dyadicPoint (n : Nat) : DyadicPoint where
  n := n + 1
  k := 1
  hbound := by
    have h1 : 1 < 2 := by decide
    have h2 : 2 ≤ 2 ^ (n + 1) := by
      induction n with
      | zero => decide
      | succ m _ih =>
        rw [Nat.pow_succ]
        omega
    exact Nat.lt_of_lt_of_le h1 h2

theorem dyadic_point_value (n : Nat) :
    toRat (dyadicPoint n) = 1 / ((2 ^ (n + 1) : Nat) : Rat) := by
  dsimp [dyadicPoint, toRat]

/-- Convergence bound for dyadic points under prefix refinement. -/
theorem dyadicPoint_tendsto (N : Nat) (n : Nat) (hn : n ≥ N) :
    2 ^ (N + 1) ≤ 2 ^ (n + 1) := by
  apply Nat.pow_le_pow_right (by decide)
  omega

end WitnessedDifference.DyadicCompactOpen
