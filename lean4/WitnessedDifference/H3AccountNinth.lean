/-!
# Ninth seed: two-term counts past the shipped total bound

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `paper/ninth/paper.md`, `lean4/Ninth/Compare.lean`, `lean4/Ninth/Rename.lean`.
The shipped Rust bound in `code/rust/checks/checks_g06/src/two_relation_counts.rs` stops
orbit counts at total `6`.

Task: evaluate the two-term closed form at totals `7` and `8`, past that bound.
Comparison class: two-term orbits of total `t`, with the swap-fixed term present.
Cost measure: `(C(t + 7, 7) + (C(t / 2 + 3, 3) when t is even, else 0)) / 2`.
At total `8` the fixed term changes the count: `3217` without it, `3235` with it.
Core Lean only. Mathlib stays out. Each proof is closed.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3AccountNinth

def comb (n k : Nat) : Nat :=
  match k with
  | 0 => 1
  | k + 1 =>
    match n with
    | 0 => 0
    | n + 1 => comb n k + comb n (k + 1)

def twoTermCount (t : Nat) : Nat :=
  let fixed := if t % 2 = 0 then comb (t / 2 + 3) 3 else 0
  (comb (t + 7) 7 + fixed) / 2

theorem past_total_bound :
    twoTermCount 7 = 1716 ∧ twoTermCount 8 = 3235 ∧ comb 15 7 / 2 = 3217 ∧
      comb 15 7 / 2 ≠ twoTermCount 8 := by
  decide

theorem fixed_term_at_eight : twoTermCount 8 = (comb 15 7 + comb 7 3) / 2 := by
  decide

end WitnessedDifference.H3AccountNinth
