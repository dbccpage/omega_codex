import WitnessedDifference.Owe41Counterexample

/-!
# Seventeenth seed: OWE-41 as worded stays refuted

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `paper/seventeenth/paper.md`, `lean4/Seventeenth/Answers.lean`,
`lean4/Seventeenth/Rename.lean` (already carried), and the owed statement OWE-41.
The live refutation is `WitnessedDifference.Owe41Counterexample` (DER-503).
This module names that refutation as the seventeenth seed's missing account.
It does not prove the false attainment statement.

Task: for every loop-free well-formed target `g` with `g.a = 0` and `g.b ∈ {0, 1}`,
reach `g` from `givenA` in `n` changes with `n + 3 = costA g`.
Comparison class: those targets, under `Reach17`.
Cost measure: the number of changes `n`.
The claimed equality fails at `clearedRev`: `costA` is 4, so the only candidate
length is 1, and no such run exists (`owe41_counterexample`).
Layer: structural obstruction.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3SeedSeventeenth

open WitnessedDifference.ObstructionReadings

/-- Layer: structural obstruction. Records DER-503. Does not prove OWE-41. -/
theorem seventeenth_attainment_refuted :
    ¬ ∀ g : St, St.WF g → LoopFree g → g.a = 0 → (g.b = 0 ∨ g.b = 1) →
      ∃ n, Reach17 givenA g n ∧ n + 3 = costA g :=
  WitnessedDifference.Owe41Counterexample.owe41_as_worded_false

end WitnessedDifference.H3SeedSeventeenth
