import WitnessedDifference.CompletionRelativeObstruction

namespace Reasoning.GradeOneCompletion

open WitnessedDifference.CompletionRelativeObstruction

/-- Representatives of compatible residue classes modulo successive powers of two. -/
def Thread (w : Nat → Int) := ∀ n, (2 : Int)^n ∣ w (n+1) - w n

theorem solution_in_limit_only :
    (∃ w : Nat → Int, Thread w ∧ ∀ n, (2 : Int)^n ∣ 3*w n + 1) ∧
    (∀ z : Int, ∃ n : Nat, ¬ (2 : Int)^n ∣ 3*z + 1) :=
  ⟨⟨x, stage_compatible, stage_solvable⟩, no_integral_solution⟩

end Reasoning.GradeOneCompletion
