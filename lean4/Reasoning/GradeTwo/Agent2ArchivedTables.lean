namespace Reasoning.GradeTwo.Agent2ArchivedTables

def availability : List (Bool × Nat × Nat) := [
  (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1),
  (false, 2, 1), (false, 2, 1), (false, 2, 1), (true, 2, 1), (false, 2, 1), (false, 2, 1), (true, 2, 1), (true, 2, 1),
  (false, 2, 1), (true, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (true, 2, 1), (false, 2, 1),
  (false, 2, 1), (false, 2, 1), (true, 2, 1), (false, 2, 1), (true, 2, 1), (false, 2, 1), (false, 2, 1), (true, 2, 1),
  (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (true, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1),
  (false, 2, 1), (true, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (true, 2, 1), (false, 2, 1),
  (false, 2, 1), (false, 2, 1), (false, 2, 1), (true, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (true, 2, 1),
  (false, 2, 1), (false, 2, 1), (true, 2, 1), (false, 2, 1), (true, 2, 1), (false, 2, 1), (true, 2, 1), (false, 2, 1),
  (false, 2, 1), (false, 2, 1), (true, 2, 1), (false, 2, 1), (true, 2, 1), (false, 2, 1), (true, 2, 1), (false, 2, 1),
  (true, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (true, 2, 1), (false, 2, 1),
  (true, 2, 1), (false, 2, 1), (true, 2, 1), (true, 2, 1), (true, 2, 1), (false, 2, 1), (true, 2, 1), (false, 2, 1),
  (true, 2, 1), (false, 2, 1), (false, 2, 1), (true, 2, 1), (true, 2, 1), (false, 2, 1), (false, 2, 1), (true, 2, 1),
  (false, 2, 1), (true, 2, 1), (false, 2, 1), (true, 2, 1), (false, 2, 1), (false, 2, 1), (true, 2, 1), (false, 2, 1),
  (true, 2, 1), (false, 2, 1), (true, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1),
  (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1),
  (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1),
  (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1),
  (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (true, 2, 1), (false, 2, 1), (false, 2, 1),
  (false, 2, 1), (false, 2, 1), (true, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (true, 2, 1),
  (false, 2, 1), (true, 2, 1), (false, 2, 1), (true, 2, 1), (false, 2, 1), (true, 2, 1), (false, 2, 1), (true, 2, 1),
  (false, 2, 1), (true, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (true, 2, 1),
  (false, 2, 1), (true, 2, 1), (false, 2, 1), (true, 2, 1), (true, 2, 1), (true, 2, 1), (false, 2, 1), (true, 2, 1),
  (false, 2, 1), (true, 2, 1), (false, 2, 1), (true, 2, 1), (false, 2, 1), (true, 2, 1), (false, 2, 1), (true, 2, 1),
  (false, 2, 1), (true, 2, 1), (false, 2, 1), (false, 2, 1), (true, 2, 1), (false, 2, 1), (false, 2, 1), (true, 2, 1),
  (false, 2, 1), (true, 2, 1), (false, 2, 1), (true, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1),
  (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1),
  (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1), (false, 2, 1),
  (false, 2, 1), (false, 2, 1), (false, 2, 1)
]

def growth : List (Nat × Nat × Nat × Nat) := [
  (0, 1, 2, 1), (0, 1, 2, 1), (0, 1, 2, 1), (0, 1, 2, 1), (0, 0, 2, 1), (0, 0, 2, 1), (0, 1, 3, 1), (0, 1, 3, 1),
  (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2),
  (0, 0, 3, 2), (0, 0, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2),
  (0, 1, 3, 2), (0, 1, 3, 2), (0, 0, 3, 2), (0, 0, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2),
  (0, 1, 3, 2), (0, 1, 3, 2), (0, 0, 3, 2), (0, 0, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2),
  (0, 1, 3, 2), (0, 0, 3, 2), (0, 0, 3, 2), (0, 1, 4, 2), (0, 1, 4, 2), (0, 1, 2, 1), (0, 1, 2, 1), (0, 1, 3, 2),
  (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 4, 4), (0, 1, 4, 4), (0, 1, 4, 4), (0, 1, 4, 4), (0, 1, 4, 4),
  (0, 1, 4, 4), (0, 1, 4, 4), (0, 1, 4, 4), (0, 1, 4, 4), (0, 1, 4, 4), (0, 1, 4, 4), (0, 1, 4, 4), (0, 1, 4, 4),
  (0, 1, 4, 4), (0, 1, 4, 4), (0, 1, 4, 4), (0, 1, 4, 4), (0, 1, 4, 4), (0, 1, 3, 1), (0, 1, 3, 1), (0, 1, 3, 1),
  (0, 1, 3, 1), (0, 1, 3, 1), (0, 1, 3, 1), (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2),
  (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 0, 3, 2), (0, 0, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2),
  (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 0, 3, 2), (0, 0, 3, 2), (0, 1, 3, 2),
  (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 0, 3, 2), (0, 0, 3, 2), (0, 1, 3, 2),
  (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 0, 3, 2), (0, 0, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2),
  (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 0, 3, 2), (0, 0, 3, 2),
  (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 0, 3, 2), (0, 0, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2),
  (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 3, 2), (0, 1, 4, 4), (0, 1, 4, 4), (0, 1, 4, 4), (0, 1, 4, 4),
  (0, 1, 4, 4), (0, 1, 4, 4), (0, 1, 4, 4), (0, 1, 4, 4), (0, 1, 4, 4), (0, 1, 4, 4), (0, 1, 4, 4), (0, 1, 4, 4),
  (0, 1, 4, 4), (0, 1, 4, 4), (0, 1, 4, 4), (0, 1, 4, 4), (0, 1, 4, 4), (0, 1, 4, 4), (0, 1, 4, 4), (0, 1, 4, 4),
  (0, 1, 4, 4), (0, 1, 4, 4), (0, 1, 4, 4), (0, 1, 4, 4)
]

theorem priced_out_same_census :
    availability.length = 219 ∧ (availability.filter (·.1)).length = 58 ∧
      availability.all (fun row => row.2.2 < row.2.1) = true ∧
      (true, 2, 1) ∈ availability := by
  decide +kernel

theorem total_apart_growth_census :
    growth.length = 156 ∧
      growth.all (fun row => row.1 == 0 && row.2.1 <= 1) = true ∧
      (growth.filter (fun row => row.2.1 == 0)).length = 22 ∧
      (growth.filter (fun row => row.2.1 == 1)).length = 134 ∧
      (0, 1, 2, 1) ∈ growth := by
  decide +kernel

end Reasoning.GradeTwo.Agent2ArchivedTables
