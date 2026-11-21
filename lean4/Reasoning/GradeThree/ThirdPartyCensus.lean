import Reasoning.GradeThree.Identification

namespace Reasoning.GradeThree.ThirdPartyCensus

open Identification

def changed : List Nat := [6, 6, 6, 6, 15, 15, 13, 13, 13, 13, 5, 5, 5, 5, 5, 5, 5, 5, 2, 2, 2, 2, 3, 3, 3, 3, 7, 7, 7, 7, 7, 7, 0, 0, 0, 0, 0, 0]

theorem third_party_census :
    changed.length = 38 ∧ runs.length = changed.length ∧
    ((changed.zip (runs.map (fun r => r.minima.accepted))).all (fun p => decide (p.1 ≤ p.2))) = true ∧
    (runs.map (fun r => r.minima.accepted)).sum = 288 ∧ changed.sum = 208 := by
  decide +kernel

end Reasoning.GradeThree.ThirdPartyCensus
