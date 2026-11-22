/-! The seven frozen horizons for OWE-3695 through OWE-3697. Each round adds
one new label. A budget serves pending pairs after that round's arrivals. -/
namespace Reasoning.StandingBudgets

inductive Rule where
  | total | parity | adjacent | empty | bounded

def accepts : Rule → Nat → Nat → Bool
  | .total, j, i => j != i
  | .parity, j, i => j != i && j % 2 == i % 2
  | .adjacent, j, i => j == i + 1
  | .empty, _, _ => false
  | .bounded, j, i => j != i && j < 4 && i < 4

def arrivals (rule : Rule) (rounds : Nat) : List Nat :=
  (List.range rounds).map fun j => (List.range j).countP (accepts rule j)

def backlog (generation : List Nat) (budget : Nat) : Nat :=
  generation.foldl (fun pending added => pending + added - budget) 0

def leastClearing (generation : List Nat) : Option Nat :=
  (List.range (generation.length + 1)).find? (fun b => backlog generation b == 0)

def horizons := [8, 12, 16, 24, 32, 40, 48]

def frozen : List Rule := [.total, .parity, .adjacent, .empty]

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem bounded_cost :
    horizons.all (fun n =>
      let g := arrivals .bounded n
      g.max? == some 3 && leastClearing g == some 1) = true := by decide

theorem frozen_peak_cost :
    horizons.all (fun n => frozen.all (fun r =>
      let g := arrivals r n
      leastClearing g == g.max?)) = true := by decide

theorem frozen_at_24 :
    frozen.map (fun r => leastClearing (arrivals r 24)) =
      [some 23, some 11, some 1, some 0] := by decide

theorem total_backlogs :
    [24, 48].map (fun n => backlog (arrivals .total n) 1) = [253, 1081] := by decide

theorem bounded_backlogs :
    [24, 48, 96].map (fun n => backlog (arrivals .bounded n) 1) = [0, 0, 0] := by decide

end Reasoning.StandingBudgets
