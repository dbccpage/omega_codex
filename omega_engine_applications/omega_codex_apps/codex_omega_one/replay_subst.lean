import WitnessedDifference.OmegaOneSubstitution

/-! Independent finite differential replay for OmegaOne substitution along a
witnessed renaming. Prints one token per case encoding `<verdict>:<failure>`
so Python and Lean must agree on both the outcome and the exact first failed
judgment. -/
namespace OmegaOneSubstReplay

open WitnessedDifference.OmegaOneHandoff (Sheet)
open WitnessedDifference.OmegaOneSubstitution (SubstFailure diagnoseSubst)

def failureCode : SubstFailure → String
  | .none => "ok"
  | .sourceEdge => "source_edge"
  | .missingRenamingEntry => "missing_renaming_entry"
  | .renamingSheetMismatch => "renaming_sheet_mismatch"
  | .endpointDistinctness => "endpoint_distinctness"
  | .readingOmitted => "reading_omitted"
  | .leftPathSteps => "left_path_steps"
  | .rightPathSteps => "right_path_steps"
  | .pathNotParallel => "path_not_parallel"

def mkSheet (scope : Nat) (edge : Option (Nat × Nat)) : Sheet :=
  ⟨scope, [60, 62], edge, none⟩

def sheetPanels : List (Sheet × Sheet) :=
  let a := mkSheet 7 (some (3, 8))
  let b := mkSheet 7 (some (8, 3))
  [(a, b), (b, a), (a, mkSheet 7 (some (3, 13))), (a, mkSheet 8 (some (8, 3))), (a, mkSheet 7 none)]

def renamingPanels : List (List (Nat × Nat) × List (Nat × Nat)) :=
  [ ([(3, 3), (8, 8)], [(3, 3), (8, 8)]),
    ([(3, 8), (8, 3)], [(3, 8), (8, 3)]),
    ([(3, 10), (8, 20)], [(3, 10), (8, 20)]),
    ([(3, 10), (8, 10)], [(3, 10), (8, 10)]),
    ([(3, 10)], [(3, 10)]),
    ([(3, 10), (8, 20)], [(3, 20), (8, 10)]) ]

def readingPanels : List (Option Bool) :=
  [some false, some true, none]

def pathPanels : List (List Nat) :=
  [ [], [3], [8], [13], [3, 8], [8, 3], [3, 3], [3, 8, 3], [8, 3, 8],
    [3, 13, 3], [3, 8, 3, 8, 3] ]

def render : IO Unit := do
  for (l, r) in sheetPanels do
    for (tL, tR) in renamingPanels do
      let mut tokens : Array String := #[]
      for rd in readingPanels do
        for xs in pathPanels do
          for ys in pathPanels do
            let (v, f) := diagnoseSubst l r tL tR rd xs ys
            tokens := tokens.push s!"{v}:{failureCode f}"
      IO.println (String.intercalate "," tokens.toList)

end OmegaOneSubstReplay

def main : IO Unit := OmegaOneSubstReplay.render
