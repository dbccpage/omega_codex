/-! Source slices and target mappings are recorded in the companion proof table. -/
namespace Reasoning.SideFreeExamples

structure Regime where
  marks : List String
  deriving DecidableEq, Repr

def retained : Regime := ⟨["a", "a"]⟩

def reorder (pi : List Nat) (xs : List α) : List α :=
  match pi with
  | [] => []
  | i :: rest =>
    match xs[i]? with
    | none => reorder rest xs
    | some x => x :: reorder rest xs

def freeRename (pi : List Nat) (r : Regime) : Regime := ⟨reorder pi r.marks⟩

def blank (xs : List α) : List String := xs.map (fun _ => "")

def freeKey (keepLabels : Bool) (r : Regime) : List String :=
  if keepLabels then r.marks else blank r.marks

def moves (pi : List Nat) (i j : Nat) : Bool := (pi[i]?.getD i) == j

def exchange : List Nat := [1, 0]

def identity2 : List Nat := [0, 1]

def retainedPlus : Regime := ⟨["a", "a", "a"]⟩

def exchange3 : List Nat := [1, 0, 2]

theorem base_exchange_is_an_automorphism :
    freeKey false (freeRename exchange retained) = freeKey false retained := rfl

theorem exchange_moves_zero_to_one : moves exchange 0 1 = true := rfl

theorem keep_labels_exchange_is_an_automorphism :
    freeKey true (freeRename exchange retained) = freeKey true retained := rfl

theorem extra_mark_exchange_is_an_automorphism :
    freeKey false (freeRename exchange3 retainedPlus) = freeKey false retainedPlus := rfl

theorem withdrawal_moves_no_index :
    moves identity2 0 0 = true ∧ moves identity2 1 1 = true := ⟨rfl, rfl⟩

theorem exchange_is_not_the_identity : exchange ≠ identity2 := by decide

end Reasoning.SideFreeExamples
