namespace ArchiveOwedCensus

set_option maxRecDepth 8192

def inventoryNames : List String :=
  ["inventory/coverage_ledger.jsonl", "inventory/gaps.json",
   "inventory/summary.json"]

def obligationNames : List String :=
  ["obligations/open_obligations.jsonl", "obligations/summary.json"]

def names : List String := inventoryNames ++ obligationNames

theorem five_file_partition :
    names = ["inventory/coverage_ledger.jsonl", "inventory/gaps.json",
             "inventory/summary.json", "obligations/open_obligations.jsonl",
             "obligations/summary.json"] ∧
    inventoryNames.length = 3 ∧ obligationNames.length = 2 ∧
    names.length = 5 ∧ names.Nodup :=
  ⟨rfl, rfl, rfl, rfl, by decide⟩

structure Census where
  revision : String
  files : Nat
  zipMembers : Nat
  digests : Nat
  gaps : Nat
  matched : Nat
  sourceDagNodes : Nat
  papers009012InDag : Bool

-- Values reported by the other host, not values read from a live DAG.
def recorded : Census where
  revision := "51ef9154c86276f4bd740e93f21fe0a6f672d5bf"
  files := 1175
  zipMembers := 447
  digests := 999
  gaps := 0
  matched := 2463
  sourceDagNodes := 41002
  papers009012InDag := false

def fileBuckets : List (String × Nat) :=
  [("paper_tree", 841), ("bell_research_history", 121),
   ("loose", 5), ("research", 208)]

def paperCounts : List (String × Nat) :=
  [("004", 745), ("006", 247), ("007", 665), ("008", 806)]

def subtotal (rows : List (String × Nat)) : Nat :=
  rows.foldr (fun row n => row.2 + n) 0

theorem file_conservation : subtotal fileBuckets = recorded.files :=
  calc
    subtotal fileBuckets = 841 + 121 + 5 + 208 := rfl
    _ = 1175 := rfl
    _ = recorded.files := rfl

theorem coverage_rows : recorded.files + recorded.zipMembers = 1622 := rfl

-- Count a digest at its last occurrence in the input list.
def distinctCount : List String → Nat
  | [] => 0
  | d :: ds =>
    if d ∈ ds then distinctCount ds else (distinctCount ds).succ

theorem distinct_le_input (ds : List String) : distinctCount ds ≤ ds.length := by
  induction ds with
  | nil => exact Nat.le_refl 0
  | cons d ds ih =>
    change (if d ∈ ds then distinctCount ds else (distinctCount ds).succ)
      ≤ ds.length.succ
    exact
      if h : d ∈ ds then by
        rw [if_pos h]
        exact Nat.le_trans ih (Nat.le_succ _)
      else by
        rw [if_neg h]
        exact Nat.succ_le_succ ih

-- The stronger comparison to files alone is numerical, specific to this run.
theorem digest_bound_at_pin : recorded.digests ≤ recorded.files := by
  change 999 ≤ 1175
  decide

def gapEntries : List String := []

theorem gaps_conservation :
    gapEntries = [] ∧ gapEntries.length = recorded.gaps ∧ recorded.gaps = 0 :=
  ⟨rfl, rfl, rfl⟩

theorem paper_conservation : subtotal paperCounts = recorded.matched :=
  calc
    subtotal paperCounts = 745 + 247 + 665 + 806 := rfl
    _ = 2463 := rfl
    _ = recorded.matched := rfl

theorem historical_dag_fields :
    recorded.sourceDagNodes = 41002 ∧ recorded.papers009012InDag = false ∧
    recorded.matched ≤ recorded.sourceDagNodes := by decide

def copyDir : String :=
  "dag/derivations/cw_migration/source/runs/observer_context_2026-11-15/"

def readPaths : List String := names.map (fun p => copyDir ++ p)

-- A model of recording the test result. The live pair is (node count, paper flag).
structure Registers where
  m35Passed : Bool
  liveDag : Nat × Bool
  der10531Numerals : List Nat

def recordCheck {α : Type} (fetch : String → α) (check : List α → Bool)
    (r : Registers) : Registers :=
  { r with m35Passed := check (readPaths.map fetch) }

theorem snapshot_scope {α : Type} (fetch : String → α) (check : List α → Bool)
    (r : Registers) :
    "dag/derivation_dag.json" ∉ readPaths ∧
    (recordCheck fetch check r).m35Passed = check (readPaths.map fetch) ∧
    (recordCheck fetch check r).liveDag = r.liveDag ∧
    (recordCheck fetch check r).der10531Numerals = r.der10531Numerals :=
  ⟨by decide, rfl, rfl, rfl⟩

#print axioms five_file_partition
#print axioms file_conservation
#print axioms coverage_rows
#print axioms distinct_le_input
#print axioms digest_bound_at_pin
#print axioms gaps_conservation
#print axioms paper_conservation
#print axioms historical_dag_fields
#print axioms snapshot_scope

end ArchiveOwedCensus
