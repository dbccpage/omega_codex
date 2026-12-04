namespace WitnessedDifference.CommonActionBellman

universe u v w x

/-- States index residual families. A read either has its own state as its
only child or has at least two children of lower rank. -/
structure Model (State : Type u) (Read : Type v) (World : Type w) (Action : Type x) where
  worlds : State → List World
  permitted : World → Action → Prop
  children : State → Read → List State
  price : Read → Nat
  rank : State → Nat
  progress : ∀ s r, children s r = [s] ∨
    (2 ≤ (children s r).length ∧ ∀ t ∈ children s r, rank t < rank s)

namespace Model

variable {S : Type u} {R : Type v} {W : Type w} {A : Type x}

def common (m : Model S R W A) (state : S) (action : A) : Prop :=
  ∀ world ∈ m.worlds state, m.permitted world action

def splits (m : Model S R W A) (state : S) (read : R) : Prop :=
  2 ≤ (m.children state read).length

end Model

variable {S : Type u} {R : Type v} {W : Type w} {A : Type x}

/-- A budgeted finite decision tree, allowing reads that leave the family unchanged. -/
inductive SolvesWithin (m : Model S R W A) : S → Nat → Prop where
  | stop {s b a} : m.common s a → SolvesWithin m s b
  | query {s b r} :
      m.price r ≤ b →
      (∀ t ∈ m.children s r, SolvesWithin m t (b - m.price r)) →
      SolvesWithin m s b

def Fits (value : Option Nat) (budget : Nat) : Prop :=
  ∃ n, value = some n ∧ n ≤ budget

private theorem fits_mono {value : Option Nat} {a b : Nat} (h : Fits value a) (le : a ≤ b) :
    Fits value b :=
  let ⟨n, eq, within⟩ := h
  ⟨n, eq, Nat.le_trans within le⟩

inductive Choice (A : Type x) (R : Type v) where
  | stop (action : A)
  | query (read : R)
  | impossible

structure Row (A : Type x) (R : Type v) where
  value : Option Nat
  choice : Choice A R

def ReadFits (m : Model S R W A) (table : S → Row A R) (s : S) (r : R) (n : Nat) : Prop :=
  m.price r ≤ n ∧
  ∀ t ∈ m.children s r, Fits (table t).value (n - m.price r)

def worst : List (Option Nat) → Option Nat
  | [] => some 0
  | none :: _ => none
  | some n :: rest => (worst rest).map (max n)

theorem worst_fits (values : List (Option Nat)) (b : Nat) :
    Fits (worst values) b ↔ ∀ value ∈ values, Fits value b := by
  induction values with
  | nil => simp [worst, Fits]
  | cons v vs ih =>
    rw [List.forall_mem_cons, ← ih]
    cases v with
    | none => simp [worst, Fits]
    | some n =>
      cases tail : worst vs with
      | none => simp [worst, tail, Fits]
      | some k => simp [worst, tail, Fits, Nat.max_le]

def readValue (m : Model S R W A) (table : S → Row A R) (s : S) (r : R) : Option Nat :=
  (worst ((m.children s r).map fun t => (table t).value)).map (m.price r + ·)

theorem read_value_fits (m : Model S R W A) (table : S → Row A R) (s : S) (r : R) (b : Nat) :
    Fits (readValue m table s r) b ↔ ReadFits m table s r b := by
  have right :
      ReadFits m table s r b ↔ m.price r ≤ b ∧
        Fits (worst ((m.children s r).map fun t => (table t).value)) (b - m.price r) := by
    unfold ReadFits
    rw [worst_fits]
    simp only [List.forall_mem_map]
  rw [right]
  unfold readValue
  cases worst ((m.children s r).map fun t => (table t).value) with
  | none => simp [Fits]
  | some k =>
    simp [Fits]
    constructor
    · intro le
      exact ⟨Nat.le_trans (Nat.le_add_right _ _) le,
        Nat.le_sub_of_add_le (Nat.add_comm (m.price r) k ▸ le)⟩
    · rintro ⟨paid, rest⟩
      exact Nat.add_comm k (m.price r) ▸ Nat.add_le_of_le_sub paid rest

def ValidChoice (m : Model S R W A) (table : S → Row A R) (s : S) : Prop :=
  match (table s).choice, (table s).value with
  | .stop a, some v => v = 0 ∧ m.common s a
  | .query r, some v => m.splits s r ∧ readValue m table s r = some v
  | .impossible, none => True
  | _, _ => False

/-- Local row conditions induced by checking all candidate reads and checking the
chosen action or read. Lexicographic tie-breaking is outside this predicate. -/
structure ExactRows (m : Model S R W A) (table : S → Row A R) : Prop where
  choice : ∀ s, ValidChoice m table s
  common_zero : ∀ s a, m.common s a → (table s).value = some 0
  least : ∀ s r v, m.splits s r → readValue m table s r = some v → Fits (table s).value v

/-- The chosen row has a justification. Every affordable alternative supplies
an upper bound on the row, including a cost-zero common action. -/
structure Checked (m : Model S R W A) (table : S → Row A R) : Prop where
  reason : ∀ s, match (table s).choice, (table s).value with
    | .stop a, some n => n = 0 ∧ m.common s a
    | .query r, some n => m.splits s r ∧ ReadFits m table s r n
    | .impossible, none => True
    | _, _ => False
  stops : ∀ s a, m.common s a → (table s).value = some 0
  reads : ∀ s r n, m.splits s r → ReadFits m table s r n → Fits (table s).value n

theorem exact_rows_checked {m : Model S R W A} {table : S → Row A R}
    (exactRows : ExactRows m table) : Checked m table := by
  refine ⟨?_, exactRows.common_zero, ?_⟩
  · intro s
    have choice := exactRows.choice s
    unfold ValidChoice at choice
    cases hc : (table s).choice <;> cases hv : (table s).value <;>
      simp only [hc, hv] at choice ⊢ <;> try exact choice
    exact ⟨choice.1, (read_value_fits m table s _ _).mp ⟨_, choice.2, Nat.le_refl _⟩⟩
  · intro s r n split affordable
    obtain ⟨v, eq, within⟩ := (read_value_fits m table s r n).mpr affordable
    exact fits_mono (exactRows.least s r v split eq) within

theorem any_plan_bounds_row {m : Model S R W A} {table : S → Row A R}
    (checked : Checked m table) {s : S} {b : Nat} (plan : SolvesWithin m s b) :
    Fits (table s).value b := by
  induction plan with
  | @stop s b a allowed => exact ⟨0, checked.stops s a allowed, Nat.zero_le b⟩
  | @query s b r price _ ih =>
    rcases m.progress s r with same | ⟨split, _⟩
    · exact fits_mono (ih s (by simp [same])) (Nat.sub_le _ _)
    · exact checked.reads s r b split ⟨price, ih⟩

theorem checked_row_constructs_plan {m : Model S R W A} {table : S → Row A R}
    (checked : Checked m table) (s : S) (b : Nat) (fits : Fits (table s).value b) :
    SolvesWithin m s b := by
  induction h : m.rank s using Nat.strongRecOn generalizing s b with
  | ind n ih =>
    obtain ⟨v, eq, within⟩ := fits
    have reason := checked.reason s
    cases choice : (table s).choice with
    | impossible => simp [choice, eq] at reason
    | stop a =>
      have hReason : v = 0 ∧ m.common s a := by simpa only [choice, eq] using reason
      exact .stop hReason.2
    | query r =>
      have hReason : m.splits s r ∧ ReadFits m table s r v := by
        simpa only [choice, eq] using reason
      obtain ⟨split, paid, children⟩ := hReason
      have smaller : ∀ t ∈ m.children s r, m.rank t < m.rank s := by
        rcases m.progress s r with same | ⟨_, smaller⟩
        · simp [Model.splits, same] at split
        · exact smaller
      apply SolvesWithin.query (r := r) (Nat.le_trans paid within)
      intro t mem
      exact ih (m.rank t) (h ▸ smaller t mem) t (b - m.price r)
        (fits_mono (children t mem) (Nat.sub_le_sub_right within _)) rfl

theorem checked_row_iff_budget {m : Model S R W A} {table : S → Row A R}
    (checked : Checked m table) (s : S) (b : Nat) :
    Fits (table s).value b ↔ SolvesWithin m s b :=
  ⟨checked_row_constructs_plan checked s b, any_plan_bounds_row checked⟩

theorem checked_row_exact_minimum {m : Model S R W A} {table : S → Row A R}
    (checked : Checked m table) {s : S} {n : Nat} (row : (table s).value = some n) :
    SolvesWithin m s n ∧ ∀ b, SolvesWithin m s b → n ≤ b := by
  refine ⟨checked_row_constructs_plan checked s n ⟨n, row, Nat.le_refl n⟩, ?_⟩
  intro b plan
  obtain ⟨k, eq, lower⟩ := any_plan_bounds_row checked plan
  have same := Option.some.inj (row.symm.trans eq)
  exact same ▸ lower

theorem checked_row_none_iff {m : Model S R W A} {table : S → Row A R}
    (checked : Checked m table) (s : S) :
    (table s).value = none ↔ ¬ ∃ b, SolvesWithin m s b := by
  constructor
  · intro none ⟨_, plan⟩
    obtain ⟨_, eq, _⟩ := any_plan_bounds_row checked plan
    rw [none] at eq
    contradiction
  · intro impossible
    cases eq : (table s).value with
    | none => rfl
    | some n =>
      exact False.elim (impossible ⟨n, (checked_row_exact_minimum checked eq).1⟩)

theorem bellman_certificate {m : Model S R W A} {table : S → Row A R}
    (rows : ExactRows m table) (s : S) (budget : Nat) :
    Fits (table s).value budget ↔ SolvesWithin m s budget :=
  checked_row_iff_budget (exact_rows_checked rows) s budget

namespace ThreeWay

/-- Index zero is mask 1. The zero mask is only a Rust wire sentinel. -/
abbrev Residual := Fin 7

private def worlds (s : Residual) : List (Fin 3) :=
  match s.val with
  | 0 => [0]
  | 1 => [1]
  | 2 => [0, 1]
  | 3 => [2]
  | 4 => [0, 2]
  | 5 => [1, 2]
  | _ => [0, 1, 2]

private def permitted (world action : Fin 3) : Prop :=
  action.val ≠ (world.val + 2) % 3

private instance (world action : Fin 3) : Decidable (permitted world action) :=
  inferInstanceAs (Decidable (_ ≠ _))

/-- Read false is t1. Read true is t2. -/
private def children (s : Residual) (r : Bool) : List Residual :=
  match s.val, r with
  | 2, false => [0, 1]
  | 4, _ => [0, 3]
  | 5, true => [1, 3]
  | 6, false => [0, 5]
  | 6, true => [2, 3]
  | _, _ => [s]

def model : Model Residual Bool (Fin 3) (Fin 3) where
  worlds := worlds
  permitted := permitted
  children := children
  price := fun r => if r then 10 else 1
  rank := Fin.val
  progress := by decide

private instance (s : Residual) (a : Fin 3) : Decidable (model.common s a) :=
  List.decidableBAll (fun w => permitted w a) (worlds s)

private def price (s : Residual) : Nat := if s.val = 6 then 1 else 0

def table (s : Residual) : Row (Fin 3) Bool :=
  ⟨some (price s), match s.val with
    | 1 | 2 => .stop 1
    | 5 => .stop 2
    | 6 => .query false
    | _ => .stop 0⟩

private instance (s : Residual) : Decidable (ValidChoice model table s) := by
  unfold ValidChoice
  split
  all_goals try unfold Model.splits
  all_goals infer_instance

private def affordableReadBound (s : Residual) (r : Bool) : Prop :=
  match readValue model table s r with
  | none => True
  | some cost => price s ≤ cost

private instance (s : Residual) (r : Bool) : Decidable (affordableReadBound s r) := by
  unfold affordableReadBound
  split <;> infer_instance

theorem table_exact : ExactRows model table where
  choice := by decide
  common_zero := by decide
  least := by
    intro s r v split eq
    have bound : ∀ s r, model.splits s r → affordableReadBound s r := by
      unfold Model.splits
      decide
    exact ⟨price s, rfl, by simpa [affordableReadBound, eq] using bound s r split⟩

theorem minimum_one :
    SolvesWithin model (6 : Residual) 1 ∧
      ∀ b, SolvesWithin model (6 : Residual) b → 1 ≤ b :=
  checked_row_exact_minimum (exact_rows_checked table_exact) (s := 6) rfl

def rowSignature : String :=
  String.intercalate ";" ((List.finRange 7).map fun s =>
    let row := table s
    let choice := match row.choice with
      | .stop a => "a" ++ toString a.val
      | .query r => if r then "t2" else "t1"
      | .impossible => "none"
    (row.value.map toString).getD "none" ++ ":" ++ choice)

end ThreeWay

end WitnessedDifference.CommonActionBellman

#print axioms WitnessedDifference.CommonActionBellman.worst_fits
#print axioms WitnessedDifference.CommonActionBellman.read_value_fits
#print axioms WitnessedDifference.CommonActionBellman.exact_rows_checked
#print axioms WitnessedDifference.CommonActionBellman.any_plan_bounds_row
#print axioms WitnessedDifference.CommonActionBellman.checked_row_constructs_plan
#print axioms WitnessedDifference.CommonActionBellman.checked_row_iff_budget
#print axioms WitnessedDifference.CommonActionBellman.checked_row_exact_minimum
#print axioms WitnessedDifference.CommonActionBellman.checked_row_none_iff
#print axioms WitnessedDifference.CommonActionBellman.bellman_certificate
#print axioms WitnessedDifference.CommonActionBellman.ThreeWay.table_exact
#print axioms WitnessedDifference.CommonActionBellman.ThreeWay.minimum_one
#eval IO.println ("DER117_TRIPLE=" ++ WitnessedDifference.CommonActionBellman.ThreeWay.rowSignature)
