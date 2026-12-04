/-! Source slices and target mappings are recorded in the companion proof table. -/
namespace Reasoning.TapeAndProbeEvidence

def functional1 (l : List Nat) : Prop :=
  ∀ i j, i + 1 < l.length → j + 1 < l.length →
    l.getD i 0 = l.getD j 0 → l.getD (i + 1) 0 = l.getD (j + 1) 0

def functional2 (l : List Nat) : Prop :=
  ∀ i j, i + 2 < l.length → j + 2 < l.length →
    l.getD i 0 = l.getD j 0 → l.getD (i + 1) 0 = l.getD (j + 1) 0 →
    l.getD (i + 2) 0 = l.getD (j + 2) 0

theorem functional2_of_functional1 {l : List Nat} (h : functional1 l) : functional2 l := by
  intro i j hi hj h0 h1
  have hi1 : i + 1 + 1 < l.length := by omega
  have hj1 : j + 1 + 1 < l.length := by omega
  exact h (i + 1) (j + 1) hi1 hj1 h1

def twistTape : List Nat := [0, 1, 0, 0]

theorem twist_not_functional1 : ¬ functional1 twistTape := by
  intro h
  have h_diff := h 0 2 (by decide) (by decide) (by rfl)
  revert h_diff
  decide

theorem twist_functional2 : functional2 twistTape := by
  intro i j hi hj h0 h1
  change i + 2 < 4 at hi
  change j + 2 < 4 at hj
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero =>
        revert h0; decide
      | succ j => omega
  | succ i =>
    cases i with
    | zero =>
      cases j with
      | zero =>
        revert h0; decide
      | succ j =>
        cases j with
        | zero => rfl
        | succ j => omega
    | succ i => omega

def twist2Tape : List Nat := [0, 1, 2, 0, 1, 0]

theorem twist2_not_functional2 : ¬ functional2 twist2Tape := by
  intro h
  have h_diff := h 0 3 (by decide) (by decide) (by rfl) (by rfl)
  revert h_diff
  decide

theorem common_implies_individual (X T : Type) (D : List X) (Q : List T)
    (works : T → X → Prop)
    (h : ∃ q, q ∈ Q ∧ ∀ x, x ∈ D → works q x) :
    ∀ x, x ∈ D → ∃ q, q ∈ Q ∧ works q x := by
  rcases h with ⟨q, hq, hw⟩
  intro x hx
  exact ⟨q, hq, hw x hx⟩

def blue (x : Nat) : Nat := if x < 2 then 1 else 0

def triangle (x : Nat) : Nat := if x = 0 then 0 else 1

def test (q : Fin 2) : Nat → Nat := if q.val = 0 then blue else triangle

def pairSep (q : Fin 2) (p : Fin 3) : Bool :=
  let pair := if p.val = 0 then (0, 1) else if p.val = 1 then (0, 2) else (1, 2)
  decide (test q pair.1 ≠ test q pair.2)

theorem individual_without_common :
    (∀ p : Fin 3, ∃ q : Fin 2, pairSep q p = true) ∧
    ¬ (∃ q : Fin 2, ∀ p : Fin 3, pairSep q p = true) := by decide

def lamp (remaining : Nat) : Nat := if remaining = 0 then 1 else 0

theorem countdown_horizon_countermodel (horizon : Nat) :
    (∀ k, k < horizon → lamp (horizon-k) = lamp (horizon+1-k)) ∧
      lamp (horizon-horizon) ≠ lamp (horizon+1-horizon) := by
  constructor
  · intro k hk
    have a : horizon-k ≠ 0 := by omega
    have b : horizon+1-k ≠ 0 := by omega
    simp [lamp,a,b]
  · have a : horizon-horizon = 0 := by omega
    have b : horizon+1-horizon = 1 := by omega
    simp [lamp,a,b]


/-- OWE-3736. Retaining the shifted suffix consumes one observed sample. -/
def advance {S : Type} (step : S → S) : Nat → S → S
  | 0 => id
  | k+1 => fun s => advance step k (step s)

theorem bounded_step_shift {S R : Type} (step : S → S) (read : S → R)
    (s t : S) (h : Nat) (same : ∀ k, k < h+1 → read (advance step k s) = read (advance step k t)) :
    ∀ k, k < h → read (advance step k (step s)) = read (advance step k (step t)) :=
  fun k hk => same (k+1) (by omega)

/-- A successful deterministic execution extends its tape by the unique next datum. -/
inductive Run (next : Nat → Option Nat) : List Nat → Prop where
  | empty : Run next []
  | single (x) : Run next [x]
  | step {x y rest} : next x = some y → Run next (y :: rest) → Run next (x :: y :: rest)

def Chain (next : Nat → Option Nat) : List Nat → Prop
  | [] | [_] => True
  | x :: y :: rest => next x = some y ∧ Chain next (y :: rest)

/-- OWE-3702. The same source datum in the twist would need two distinct successors. -/
theorem run_chain (next : Nat → Option Nat) :
    (∀ {t}, Run next t → Chain next t) ∧ ¬ Chain next [0,1,0,2] := by
  constructor
  · intro t h
    induction h with
    | empty | single => trivial
    | step h _ ih => exact ⟨h, ih⟩
  · intro h
    have e : some 1 = (some 2 : Option Nat) := h.1.symm.trans h.2.2.1
    contradiction


end Reasoning.TapeAndProbeEvidence
