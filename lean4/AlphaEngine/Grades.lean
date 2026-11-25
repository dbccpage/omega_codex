namespace AlphaEngine.Grades

inductive Grade where
  | representation
  | derivation
  | recovery
  | prediction
  deriving DecidableEq, Repr

def Grade.rank : Grade → Nat
  | .representation => 1
  | .derivation => 2
  | .recovery => 3
  | .prediction => 4

def supports (evidence claimed : Grade) : Bool :=
  evidence.rank ≥ claimed.rank

theorem representation_cannot_support_derivation :
    supports .representation .derivation = false := rfl

theorem derivation_supports_representation :
    supports .derivation .representation = true := rfl

theorem equal_grade_supports (g : Grade) : supports g g = true := by
  cases g <;> rfl

theorem supports_iff_rank_le (e c : Grade) :
    supports e c = true ↔ c.rank ≤ e.rank := by
  cases e <;> cases c <;> constructor <;> intro h
  all_goals
    first
    | rfl
    | exact Nat.le_refl _
    | exact Nat.le_add_right _ 1
    | exact Nat.le_add_right _ 2
    | exact Nat.le_add_right _ 3
    | nomatch h

theorem supports_trans (a b c : Grade)
    (hab : supports a b = true) (hbc : supports b c = true) :
    supports a c = true := by
  cases a <;> cases b <;> cases c <;> first | rfl | exact hab | exact hbc | nomatch hab

end AlphaEngine.Grades
