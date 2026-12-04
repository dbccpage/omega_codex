import WitnessedDifference.SequentialRetention

/-! OWE-9010. A later report can hide any chosen pair of states in different
record fibres. A summary must therefore separate any such pair with distinct queries.
The finite count of colours is taken on observed records, including empty support. -/
namespace WitnessedDifference.UniversalRetention
open WitnessedDifference.SequentialRetention

variable {α β δ ζ : Type}

def AllReports (xs : List α) (record : α → β) (q : α → δ) (s : β → ζ) : Prop :=
  ∀ (γ : Type) (later : α → γ), JointlyDetermined xs record later q →
    Adequate xs record later q s

def SeparateFibres (xs : List α) (record : α → β) (q : α → δ) (s : β → ζ) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, record x ≠ record y → s (record x) = s (record y) → q x = q y

def pairReport [DecidableEq α] (x y z : α) : Option α :=
  if z = x ∨ z = y then none else some z

theorem pair_report_admissible [DecidableEq α] (xs : List α) (r : α → β) (q : α → δ)
    {x y : α} (hxy : r x ≠ r y) : JointlyDetermined xs r (pairReport x y) q := by
  intro a _ b _ hr he
  unfold pairReport at he
  split at he <;> rename_i ha <;> split at he <;> rename_i hb
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | rfl | exact False.elim (hxy hr) | exact False.elim (hxy hr.symm)
  · contradiction
  · contradiction
  · exact congrArg q (Option.some.inj he)

theorem all_reports_iff [DecidableEq α] [DecidableEq β]
    (xs : List α) (r : α → β) (q : α → δ) (s : β → ζ) :
    AllReports xs r q s ↔ SeparateFibres xs r q s := by
  constructor
  · intro all x hx y hy hne hs
    exact all _ (pairReport x y) (pair_report_admissible xs r q hne) x hx y hy hs
      (by simp [pairReport])
  · intro sep γ later hj x hx y hy hs he
    rcases Decidable.em (r x = r y) with hr | hr
    · exact hj x hx y hy hr he
    · exact sep x hx y hy hr hs

/-- k colours are available on observed records. Values off the carrier are free. -/
def OnSupport (xs : List α) (r : α → β) (c : β → Nat) (k : Nat) : Prop :=
  ∀ x ∈ xs, c (r x) < k

def Least (feasible : Nat → Prop) (k : Nat) : Prop :=
  feasible k ∧ ∀ j, feasible j → k ≤ j

/-- For one fixed later report the least sufficient alphabet is the chromatic number.
Both predicates use all proper colourings, including ones that leave colours unused. -/
theorem least_adequate_iff_chromatic [DecidableEq δ] {γ : Type}
    (xs : List α) (r : α → β) (later : α → γ) (q : α → δ) (k : Nat) :
    Least (fun j => ∃ c, OnSupport xs r c j ∧ Adequate xs r later q c) k ↔
    Least (fun j => ∃ c, OnSupport xs r c j ∧ Proper xs r later q c) k := by
  simp only [Least, adequate_iff_proper]

end WitnessedDifference.UniversalRetention
