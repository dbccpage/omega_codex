import WitnessedDifference.EditableChordSquare

/-!
# Repair from observations on the binary chord-square

DER-337 supplies the repair semantics and cost. Here the four outer labels and
the permission mask are visible, the chord label is hidden, and the output is
one fixed edit chosen before it is applied. A supplementary report is supplied
as a function of the hidden bit. The cost of acquiring that report is open.
-/

namespace WitnessedDifference.HiddenChordSquare

open EditableChordSquare

structure OuterBits where
  e01 : Bool
  e13 : Bool
  e32 : Bool
  e20 : Bool

def complete (outer : OuterBits) (chord : Bool) : EdgeBits :=
  ⟨outer.e01, outer.e13, outer.e32, outer.e20, chord⟩

def firstSide (outer : OuterBits) : Bool := outer.e01 ^^ outer.e13
def secondSide (outer : OuterBits) : Bool := outer.e32 ^^ outer.e20

theorem completion_defect (outer : OuterBits) (chord : Bool) :
    faceDefect (complete outer chord) = (firstSide outer ^^ chord, secondSide outer ^^ chord) := rfl

theorem outer_parity_same (outer : OuterBits) :
    ((faceDefect (complete outer false)).1 ^^ (faceDefect (complete outer false)).2) =
      ((faceDefect (complete outer true)).1 ^^ (faceDefect (complete outer true)).2) := by
  rw [completion_defect, completion_defect]
  generalize firstSide outer = a
  generalize secondSide outer = b
  cases a <;> cases b <;> decide

private theorem cost_table (a b p q r : Bool) (n : Nat) :
    (classifiedCost (a, b) ⟨p, q, r⟩ = some n ∧
      classifiedCost (!a, !b) ⟨p, q, r⟩ = some n) ↔
    (a ≠ b ∧ p = true ∧ q = true ∧ n = 1) := by
  cases a <;> cases b <;> cases p <;> cases q <;> cases r <;>
    (first
      | change (some 1 = some n ∧ some 1 = some n) ↔ _
        simp [eq_comm]
      | constructor
        · rintro ⟨h₀, h₁⟩
          first
          | contradiction
          | have he := h₀.trans h₁.symm
            contradiction
        · rintro ⟨h₁, h₂, h₃, _⟩
          contradiction)

/-- Equal finite cost occurs precisely for unequal side parities and a permitted
outer edge on each face. The permission on the chord can have either value. -/
theorem equal_finite_cost_iff (mask : EdgeBits) (outer : OuterBits) (n : Nat) :
    (minimumCost mask (complete outer false) = some n ∧
      minimumCost mask (complete outer true) = some n) ↔
    (firstSide outer ≠ secondSide outer ∧
      (available mask).first = true ∧ (available mask).second = true ∧ n = 1) := by
  unfold minimumCost
  rw [completion_defect, completion_defect]
  generalize firstSide outer = a
  generalize secondSide outer = b
  cases a <;> cases b <;>
    exact cost_table _ _ (available mask).first (available mask).second (available mask).chord n

/-- A common edit is impossible even when it may use every permitted edge. -/
theorem no_common_edit (mask : EdgeBits) (outer : OuterBits) :
    ¬ ∃ edit, Repairs mask (complete outer false) edit ∧ Repairs mask (complete outer true) edit := by
  rintro ⟨edit, h₀, h₁⟩
  have he := ((repair_iff _ _ _).mp h₀).2.symm.trans ((repair_iff _ _ _).mp h₁).2
  have h := congrArg Prod.fst he
  rw [completion_defect, completion_defect] at h
  generalize firstSide outer = a at h
  cases a <;> contradiction

def MinimumEdit (mask w edit : EdgeBits) : Prop :=
  Repairs mask w edit ∧ minimumCost mask w = some (editCost edit)

private theorem exists_minimum_edit (mask w : EdgeBits) {n : Nat}
    (h : minimumCost mask w = some n) : ∃ edit, MinimumEdit mask w edit := by
  have hs := minimumCost_spec mask w
  rw [h] at hs
  obtain ⟨edit, hr, hc⟩ := hs.1
  exact ⟨edit, hr, hc ▸ h⟩

/-- For two feasible completions a supplied report allows a minimum-edit policy
exactly when its outputs on the two completions are distinct. -/
theorem observation_resolves_iff {Report : Type u} [DecidableEq Report]
    (mask : EdgeBits) (outer : OuterBits) (report : Bool → Report) {n₀ n₁ : Nat}
    (h₀ : minimumCost mask (complete outer false) = some n₀)
    (h₁ : minimumCost mask (complete outer true) = some n₁) :
    (∃ choose : Report → EdgeBits, ∀ chord,
      MinimumEdit mask (complete outer chord) (choose (report chord))) ↔
    report false ≠ report true := by
  constructor
  · rintro ⟨choose, h⟩ he
    have htrue := (h true).1
    rw [← he] at htrue
    exact no_common_edit mask outer ⟨choose (report false), (h false).1, htrue⟩
  · intro he
    obtain ⟨e₀, he₀⟩ := exists_minimum_edit mask (complete outer false) h₀
    obtain ⟨e₁, he₁⟩ := exists_minimum_edit mask (complete outer true) h₁
    refine ⟨fun observed => if observed = report false then e₀ else e₁, ?_⟩
    intro chord
    cases chord
    · simpa using he₀
    · simpa [Ne.symm he] using he₁

/-- Reading the chord or either full face parity separates the completions. -/
theorem one_bit_observations (outer : OuterBits) :
    ((false : Bool) ≠ true) ∧
      (faceDefect (complete outer false)).1 ≠ (faceDefect (complete outer true)).1 ∧
      (faceDefect (complete outer false)).2 ≠ (faceDefect (complete outer true)).2 := by
  rw [completion_defect, completion_defect]
  generalize firstSide outer = a
  generalize secondSide outer = b
  cases a <;> cases b <;> decide

/-- The checkable predicate uses the cost and repair criteria already proved in DER-337. -/
def isMinimumEdit (mask w edit : EdgeBits) : Bool :=
  permits mask edit && decide (faceDefect edit = faceDefect w) &&
    decide (minimumCost mask w = some (editCost edit))

theorem isMinimumEdit_spec (mask w edit : EdgeBits) :
    isMinimumEdit mask w edit = true ↔ MinimumEdit mask w edit := by
  simp [isMinimumEdit, MinimumEdit, repair_iff, Bool.and_eq_true]

end WitnessedDifference.HiddenChordSquare
