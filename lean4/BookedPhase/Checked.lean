import BookedPhase.Unitarity

/-!
# Checked equivalence procedures with a typed invalid-input result

The equivalence procedures `projEquivU`, `projEquivCCZU` and `equivOne` are correct only for
well-formed circuits (every gate in range, CX and CCZ on distinct wires). Run on a malformed
circuit such as `.CCZ 0 0 0` they still return a Boolean. The wrappers here check both circuits
first and return `invalid` instead of a verdict, so a caller cannot read a certified answer off a
malformed input.

Added for the registration of the booked-phase modules, after the external review of PR #257
(finding 2). Core Lean only; axioms within `propext` and `Quot.sound`.
-/

namespace BookedPhase.Checked
open BookedPhase.Kernel BookedPhase.AQEval BookedPhase.ProjEquiv BookedPhase.Choi
open BookedPhase.ChoiCCZ BookedPhase.Unitarity

/-- Result of a checked equivalence test. -/
inductive Verdict where
  | invalid
  | equivalent
  | inequivalent
  deriving DecidableEq, Repr

/-- `invalid` unless `ok`; otherwise the Boolean verdict `r`. -/
def guard (ok r : Bool) : Verdict :=
  if ok then (if r then .equivalent else .inequivalent) else .invalid

theorem guard_invalid (ok r : Bool) : guard ok r = .invalid ↔ ok = false := by
  cases ok <;> cases r <;> simp [guard]

theorem guard_equivalent (ok r : Bool) (P : Prop) (h : ok = true → (r = true ↔ P)) :
    guard ok r = .equivalent ↔ ok = true ∧ P := by
  cases ok with
  | false => simp [guard]
  | true =>
    have hr := h rfl
    cases r with
    | false =>
      constructor
      · intro e; exact absurd e (by decide)
      · intro ⟨_, p⟩; exact absurd (hr.mpr p) (by decide)
    | true =>
      constructor
      · intro _; exact ⟨rfl, hr.mp rfl⟩
      · intro _; rfl

theorem guard_inequivalent (ok r : Bool) (P : Prop) (h : ok = true → (r = true ↔ P)) :
    guard ok r = .inequivalent ↔ ok = true ∧ ¬ P := by
  cases ok with
  | false => simp [guard]
  | true =>
    have hr := h rfl
    cases r with
    | false =>
      constructor
      · intro _; exact ⟨rfl, fun p => absurd (hr.mpr p) (by decide)⟩
      · intro _; rfl
    | true =>
      constructor
      · intro e; exact absurd e (by decide)
      · intro ⟨_, np⟩; exact absurd (hr.mp rfl) np

/-- Both circuits are well formed on `q` wires (Clifford gates). -/
def okC (q : Nat) (C1 C2 : List Clifford.Gate) : Bool :=
  C1.all (Clifford.gateOK q) && C2.all (Clifford.gateOK q)

/-- Both circuits are well formed on `q` wires (Clifford+CCZ gates). -/
def okCCZ (q : Nat) (C1 C2 : List CCZCompiler.Gate) : Bool :=
  C1.all (CCZCompiler.gateOK q) && C2.all (CCZCompiler.gateOK q)

theorem okC_split {q : Nat} {C1 C2 : List Clifford.Gate} (h : okC q C1 C2 = true) :
    C1.all (Clifford.gateOK q) = true ∧ C2.all (Clifford.gateOK q) = true := by
  simp only [okC, Bool.and_eq_true] at h; exact h

theorem okCCZ_split {q : Nat} {C1 C2 : List CCZCompiler.Gate} (h : okCCZ q C1 C2 = true) :
    C1.all (CCZCompiler.gateOK q) = true ∧ C2.all (CCZCompiler.gateOK q) = true := by
  simp only [okCCZ, Bool.and_eq_true] at h; exact h

/-- Normalised Clifford map equivalence, as in `projEquivU_correct`. -/
def SpecU (q : Nat) (C1 C2 : List Clifford.Gate) : Prop :=
  (∃ x y, x ∈ allVecs q ∧ y ∈ allVecs q ∧ Clifford.run C1 (basisState x) y ≠ gzero) ∧
    ∃ a b : GI, a ≠ gzero ∧ b ≠ gzero ∧
      (∀ x y, x ∈ allVecs q → y ∈ allVecs q →
        gmul a (Clifford.run C1 (basisState x) y) = gmul b (Clifford.run C2 (basisState x) y)) ∧
      gn a * 2 ^ hCount C1 = gn b * 2 ^ hCount C2

/-- Normalised Clifford+CCZ map equivalence, as in `projEquivCCZU_correct`. -/
def SpecCCZU (q : Nat) (C1 C2 : List CCZCompiler.Gate) : Prop :=
  (∃ x y, x ∈ allVecs q ∧ y ∈ allVecs q ∧ CCZCompiler.run C1 (basisState x) y ≠ gzero) ∧
    ∃ a b : GI, a ≠ gzero ∧ b ≠ gzero ∧
      (∀ x y, x ∈ allVecs q → y ∈ allVecs q →
        gmul a (CCZCompiler.run C1 (basisState x) y) = gmul b (CCZCompiler.run C2 (basisState x) y)) ∧
      gn a * 2 ^ hCount2 C1 = gn b * 2 ^ hCount2 C2

/-- Equivalence up to a scalar pair with matching norms, as in `equivOne_correct`. -/
def SpecOne (q : Nat) (C1 C2 : List CCZCompiler.Gate) : Prop :=
  ∃ a b : GI, a ≠ gzero ∧ b ≠ gzero ∧
    (∀ x y, x ∈ allVecs q → y ∈ allVecs q →
      gmul a (CCZCompiler.run C1 (basisState x) y) = gmul b (CCZCompiler.run C2 (basisState x) y)) ∧
    gn a * 2 ^ hCount2 C1 = gn b * 2 ^ hCount2 C2

def checkedProjEquivU (q : Nat) (C1 C2 : List Clifford.Gate) : Verdict :=
  guard (okC q C1 C2) (Normalised.projEquivU q C1 C2)

def checkedProjEquivCCZU (q : Nat) (C1 C2 : List CCZCompiler.Gate) : Verdict :=
  guard (okCCZ q C1 C2) (projEquivCCZU q C1 C2)

def checkedEquivOne (q : Nat) (C1 C2 : List CCZCompiler.Gate) : Verdict :=
  guard (okCCZ q C1 C2) (equivOne q C1 C2)

theorem checkedProjEquivU_invalid (q : Nat) (C1 C2 : List Clifford.Gate) :
    checkedProjEquivU q C1 C2 = .invalid ↔ okC q C1 C2 = false :=
  guard_invalid _ _

theorem checkedProjEquivU_equivalent (q : Nat) (C1 C2 : List Clifford.Gate) :
    checkedProjEquivU q C1 C2 = .equivalent ↔ okC q C1 C2 = true ∧ SpecU q C1 C2 :=
  guard_equivalent _ _ _ fun h =>
    Normalised.projEquivU_correct q C1 C2 (okC_split h).1 (okC_split h).2

theorem checkedProjEquivU_inequivalent (q : Nat) (C1 C2 : List Clifford.Gate) :
    checkedProjEquivU q C1 C2 = .inequivalent ↔ okC q C1 C2 = true ∧ ¬ SpecU q C1 C2 :=
  guard_inequivalent _ _ _ fun h =>
    Normalised.projEquivU_correct q C1 C2 (okC_split h).1 (okC_split h).2

theorem checkedProjEquivCCZU_invalid (q : Nat) (C1 C2 : List CCZCompiler.Gate) :
    checkedProjEquivCCZU q C1 C2 = .invalid ↔ okCCZ q C1 C2 = false :=
  guard_invalid _ _

theorem checkedProjEquivCCZU_equivalent (q : Nat) (C1 C2 : List CCZCompiler.Gate) :
    checkedProjEquivCCZU q C1 C2 = .equivalent ↔ okCCZ q C1 C2 = true ∧ SpecCCZU q C1 C2 :=
  guard_equivalent _ _ _ fun h =>
    projEquivCCZU_correct q C1 C2 (okCCZ_split h).1 (okCCZ_split h).2

theorem checkedProjEquivCCZU_inequivalent (q : Nat) (C1 C2 : List CCZCompiler.Gate) :
    checkedProjEquivCCZU q C1 C2 = .inequivalent ↔ okCCZ q C1 C2 = true ∧ ¬ SpecCCZU q C1 C2 :=
  guard_inequivalent _ _ _ fun h =>
    projEquivCCZU_correct q C1 C2 (okCCZ_split h).1 (okCCZ_split h).2

theorem checkedEquivOne_invalid (q : Nat) (C1 C2 : List CCZCompiler.Gate) :
    checkedEquivOne q C1 C2 = .invalid ↔ okCCZ q C1 C2 = false :=
  guard_invalid _ _

theorem checkedEquivOne_equivalent (q : Nat) (C1 C2 : List CCZCompiler.Gate) :
    checkedEquivOne q C1 C2 = .equivalent ↔ okCCZ q C1 C2 = true ∧ SpecOne q C1 C2 :=
  guard_equivalent _ _ _ fun h =>
    equivOne_correct q C1 C2 (okCCZ_split h).1 (okCCZ_split h).2

theorem checkedEquivOne_inequivalent (q : Nat) (C1 C2 : List CCZCompiler.Gate) :
    checkedEquivOne q C1 C2 = .inequivalent ↔ okCCZ q C1 C2 = true ∧ ¬ SpecOne q C1 C2 :=
  guard_inequivalent _ _ _ fun h =>
    equivOne_correct q C1 C2 (okCCZ_split h).1 (okCCZ_split h).2

/-! ## Fixtures -/

/-- The malformed gate of the review: CCZ on one repeated wire is refused. -/
theorem malformed_ccz_invalid : checkedEquivOne 1 [.CCZ 0 0 0] [] = .invalid := by decide
theorem out_of_range_invalid : checkedProjEquivU 1 [.H 1] [] = .invalid := by decide
theorem checked_hh : checkedProjEquivU 1 [.H 0, .H 0] [] = .equivalent := by decide
theorem checked_s_not_id : checkedProjEquivU 1 [.S 0] [] = .inequivalent := by decide
theorem checked_ccz_sq : checkedEquivOne 3 [.CCZ 0 1 2, .CCZ 0 1 2] [] = .equivalent := by decide
theorem checked_ccz_not_id : checkedEquivOne 3 [.CCZ 0 1 2] [] = .inequivalent := by decide

end BookedPhase.Checked
