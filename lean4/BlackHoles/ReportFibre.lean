/-!
# Finite horizon: a reversible step whose report loses its fibre

Milestone 8, sub-derivations 8.1 and 8.5 of
`dag/derivations/08_spine/milestones/top_ten_milestones.md`. Finite only; no claim about
astrophysical black holes. Lean 4.33 core only, no imports.

Terms. A carrier `α`, a full-state step `U` with an explicitly supplied inverse
(`Reversible`), and a report `r : α → β` (what the outside keeps). A read-back of `r` is a map
`g : β → α` with `g (r x) = x` for every `x`. A *horizon* in this file means only: a report with
no read-back, that is, a report whose fibre over some value holds two different states.

Two questions are kept apart:
* Is the full step reversible? (`Reversible`, checked by its supplied inverse.)
* Can the state be recovered from the report? (`ReadsBack`.)

Theorems.
* `readsBack_injective`, `no_readBack_of_merge`: a read-back forces an injective report, so two
  states with one report rule it out.
* `reversible_injective`: a reversible step is injective.
* `readBack_after_step_iff`: for a reversible step, the report taken after the step has a
  read-back exactly when the report taken before it does. A reversible step neither creates nor
  removes report loss; reversibility of the full state says nothing about report recovery.
* `mass_keeping_not_injective`: keeping total mass does not give injectivity. The population
  map of the matrix `[[1,1],[0,0]]` keeps the total of every count vector and merges both basis
  states.
* `hadamard_twice`, `hadamard_injective`, `hadamard_no_integer_inverse`: the integer map
  `(a, b) ↦ (a + b, a - b)` applied twice is doubling and is injective, yet no integer linear
  map undoes it. `K K = 2 I` over the integers gives an inverse only after the coefficients are
  extended by `1/2`; that extension is a term, not supplied here.
* Fixture on `Bool × Bool` (inside bit, outside bit): the step `(i, o) ↦ (i, xor o i)` is its own
  inverse, the outside report after it has no read-back, each outside value has a fibre of two
  states, and adding the inside bit to the report restores a read-back.
-/

namespace BlackHoles.ReportFibre

universe u v

/-- A full-state step together with an explicitly supplied two-sided inverse. -/
structure Reversible (α : Type u) where
  step : α → α
  back : α → α
  back_step : ∀ x, back (step x) = x
  step_back : ∀ y, step (back y) = y

/-- `g` recovers every state from its report `r`. -/
def ReadsBack {α : Type u} {β : Type v} (r : α → β) (g : β → α) : Prop :=
  ∀ x, g (r x) = x

/-- Two states with one report are one state. -/
def Injective {α : Type u} {β : Type v} (r : α → β) : Prop :=
  ∀ x y, r x = r y → x = y

theorem readsBack_injective {α : Type u} {β : Type v} {r : α → β} {g : β → α}
    (h : ReadsBack r g) : Injective r := by
  intro x y hxy
  have hx := h x
  have hy := h y
  rw [hxy] at hx
  exact hx.symm.trans hy

theorem no_readBack_of_merge {α : Type u} {β : Type v} {r : α → β} {x y : α}
    (hr : r x = r y) (hne : x ≠ y) : ¬ ∃ g, ReadsBack r g := by
  intro ⟨g, hg⟩
  exact hne (readsBack_injective hg x y hr)

theorem reversible_injective {α : Type u} (U : Reversible α) : Injective U.step := by
  intro x y hxy
  have hx := U.back_step x
  have hy := U.back_step y
  rw [hxy] at hx
  exact hx.symm.trans hy

/-- A reversible step moves report loss along unchanged. -/
theorem readBack_after_step_iff {α : Type u} {β : Type v} (U : Reversible α) (r : α → β) :
    (∃ g, ReadsBack (fun x => r (U.step x)) g) ↔ (∃ g, ReadsBack r g) := by
  constructor
  · intro ⟨h, hh⟩
    refine ⟨fun b => U.step (h b), ?_⟩
    intro y
    have e := hh (U.back y)
    simp only [U.step_back] at e
    show U.step (h (r y)) = y
    rw [e, U.step_back]
  · intro ⟨g, hg⟩
    refine ⟨fun b => U.back (g b), ?_⟩
    intro x
    show U.back (g (r (U.step x))) = x
    rw [hg, U.back_step]

/-! ## Mass keeping does not give injectivity -/

/-- Total population of a two-place count vector. -/
def mass (v : Nat × Nat) : Nat := v.1 + v.2

/-- Population map of the matrix `[[1,1],[0,0]]`. -/
def merge (v : Nat × Nat) : Nat × Nat := (v.1 + v.2, 0)

theorem merge_keeps_mass (v : Nat × Nat) : mass (merge v) = mass v := by
  simp [mass, merge]

theorem merge_merges : merge (1, 0) = merge (0, 1) := rfl

theorem merge_not_injective : ¬ Injective merge := by
  intro h
  have := h (1, 0) (0, 1) rfl
  cases this

theorem mass_keeping_not_injective :
    ¬ ∀ f : Nat × Nat → Nat × Nat, (∀ v, mass (f v) = mass v) → Injective f := by
  intro h
  exact merge_not_injective (h merge merge_keeps_mass)

/-! ## A scaled inverse is not an inverse -/

/-- The integer map of `[[1,1],[1,-1]]`. -/
def hadamard (v : Int × Int) : Int × Int := (v.1 + v.2, v.1 - v.2)

theorem hadamard_twice (v : Int × Int) : hadamard (hadamard v) = (2 * v.1, 2 * v.2) := by
  obtain ⟨a, b⟩ := v
  simp only [hadamard, Prod.mk.injEq]
  constructor <;> omega

theorem hadamard_injective : Injective hadamard := by
  intro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [hadamard, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e1 : a = c := by omega
  have e2 : b = d := by omega
  rw [e1, e2]

/-- An integer linear map on two coordinates, by its four entries. -/
def lin (w00 w01 w10 w11 : Int) (v : Int × Int) : Int × Int :=
  (w00 * v.1 + w01 * v.2, w10 * v.1 + w11 * v.2)

theorem hadamard_no_integer_inverse :
    ¬ ∃ w00 w01 w10 w11 : Int, ∀ v, lin w00 w01 w10 w11 (hadamard v) = v := by
  intro ⟨w00, w01, w10, w11, h⟩
  have h1 := h (1, 0)
  have h2 := h (0, 1)
  simp only [lin, hadamard, Prod.mk.injEq] at h1 h2
  omega

/-! ## Fixture: inside bit, outside bit -/

/-- `(inside, outside)`; the step writes the inside bit into the outside bit by `xor`. -/
def tangle (s : Bool × Bool) : Bool × Bool := (s.1, xor s.2 s.1)

theorem tangle_tangle (s : Bool × Bool) : tangle (tangle s) = s := by
  obtain ⟨i, o⟩ := s
  cases i <;> cases o <;> rfl

def tangleRev : Reversible (Bool × Bool) where
  step := tangle
  back := tangle
  back_step := tangle_tangle
  step_back := tangle_tangle

/-- The outside keeps only the outside bit. -/
def outside (s : Bool × Bool) : Bool := s.2

theorem outside_after_tangle_merges :
    outside (tangle (false, false)) = outside (tangle (true, true)) := rfl

theorem outside_after_tangle_no_readBack :
    ¬ ∃ g, ReadsBack (fun s => outside (tangleRev.step s)) g :=
  no_readBack_of_merge outside_after_tangle_merges (by decide)

theorem outside_no_readBack : ¬ ∃ g, ReadsBack outside g :=
  fun h => outside_after_tangle_no_readBack ((readBack_after_step_iff tangleRev outside).mpr h)

def allStates : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

theorem allStates_complete (s : Bool × Bool) : s ∈ allStates := by
  obtain ⟨i, o⟩ := s
  cases i <;> cases o <;> decide

/-- Number of states the outside report sends to `b`. -/
def fibreCount (r : Bool × Bool → Bool) (b : Bool) : Nat :=
  (allStates.filter (fun s => r s == b)).length

theorem fibres_after_tangle :
    fibreCount (fun s => outside (tangle s)) false = 2 ∧
    fibreCount (fun s => outside (tangle s)) true = 2 := by decide

/-- With the inside bit added to the report, the state is read back. -/
theorem full_report_readBack :
    ReadsBack (fun s => ((tangle s).1, outside (tangle s))) (fun p => tangle p) := by
  intro ⟨i, o⟩
  cases i <;> cases o <;> rfl

end BlackHoles.ReportFibre

