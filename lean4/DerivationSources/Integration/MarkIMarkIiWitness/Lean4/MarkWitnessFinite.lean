/-!
Finite reading of the Mark note's exhibit and of the later relation remarks.

Every carrier, map, and relation below is supplied. None of these theorems
articulates witness before a type of occupants is given. They do not discharge
a DAG node. Where the statement matches an existing theorem, the evidence note
names that node.
-/

def Irrefl {α : Type} (r : α → α → Prop) : Prop :=
  ∀ x, ¬ r x x

theorem fin2ZeroNeOne : (0 : Fin 2) ≠ 1 := by
  intro h
  exact Nat.zero_ne_one (congrArg Fin.val h)

/-- The oriented instance named in the note: one ordered pair on two data. -/
def Pair (x y : Fin 2) : Prop :=
  x = 0 ∧ y = 1

theorem orientedPairIrrefl : Irrefl Pair := by
  intro x hx
  exact fin2ZeroNeOne (hx.1.symm.trans hx.2)

theorem orientedPairOnlyInstance (x y : Fin 2) : Pair x y ↔ x = 0 ∧ y = 1 :=
  Iff.rfl

/-- Image of a relation along a supplied map. -/
def Push {α β : Type} (r : α → α → Prop) (c : α → β) (x y : β) : Prop :=
  ∃ a b, r a b ∧ c a = x ∧ c b = y

def collapse (_ : Fin 2) : Unit :=
  ()

/-- Identifying the two endpoints of `Pair` produces a loop. -/
theorem identifyingEndpointsMakesALoop : ¬ Irrefl (Push Pair collapse) := by
  intro h
  exact h () ⟨0, 1, ⟨rfl, rfl⟩, rfl, rfl⟩

/-- Both directions, the note's "forget the order". -/
def Sym (x y : Fin 2) : Prop :=
  Pair x y ∨ Pair y x

theorem symmetricClosureStaysIrrefl : Irrefl Sym := by
  intro x hx
  cases hx with
  | inl h => exact orientedPairIrrefl x h
  | inr h => exact orientedPairIrrefl x h

theorem symmetricClosureBothWays : Sym 0 1 ∧ Sym 1 0 :=
  ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- The symmetric closure is not one occupant. This is the counterexample
to the note's sentence that forgetting order returns to one blob. -/
theorem forgettingOrderIsNotOneBlob :
    Irrefl Sym ∧ Sym 0 1 ∧ Sym 1 0 ∧ (0 : Fin 2) ≠ 1 :=
  ⟨symmetricClosureStaysIrrefl, symmetricClosureBothWays.1, symmetricClosureBothWays.2,
    fin2ZeroNeOne⟩

/-- A symmetric relation with a loop. Reciprocity here is the implication
from `SelfLoop x y` to `SelfLoop y x`. -/
def SelfLoop (x y : Fin 2) : Prop :=
  x = 0 ∧ y = 0

theorem reciprocityPermitsALoop :
    (∀ x y, SelfLoop x y → SelfLoop y x) ∧ SelfLoop 0 0 ∧ ¬ Irrefl SelfLoop := by
  refine ⟨?_, ⟨rfl, rfl⟩, ?_⟩
  · intro x y h
    exact ⟨h.2, h.1⟩
  · intro h
    exact h 0 ⟨rfl, rfl⟩

/-- On a supplied type, an irreflexive related pair is unequal.
The type `α` is an input. The theorem does not construct occupants. -/
theorem irreflRelatedMeansUnequal {α : Type} {r : α → α → Prop}
    (hirr : Irrefl r) {a b : α} (h : r a b) : a ≠ b :=
  fun heq => hirr b (heq ▸ h)

/-- `LoopOnly` excludes `(0, 1)` and still relates `(0, 0)`. -/
def LoopOnly (x y : Fin 2) : Prop :=
  x = 0 ∧ y = 0

theorem exclusionDoesNotYieldIrrefl :
    (∃ x y, ¬ LoopOnly x y) ∧ ¬ Irrefl LoopOnly :=
  ⟨⟨0, 1, fun h => fin2ZeroNeOne h.2.symm⟩, fun h => h 0 ⟨rfl, rfl⟩⟩

inductive Role where
  | payer
  | payee

/-- Two role names and one occupant value. Role difference is not
anti-co-occupancy. -/
theorem twoRolesOneOccupant :
    Role.payer ≠ Role.payee ∧
      ((fun _ : Role => ()) Role.payer = (fun _ : Role => ()) Role.payee) :=
  And.intro (fun h => nomatch h) rfl

/-- A pole is an incidence index together with a side index. Both are supplied. -/
structure Pole where
  incidence : Fin 2
  side : Fin 2

/-- In this model the filler of a pole is the pole itself, so sameness is
equality of poles and is not extended by any further equation. -/
def filler (p : Pole) : Pole :=
  p

theorem neOfIncidence {a b : Pole} (h : a.incidence ≠ b.incidence) : filler a ≠ filler b :=
  fun eq => h (congrArg Pole.incidence eq)

theorem neOfSide {a b : Pole} (h : a.side ≠ b.side) : filler a ≠ filler b :=
  fun eq => h (congrArg Pole.side eq)

theorem localSidesDiffer (i : Fin 2) : filler ⟨i, 0⟩ ≠ filler ⟨i, 1⟩ :=
  neOfSide fin2ZeroNeOne

theorem distinctIncidencesDiffer (a b : Pole) (h : a.incidence ≠ b.incidence) :
    filler a ≠ filler b :=
  neOfIncidence h

/-- Four poles, four fillers, local inequality at each incidence.
This is a model in which local nonidentity does not force a global count of two.
It does not show that every account must restrict sameness this way. -/
theorem fourPolesStayDistinct :
    let a : Pole := ⟨0, 0⟩
    let b : Pole := ⟨0, 1⟩
    let c : Pole := ⟨1, 0⟩
    let d : Pole := ⟨1, 1⟩
    filler a ≠ filler b ∧ filler a ≠ filler c ∧ filler a ≠ filler d ∧
      filler b ≠ filler c ∧ filler b ≠ filler d ∧ filler c ≠ filler d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact neOfSide fin2ZeroNeOne
  · exact neOfIncidence fin2ZeroNeOne
  · exact neOfIncidence fin2ZeroNeOne
  · exact neOfIncidence fin2ZeroNeOne
  · exact neOfIncidence fin2ZeroNeOne
  · exact neOfSide fin2ZeroNeOne
