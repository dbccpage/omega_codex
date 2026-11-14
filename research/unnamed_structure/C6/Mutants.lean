import research.unnamed_structure.C6.Rebuild

namespace Unnamed.Rebuild.C6Mutants

open WitnessedDifference.PointedInitiality (PtdRel Initial Irrefl d2 loop)
open WitnessedDifference.Beginning (Forced beginningBill HasThird)
open UnnamedStructure.C1 (localBill)

def M01 : Prop := orient boolModel true = d2
example (h : M01) : False := by
  have e := congrArg (fun p : PtdRel => (⟨p.X, p.a⟩ : Σ X : Type, X)) h
  exact Bool.noConfusion (eq_of_heq (Sigma.mk.inj e).2 : true = false)

def M02 : Prop := ¬ Initial d2
example (h : M02) : False := h d2_initial_rebuilt

def M03 : Prop := Nonempty (DecidableEq loop.X) → localBill loop
example (h : M03) : False := by
  have hd : DecidableEq loop.X := inferInstanceAs (DecidableEq Unit)
  obtain ⟨f, ha, hb, _, _⟩ := h ⟨hd⟩
  exact Bool.noConfusion (ha.symm.trans hb)

def M04 : Prop := ∃ a : boolModel.H, localBill (orient boolModel a) ∧ a = boolModel.ends.swap a
example (h : M04) : False := by
  obtain ⟨a, _, eq⟩ := h
  exact boolModel.ends.free a eq.symm

def M05 : Prop := ∀ p : PtdRel, p.a ≠ p.b
example (h : M05) : False := h loop rfl

def M06 : Prop := Forced beginningBill (fun p => ¬ HasThird p)
example (h : M06) : False := by
  obtain ⟨p, bill, third⟩ := (bill_leaves_open_from_pair boolModel).2
  exact h p bill third

def M07 : Prop := ∃ e : boolModel.H → Unit, ∀ x y, e x = e y → x = y
example (h : M07) : False := by
  obtain ⟨_, injective⟩ := h
  exact Bool.noConfusion (injective false true rfl)

def M08 : Prop := ∀ X : Type, (∃ e : Unit → X, ∀ x y, e x = e y → x = y) →
    ∃ r : X → X → Prop, Irrefl r ∧ ∃ a b, r a b
example (h : M08) : False := by
  obtain ⟨r, noLoop, a, b, holds⟩ := h Unit ⟨id, fun _ _ eq => eq⟩
  exact noLoop () holds

end Unnamed.Rebuild.C6Mutants
