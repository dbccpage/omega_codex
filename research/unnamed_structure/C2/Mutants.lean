import research.unnamed_structure.C2.UnnamedStructure

namespace Unnamed.C2Mutants

local instance : DecidableEq boolModel.H := inferInstanceAs (DecidableEq Bool)

open WitnessedDifference.PointedInitiality (Initial)
open WitnessedDifference.Beginning (oneOcc)
open WitnessedDifference.PointingExtraction (UniqueChoice)

def boolPair : PairLabel Bool :=
  ⟨false, true, by decide, by decide⟩
def emptyRel : Bool → Bool → Prop := fun _ _ => False

-- Each claim is a mutated statement. Its accompanying example refutes it.
def M01 : Prop :=
  (Quot.mk SamePair boolPair : UnorderedOccurrence Bool) ≠ Quot.mk SamePair boolPair.swapped
example (h : M01) : False := h (occurrence_forgets_labels boolPair)

def M02 : Prop := Nonempty (Ends Unit)
example (h : M02) : False := h.elim fun e => e.free () rfl

def M03 : Prop := ∃ e : Ends Bool, ∀ x y, emptyRel x y ↔ y = e.swap x
example (h : M03) : False := by
  obtain ⟨e, graph⟩ := h
  exact (graph false (e.swap false)).mpr rfl

def M04 : Prop := ∃ o q : boolModel.Orbit, o ≠ q
example (h : M04) : False := by
  obtain ⟨o, q, hne⟩ := h
  obtain ⟨u, hu⟩ := unique_occurrence boolModel
  exact hne ((hu o).trans (hu q).symm)

def M05 : Prop := ∃ f : Map boolModel boolModel, ∀ g : Map boolModel boolModel, g = f
example (h : M05) : False := raw_maps_not_unique boolModel boolModel h

def M06 : Prop := ∃ f g : MapClass boolModel boolModel, f ≠ g
example (h : M06) : False := by
  obtain ⟨f, g, hne⟩ := h
  obtain ⟨k, hk⟩ := unique_map_class boolModel boolModel
  exact hne ((hk f).trans (hk g).symm)

def M07 : Prop := InvariantSelection
example (h : M07) : False := no_invariant_selection h

def M08 : Prop := ¬ Initial (orient boolModel false)
example (h : M08) : False := h (orient_initial boolModel false)

open WitnessedDifference.PointedInitiality (Hom comp idH)
def M09 : Prop :=
  ¬ ∃ (f : Hom (orient boolModel true) oneOcc) (g : Hom oneOcc (orient boolModel true)),
    comp g f = idH (orient boolModel true) ∧ comp f g = idH oneOcc
example (h : M09) : False := h (oriented_iso_oneOcc boolModel true)

def M10 : Prop :=
  ∃ pt : PairInput Bool → Bool × Bool,
    ∀ r : PairInput Bool, r.val (pt r).1 (pt r).2 ∧ (pt r).1 = (pt r).2
def boolGraph : Bool → Bool → Prop := fun x y => y = !x
def boolInput : PairInput Bool :=
  ⟨boolGraph, ⟨false, true, by decide, by unfold boolGraph; decide⟩⟩
example (h : M10) : False := by
  obtain ⟨pt, hp⟩ := h
  exact boolModel.ends.free (pt boolInput).1 ((hp boolInput).1.symm.trans (hp boolInput).2.symm)

def M11 : Prop :=
  ∃ f : Unit → Unit, ∀ i, False ∧ f i = ()
example (h : M11) : False := by
  obtain ⟨_, hf⟩ := h
  exact (hf ()).1

def M12 : Prop := FullSupport (fun x y : Bool => x = false ∧ y = true)
example (h : M12) : False := by
  obtain ⟨_, e, _⟩ := h true
  exact Bool.noConfusion e

def M13 : Prop :=
  (∃ z : Bool, (fun _ => ()) z = () ∧ (fun _ => ()) (!z) = ()) ↔ false = !false
example (h : M13) : False := Bool.noConfusion (h.mp ⟨false, rfl, rfl⟩)

def M14 : Prop :=
  ∃ (f : Bool → Unit) (g : Unit → Bool), ∀ x, g (f x) = x
example (h : M14) : False := by
  obtain ⟨f, g, inv⟩ := h
  exact Bool.noConfusion ((inv false).symm.trans (inv true))

def M15 : Prop := ∃ _a : boolModel.H, Nonempty (DecidableEq boolModel.H) ∧
    WitnessedDifference.PointedInitiality.Irrefl (fun _ _ : boolModel.H => True)
example (h : M15) : False := by
  obtain ⟨a, _, ir⟩ := h
  exact ir a trivial

end Unnamed.C2Mutants
