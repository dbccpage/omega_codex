import research.unnamed_structure.C6.Rebuild
import research.unnamed_structure.C2.Presentations
import research.unnamed_structure.C5.ReflectionBridges

namespace Unnamed.Rebuild

open UnnamedStructure.C1 (localBill)
open Unnamed.Presentations (labelAt)
open Unnamed.Reflective (propModel prop_iso_iff_readout prop_readout_iff_unique_choice)
open WitnessedDifference.LocatedCellPrices (UniqueChoiceBool)

/-- The existence of a pointed-initial orientation for each given
object has a smaller scope than uniform selection of output data. -/
theorem per_object_orientation_iff_unique_choice_bool :
    (∀ p : U0, ∃ a : p.H, localBill (orient p a)) ↔ UniqueChoiceBool := by
  constructor
  · intro orientAll
    obtain ⟨a, localModel⟩ := orientAll propModel
    obtain ⟨dec⟩ := (oriented_local_iff_decidable_eq propModel a).mp localModel
    have iso := @iso_bool propModel dec
    exact prop_readout_iff_unique_choice.mp (prop_iso_iff_readout.mp iso)
  · intro choose p
    obtain ⟨a, _⟩ := p.ends.oneOrbit
    let label (x : p.H) (b : Bool) := x = if b then p.ends.swap a else a
    have total (x : p.H) : ∃ b, label x b :=
      ((labelAt p.ends a).covers x).elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
    have unique (x : p.H) (b c : Bool) (hb : label x b) (hc : label x c) : b = c := by
      cases b <;> cases c
      · rfl
      · exact False.elim (p.ends.free a (hc.symm.trans hb))
      · exact False.elim (p.ends.free a (hb.symm.trans hc))
      · rfl
    obtain ⟨f, hf⟩ := choose p.H label total unique
    refine ⟨a, ⟨f, unique a (f a) false (hf a) rfl,
      unique (p.ends.swap a) (f _) true (hf _) rfl, ?_, fun _ _ => Iff.rfl⟩⟩
    intro x
    have h := hf x
    change x = (if f x then p.ends.swap a else a) at h
    cases whereRead : f x <;> rw [whereRead] at h <;> exact h.symm

end Unnamed.Rebuild

#print axioms Unnamed.Rebuild.per_object_orientation_iff_unique_choice_bool
