import research.unnamed_structure.C3.ApartFirst

namespace Unnamed.ApartFirst

open WitnessedDifference.ApartnessSchemaPrices (Cotrans)

/-- Two sameness classes of two points each. The second coordinate
distinguishes points in the host and is invisible to apartness. -/
def nonTightPair : Pair (Bool × Bool) where
  apart x y := x.1 ≠ y.1
  irrefl _ different := different rfl
  symm _ _ := Ne.symm
  swap x := (!x.1, x.2)
  returnSame := by rintro ⟨a, _⟩ h; cases a <;> exact h rfl
  apartSwap := by rintro ⟨a, _⟩; change a ≠ !a; exact (WitnessedDifference.PointingFloor.not_ne_self a).symm
  oneOrbit := by
    refine ⟨(false, false), ?_⟩
    rintro ⟨a, _⟩
    cases a
    · exact Or.inl (fun h => h rfl)
    · exact Or.inr (fun h => h rfl)

theorem cotransitive_pair_can_fail_tightness :
    Cotrans nonTightPair.apart ∧ ¬ Tight nonTightPair := by
  constructor
  · intro x y h z
    change x.1 ≠ y.1 at h
    change x.1 ≠ z.1 ∨ z.1 ≠ y.1
    if e : x.1 = z.1 then
      exact Or.inr (fun f => h (e.trans f))
    else
      exact Or.inl e
  · intro tight
    have e := tight (false, false) (false, true) (fun h => h rfl)
    exact Bool.noConfusion (congrArg Prod.snd e)

end Unnamed.ApartFirst

#print axioms Unnamed.ApartFirst.cotransitive_pair_can_fail_tightness
