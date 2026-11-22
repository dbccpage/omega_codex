/-! A unit-denominator two-point slice of the two feasible sets in OWE-3663.
Restriction is tested on a labelled overlap. -/
namespace Reasoning.LocalSectionAgreement

abbrev Potential := Bool → Int

def OrientedDifference (p : Potential) : Int := p true - p false

/-- Weights on two global assignments, expressed in units of a common denominator. -/
def ProbabilityWeights (den : Nat) (w : Bool → Int) : Prop :=
  0 < den ∧ 0 ≤ w false ∧ 0 ≤ w true ∧ w false + w true = (den : Int)

def signedPotential (b : Bool) : Int := if b then 2 else -1

theorem signed_normalized_potential :
    OrientedDifference signedPotential = 3 ∧
    signedPotential false + signedPotential true = 1 ∧
    ¬ ProbabilityWeights 1 signedPotential := by
  exact ⟨rfl, rfl, fun h => (by decide : ¬ (0 : Int) ≤ -1) h.2.1⟩

theorem zero_potential_is_unnormalized :
    OrientedDifference (fun _ => 0) = 0 ∧ ¬ ProbabilityWeights 1 (fun _ => 0) := by
  exact ⟨rfl, fun h => (by decide : (0 : Int) + 0 ≠ 1) h.2.2.2⟩

/-- Compare the labels assigned by two local sections to a shared site. -/
def Agree {X Y L : Type} (left : X → L) (right : Y → L) (x : X) (y : Y) : Prop :=
  left x = right y

theorem global_restrictions_agree {X Y Site L : Type} (g : Site → L)
    (i : X → Site) (j : Y → Site) (x : X) (y : Y) (shared : i x = j y) :
    Agree (g ∘ i) (g ∘ j) x y := congrArg g shared

theorem supported_family_can_disagree :
    let left : Unit → Bool := fun _ => false
    let right : Unit → Bool := fun _ => true
    (left () = false ∧ right () = true) ∧ ¬ Agree left right () () := by
  exact ⟨⟨rfl, rfl⟩, Bool.false_ne_true⟩

end Reasoning.LocalSectionAgreement
