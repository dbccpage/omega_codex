import OmegaCodexEschaton.Observation

/-! Stages, three-gate obstructions and maps between observer quotients. -/
set_option autoImplicit false
namespace OmegaCodexEschaton.StageRefinement
open OmegaCodexEschaton.Observation

universe u v w
variable {X : Type u} {R : Type v} {V : Type w}

structure Stage (X : Type u) (R : Type v) where
  live : X → Prop
  retained : X → X → Prop
  guarded : X → X → Prop
  obs : Observer X R

def ActiveObstruction (S : Stage X R) (x y : X) : Prop :=
  S.retained x y ∧ ZeroRel S.obs x y ∧ S.guarded x y

def Refines (fine : Observer X R) (coarse : Observer X V) : Prop :=
  ∀ x y, ZeroRel fine x y → ZeroRel coarse x y

theorem refinement_preserves_distinction {fine : Observer X R} {coarse : Observer X V}
    (h : Refines fine coarse) {x y : X} (apart : ¬ ZeroRel coarse x y) :
    ¬ ZeroRel fine x y := fun same => apart (h x y same)

theorem obstruction_after_refinement (S : Stage X R) (fine : Observer X R)
    (h : Refines fine S.obs) (x y : X) :
    ActiveObstruction { S with obs := fine } x y →
      ActiveObstruction S x y :=
  fun ⟨retained, same, guarded⟩ => ⟨retained, h x y same, guarded⟩

theorem dormant_diagonal_obstruction :
    ∃ S : Stage Unit (Unit × Unit), ∃ x, ¬ S.live x ∧ ActiveObstruction S x x := by
  let S : Stage Unit (Unit × Unit) :=
    ⟨fun _ => False, fun _ _ => True, fun _ _ => True, kernelObs id⟩
  exact ⟨S, (), id, True.intro, rfl, True.intro⟩

def coarsenMap (fine : Observer X R) (coarse : Observer X V) (h : Refines fine coarse) :
    ObsQuotient fine → ObsQuotient coarse :=
  descend fine (project coarse) (fun x y same => Quotient.sound (h x y same))

theorem coarsen_project (fine : Observer X R) (coarse : Observer X V) (h : Refines fine coarse)
    (x : X) : coarsenMap fine coarse h (project fine x) = project coarse x := rfl

theorem coarsen_onto (fine : Observer X R) (coarse : Observer X V) (h : Refines fine coarse)
    (q : ObsQuotient coarse) : ∃ p, coarsenMap fine coarse h p = q :=
  Quotient.inductionOn q (fun x => ⟨project fine x, rfl⟩)

theorem two_sided_iff_reverse (fine : Observer X R) (coarse : Observer X V)
    (h : Refines fine coarse) :
    (∃ s : ObsQuotient coarse → ObsQuotient fine,
      (∀ q, coarsenMap fine coarse h (s q) = q) ∧
      (∀ p, s (coarsenMap fine coarse h p) = p)) ↔ Refines coarse fine := by
  constructor
  · rintro ⟨s, _, left⟩ x y same
    have eqc : project coarse x = project coarse y := Quotient.sound same
    exact Quotient.exact ((left (project fine x)).symm.trans
      ((congrArg s eqc).trans (left (project fine y))))
  · intro reverse
    exact ⟨coarsenMap coarse fine reverse,
      fun q => Quotient.inductionOn q (fun _ => rfl),
      fun p => Quotient.inductionOn p (fun _ => rfl)⟩

def full := kernelObs (id : Bool → Bool)
def blind := kernelObs (fun _ : Bool => ())
theorem forgets : Refines full blind := fun _ _ _ => rfl

/-- Either card supplies a section of the one-report quotient. -/
theorem chosen_section (b : Bool) (q : ObsQuotient blind) :
    coarsenMap full blind forgets (project full b) = q :=
  Quotient.inductionOn q (fun _ => Quotient.sound (show (() : Unit) = () from rfl))

theorem sections_differ : project full false ≠ project full true :=
  fun h => Bool.noConfusion (show false = true from Quotient.exact h)

theorem cannot_restore :
    ¬ ∃ s : ObsQuotient blind → ObsQuotient full,
      (∀ q, coarsenMap full blind forgets (s q) = q) ∧
      (∀ p, s (coarsenMap full blind forgets p) = p) := by
  intro inv
  have rev := (two_sided_iff_reverse full blind forgets).mp inv
  exact Bool.noConfusion (show false = true from rev false true rfl)

#print axioms Stage
#print axioms ActiveObstruction
#print axioms Refines
#print axioms refinement_preserves_distinction
#print axioms obstruction_after_refinement
#print axioms dormant_diagonal_obstruction
#print axioms coarsenMap
#print axioms coarsen_project
#print axioms coarsen_onto
#print axioms two_sided_iff_reverse
#print axioms full
#print axioms blind
#print axioms forgets
#print axioms chosen_section
#print axioms sections_differ
#print axioms cannot_restore
#print axioms Stage.mk
#print axioms Stage.live
#print axioms Stage.retained
#print axioms Stage.guarded
#print axioms Stage.obs

end OmegaCodexEschaton.StageRefinement
