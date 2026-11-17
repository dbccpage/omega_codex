/- Review companion, 2026-11-12. These are elementary conditional results,
not a foundation without admissions or a discovery algorithm. InstitutionsCore is the
Paper 002 module (its Image is now a quotient, omega_codex 2026-11-17), compiled by replay_inquiry_boundary. -/
import CognitiveWarfare.Source.InstitutionsCore

set_option autoImplicit false
namespace InquiryBoundary
open InstitutionalReasoning

/-- A supplied Boolean language with no second-coordinate atom. -/
inductive OldQuestion where
  | const : Bool → OldQuestion
  | first : OldQuestion
  | neg : OldQuestion → OldQuestion
  | both : OldQuestion → OldQuestion → OldQuestion

def evaluate : OldQuestion → (Bool × Bool) → Bool
  | .const b, _ => b
  | .first, r => r.1
  | .neg q, r => !(evaluate q r)
  | .both q p, r => evaluate q r && evaluate p r

/-- Arbitrarily large formulas in this grammar still ignore the second bit. -/
theorem old_questions_ignore_second (q : OldQuestion) (a b : Bool × Bool)
    (h : a.1 = b.1) : evaluate q a = evaluate q b := by
  induction q with
  | const c => rfl
  | first => exact h
  | neg q ih => exact congrArg Bool.not ih
  | both q p ihq ihp => simp only [evaluate, ihq, ihp]

/-- Unexpressibility in the supplied grammar, not undecidability in a theory. -/
theorem second_not_old_definable :
    ¬ ∃ q : OldQuestion, ∀ r : Bool × Bool, evaluate q r = r.2 := by
  rintro ⟨q, hq⟩
  have h := old_questions_ignore_second q (false, false) (false, true) rfl
  rw [hq, hq] at h
  exact Bool.noConfusion h

/-- The author supplies a new atom and its interpretation. No acquisition is derived. -/
inductive ExpandedQuestion where
  | old : OldQuestion → ExpandedQuestion
  | second : ExpandedQuestion

def evaluateExpanded : ExpandedQuestion → (Bool × Bool) → Bool
  | .old q, r => evaluate q r
  | .second, r => r.2

theorem expanded_second (r : Bool × Bool) :
    evaluateExpanded .second r = r.2 := rfl

/-- Paper 002's image criterion instantiated at a change of question. -/
theorem current_recoverable_future_not :
    Recoverable (fun r : Bool × Bool => r.1) (fun r => r.1) ∧
    ¬ Recoverable (fun r : Bool × Bool => r.1) (fun r => r.2) := by
  constructor
  · apply (recoverable_iff_fiber_constant _ _).mpr
    intro a b h
    exact h
  · intro h
    have hc := (recoverable_iff_fiber_constant _ _).mp h
    have hf := hc (false, false) (false, true) rfl
    exact Bool.noConfusion hf

/-- Deterministic postprocessing cannot repair a supplied collision. -/
theorem postprocess_cannot_repair_collision
    {X Y Z W : Type} (C : X → Y) (q : X → Z) (f : Y → W)
    (a b : X) (hc : C a = C b) (hq : q a ≠ q b) :
    ¬ Recoverable (fun x => f (C x)) q := by
  intro h
  exact hq ((recoverable_iff_fiber_constant _ _).mp h a b (congrArg f hc))

/-- Context-indexed agreement under an admitted evaluator's relation. -/
def CheckedOn {Ctx R : Type} (domain : Ctx → Prop)
    (left right : Ctx → R) (accept : Ctx → R → R → Prop) : Prop :=
  ∀ c, domain c → accept c (left c) (right c)

/-- No temporal interpretation is assigned to the two context labels. -/
theorem calibration_does_not_force_transfer :
    ∃ f g : Bool → Bool,
      CheckedOn (fun c => c = false) f g (fun _ a b => a = b) ∧
      f true ≠ g true := by
  refine ⟨fun _ => false, id, ?_, by decide⟩
  intro c hc
  subst c
  rfl

/-- Authorization is a supplied protocol conjunction, not an empirical law. -/
def Authorized (evaluationAccepted mandate : Prop) : Prop :=
  evaluationAccepted ∧ mandate

theorem no_mandate_no_authorization (accepted mandate : Prop) (h : ¬ mandate) :
    ¬ Authorized accepted mandate := fun ha => h ha.2

/-- A counterexample to field-presence implying evidence validity. -/
theorem present_can_be_invalid :
    ∃ evidence : Option Bool, evidence.isSome = true ∧ evidence ≠ some true :=
  ⟨some false, rfl, by decide⟩

end InquiryBoundary

#print axioms InquiryBoundary.old_questions_ignore_second
#print axioms InquiryBoundary.second_not_old_definable
#print axioms InquiryBoundary.expanded_second
#print axioms InquiryBoundary.current_recoverable_future_not
#print axioms InquiryBoundary.postprocess_cannot_repair_collision
#print axioms InquiryBoundary.calibration_does_not_force_transfer
#print axioms InquiryBoundary.no_mandate_no_authorization
#print axioms InquiryBoundary.present_can_be_invalid
