/-
  CompositionalAssurance.Basic
  Formalization of evaluator gluing defect trichotomy and finite sample identities.

  AuthorityEffect: None.
-/

namespace CompositionalAssurance

/-- The evaluator gluing defect: Delta_E = E_g - E_1 E_2 in Int. -/
def gluingDefect (e1 e2 eg : Bool) : Int :=
  (if eg then 1 else 0) - (if e1 && e2 then 1 else 0)

/-- Theorem: Gluing defect values lie strictly in {-1, 0, 1}. -/
theorem gluingDefect_values (e1 e2 eg : Bool) :
    gluingDefect e1 e2 eg = -1 ∨ gluingDefect e1 e2 eg = 0 ∨ gluingDefect e1 e2 eg = 1 := by
  cases e1 <;> cases e2 <;> cases eg <;> decide

/-- Negative Gluing Defect (NGD): Local Green, Global Red. -/
theorem ngd_iff_localGreen_globalRed (e1 e2 eg : Bool) :
    gluingDefect e1 e2 eg = -1 ↔ (e1 = true ∧ e2 = true ∧ eg = false) := by
  cases e1 <;> cases e2 <;> cases eg <;> decide

/-- Zero Defect Residual (ZDR): Evaluator agreement with composite product. -/
theorem zdr_iff_agreement (e1 e2 eg : Bool) :
    gluingDefect e1 e2 eg = 0 ↔ (eg = (e1 && e2)) := by
  cases e1 <;> cases e2 <;> cases eg <;> decide

/-- Positive Gluing Defect (PGD): Local Red, Global Green. -/
theorem pgd_iff_localRed_globalGreen (e1 e2 eg : Bool) :
    gluingDefect e1 e2 eg = 1 ↔ ((e1 && e2) = false ∧ eg = true) := by
  cases e1 <;> cases e2 <;> cases eg <;> decide

/-- Sample identity on lists: sum of global verdicts - sum of local product verdicts = sum of defects. -/
def sumGlobal (xs : List (Bool × Bool × Bool)) : Int :=
  xs.foldr (fun (_, _, eg) acc => (if eg then 1 else 0) + acc) 0

def sumLocal (xs : List (Bool × Bool × Bool)) : Int :=
  xs.foldr (fun (e1, e2, _) acc => (if e1 && e2 then 1 else 0) + acc) 0

def sumDefects (xs : List (Bool × Bool × Bool)) : Int :=
  xs.foldr (fun (e1, e2, eg) acc => gluingDefect e1 e2 eg + acc) 0

theorem sample_identity_step (e1 e2 eg : Bool) (accG accL accD : Int)
    (h : accG - accL = accD) :
    ((if eg then 1 else 0) + accG) - ((if e1 && e2 then 1 else 0) + accL) =
      (gluingDefect e1 e2 eg + accD) := by
  dsimp [gluingDefect]
  omega

theorem sample_identity (xs : List (Bool × Bool × Bool)) :
    sumGlobal xs - sumLocal xs = sumDefects xs := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨e1, e2, eg⟩
    dsimp [sumGlobal, sumLocal, sumDefects]
    exact sample_identity_step e1 e2 eg (sumGlobal tail) (sumLocal tail) (sumDefects tail) ih

/-- Witness of Defect Cancellation: Net defect sum is zero despite active defects. -/
def cancellationWitness : List (Bool × Bool × Bool) :=
  [(true, true, false), (false, true, true)]

theorem cancellation_witness_net_zero :
    sumDefects cancellationWitness = 0 := by
  decide

theorem cancellation_witness_has_ngd :
    gluingDefect true true false = -1 := by
  decide

theorem cancellation_witness_has_pgd :
    gluingDefect false true true = 1 := by
  decide

end CompositionalAssurance
