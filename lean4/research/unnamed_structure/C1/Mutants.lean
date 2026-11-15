import research.unnamed_structure.C1.Yardstick

/-! False-statement certificates for the fifteen Yardstick theorems.
These theorems are falsity certificates. Their own mutants drop the outer negation, giving the same M01-M15 statements.
Each corresponding file in mutants/ attempts to prove the false statement.
-/
namespace UnnamedStructure.C1.Mutants
open WitnessedDifference.PointedInitiality
open WitnessedDifference.Beginning

def M01 : Prop := ∀ P, localBill P ↔ ¬ Initial P
theorem refutesM01 : ¬ M01 := fun h =>
  (h oneOcc).mp oneOcc_local.1 oneOcc_initial

def M02 : Prop := ∀ B C : Bill Unit, (∃ m, C m) → ArbitraryInterprets B C
theorem refutesM02 : ¬ M02 := by
  intro h
  obtain ⟨f, hf⟩ := h (fun _ => False) (fun _ => True) ⟨(), trivial⟩
  exact hf () trivial

def M03 : Prop := ∀ A B C, A ⪯ B → B ⪯ C → C ⪯ A
theorem refutesM03 : ¬ M03 := fun h =>
  grammar_does_not_collapse.2.2
    (h trivialBill trivialBill localBill (interpretation_preorder.1 _)
      grammar_does_not_collapse.2.1)

def M04 : Prop := ∀ P Q, Build P Q → Q.a = Q.b
theorem refutesM04 : ¬ M04 := fun h => oneOcc_ne (h oneOcc oneOcc (.keep oneOcc))

def M05 : Prop := localBill ⪯ trivialBill
theorem refutesM05 : ¬ M05 := grammar_does_not_collapse.2.2

def M06 : Prop := localBill loop
theorem refutesM06 : ¬ M06 := fun h =>
  initial_a_ne_b ((local_iff_initial loop).mp h) rfl

def M07 : Prop := Atom (fun _ => True) localBill
theorem refutesM07 : ¬ M07 := oneOcc_not_atom.2.2.1

def M08 : Prop := ∀ P Q, spareBill P ↔ spareBill Q
theorem refutesM08 : ¬ M08 := by
  intro h
  have hs : spareBill spare :=
    ⟨rfl, true, fun e => Bool.noConfusion (show true = false from e)⟩
  obtain ⟨_, x, hx⟩ := (h spare loop).mp hs
  exact hx (by cases x; rfl)

def extraQuiver : PointedQuiver :=
  ⟨Unit, Option oneQuiver.V, fun o => some (oneQuiver.s o),
    fun o => some (oneQuiver.t o), ()⟩
def M09 : Prop := NoContainer extraQuiver
theorem refutesM09 : ¬ M09 := fun h => injection_adds_unoccupied.2 h.2.2.1

def M10 : Prop :=
  Supported (fun o => some (oneQuiver.s o)) (fun o => some (oneQuiver.t o))
theorem refutesM10 : ¬ M10 := injection_adds_unoccupied.2

def M11 : Prop := localBill s2
theorem refutesM11 : ¬ M11 := fun h => s2_not_initial.2 ((local_iff_initial s2).mp h)

def M12 : Prop := Local beginningBill
theorem refutesM12 : ¬ M12 := beginningBill_not_local

def M13 : Prop := NoOrder oneOcc
theorem refutesM13 : ¬ M13 := oneOcc_not_noOrder

def M14 : Prop := Reflective localBill loop
theorem refutesM14 : ¬ M14 := refutesM06

def M15 : Prop := ¬ inhabitedU0 boolU0
theorem refutesM15 : ¬ M15 := fun h => h u0_scope.2.1

end UnnamedStructure.C1.Mutants

section AxiomReport
open UnnamedStructure.C1.Mutants
#print axioms refutesM01
#print axioms refutesM02
#print axioms refutesM03
#print axioms refutesM04
#print axioms refutesM05
#print axioms refutesM06
#print axioms refutesM07
#print axioms refutesM08
#print axioms refutesM09
#print axioms refutesM10
#print axioms refutesM11
#print axioms refutesM12
#print axioms refutesM13
#print axioms refutesM14
#print axioms refutesM15
end AxiomReport
