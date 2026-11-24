import ClassicalSets

namespace Owe200.CoreModel.InternalSelectors

open ConLeche ConLeche.SetTheory ConLeche.SetModel
universe u
variable {D : Type u}

def Total (M : Operations D) (I Y : D) (R : D → D → Prop) : Prop :=
  ∀ i, M.mem i I → ∃ y, M.mem y Y ∧ R i y

def Selects (M : Operations D) (I Y : D) (R : D → D → Prop) (f : D) : Prop :=
  M.mem f (M.pi I (fun _ => Y)) ∧ ∀ i, M.mem i I → R i (M.app f i)

private noncomputable def pick {M : Operations D} {I Y R} (total : Total M I Y R) (i : D) : D :=
  open Classical in if hi : M.mem i I then choose (total i hi) else M.sort 0

private theorem pick_spec {M : Operations D} {I Y R} (total : Total M I Y R) {i} (hi : M.mem i I) :
    M.mem (pick total i) Y ∧ R i (pick total i) := by
  rw [pick,dif_pos hi]
  exact Classical.choose_spec (total i hi)

/-- For the core lambda rule, presentation of a selecting body is sufficient.
    The rule quantifies over the finite expressions in the semantic operations. -/
theorem section_of_presented {M : Operations D} (laws : Laws M) {I Y R} {j : Nat}
    (small : M.mem Y (M.sort j)) {F : D → D} (presented : Presented M F)
    (sectionAt : ∀ i, M.mem i I → M.mem (F i) Y ∧ R i (F i)) : ∃ f, Selects M I Y R f := by
  have constant : Presented M (fun _ => Y) := ⟨.param Y,trivial,fun _ => rfl⟩
  refine ⟨M.lam I F,laws.intro presented constant (fun i hi => (sectionAt i hi).1) (fun _ _ => small),?_⟩
  intro i hi
  rw [laws.beta presented hi]
  exact (sectionAt i hi).2

/-- A total relation with no internal selector has an ambient witness family,
    but every ambient selector is outside the presented lambda bodies. -/
theorem selector_boundary {M : Operations D} (laws : Laws M) {I Y R} {j : Nat}
    (small : M.mem Y (M.sort j)) (total : Total M I Y R) (absent : ¬ ∃ f, Selects M I Y R f) :
    (∃ F : D → D, ∀ i, M.mem i I → M.mem (F i) Y ∧ R i (F i)) ∧
    ∀ F : D → D, (∀ i, M.mem i I → M.mem (F i) Y ∧ R i (F i)) → ¬ Presented M F :=
  ⟨⟨pick total,fun _ h => pick_spec total h⟩,
    fun _ h presented => absent (section_of_presented laws small presented h)⟩

variable {V : Type u} [SetTheory V]

/-- Lean-level replacement includes the actual graph of a selected relation.
    Binary fibres are a special case of the displayed existence hypothesis. -/
theorem conleche_graph {I Y : V} {R : V → V → Prop} (total : Total ClassicalSets.operations I Y R) :
    ∃ g, g ∈ˢ piSet I (fun _ => Y) ∧ ∀ i, i ∈ˢ I → R i (app g i) := by
  refine ⟨graph (pick total) I, graph_mem_piSet (fun _ h => (pick_spec total h).1),?_⟩
  intro i hi
  rw [app_graph hi]
  exact (pick_spec total hi).2

/-- The same section inhabits the model's point-or-graph function type. -/
theorem conleche_function {I Y : V} {R : V → V → Prop} {j : Nat} (small : Y ∈ˢ univ j)
    (total : Total ClassicalSets.operations I Y R) : ∃ f, Selects ClassicalSets.operations I Y R f := by
  refine ⟨lamV I (pick total),lamV_mem (fun _ h => (pick_spec total h).1) (fun _ _ => IsTy_of_mem_univ small),?_⟩
  intro i hi
  change R i (app (lamV I (pick total)) i)
  rw [app_lamV hi]
  exact (pick_spec total hi).2

#print axioms section_of_presented
#print axioms selector_boundary
#print axioms conleche_graph
#print axioms conleche_function

end Owe200.CoreModel.InternalSelectors
