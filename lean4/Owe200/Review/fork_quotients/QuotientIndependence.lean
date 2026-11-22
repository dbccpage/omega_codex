import ForkQuotientEquations

namespace Owe200.ForkSets.Quotients

open Lean Lean4Lean ConLeche ConLeche.SetTheory ConLeche.SetModel Owe200.CoreModel Owe200.DeclarationBridge
open Owe200.ForkSets.Logic (name equation instanceBody)
universe u
set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

/-- Both source formula names are defined transparently after the complete quotient basis. -/
def logical := (build computationEnv Logic.definitions).getD .empty

theorem built : build computationEnv Logic.definitions = some logical := rfl
theorem logical_ordered : logical.Ordered := (certified_stream built).ordered computation_ordered

theorem permitted_headers :
    logical.HasType 0 [] (.const ``propext []) Primitives.extH.type ∧
    logical.HasType 1 [] (.const ``Quot.sound [.param 0]) soundH.type ∧
    logical.HasType 2 [] (.const ``Quot.lift [.param 0,.param 1]) liftH.type ∧
    logical.constants ``Classical.choice = none :=
  ⟨inferred_hasType rfl, inferred_hasType rfl, inferred_hasType rfl, rfl⟩

private theorem not_def : logical.defeqs (equation ``Not vexpr(fun p : Prop => p → False) vexpr(Prop → Prop)) :=
  Or.inr (Or.inr (Or.inl rfl))
private theorem formula_def (w : Bool) :
    logical.defeqs (equation (name w) (.forallE (.sort .zero) (instanceBody w)) (.sort .zero)) := by
  cases w
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl

/-- A second ordinary-extension stream preserves both the primitive interpretations
    and the definitions introduced by the first (published-formula) stream. -/
theorem extended (V : Type u) [SetTheory V] {F ds} (s : Stream logical ds F) :
    ∃ C : Symbols (Value V), Satisfies operations C F ∧ Agrees computationEnv (withLift V) C := by
  have ds₀ := certified_stream built
  obtain ⟨base,ok,same⟩ := ForkSets.stream_meaning computation_ordered (computation_model V) ds₀
  obtain ⟨C,equal,after⟩ := ForkSets.stream_meaning logical_ordered ok s
  refine ⟨C,equal,?_⟩
  intro n ⟨ci,listed⟩ vs
  exact (after n ⟨ci,ds₀.extends.constants listed⟩ vs).trans (same n ⟨ci,listed⟩ vs)

/-- Reading the two defining equations suffices for both sides of independence
    in any reference environment with these two logical interpretations. -/
theorem independence_of_equations {V : Type u} [SetTheory V] {F C} (ord : VEnv.Ordered F)
    (model : Satisfies operations (C : Symbols (Value V)) F) (empty : C ``False [] = bottom)
    (disj : C ``Or [] = disjunction) (w : Bool) (U : Nat)
    (nEq : F.defeqs (equation ``Not vexpr(fun p : Prop => p → False) vexpr(Prop → Prop)))
    (fEq : F.defeqs (equation (name w) (.forallE (.sort .zero) (instanceBody w)) (.sort .zero))) :
    (¬ ∃ t, F.HasType U [] t (.const (name w) [])) ∧
    (¬ ∃ t, F.HasType U [] t (.app (.const ``Not []) (.const (name w) []))) := by
  refine ⟨Logic.no_proof_of_equations ord model empty disj w U nEq fEq, ?_⟩
  let ρ : Values (Value V) := fun _ => sort 0
  have formed : Member (C (name w) []) (sort 0) :=
    ForkSets.typing_sound (Γ := []) ord model trivial (ord.defEqWF fEq).1 [] (ρ := ρ) trivial
  have notDef : C ``Not [] = operations.lam (sort 0) (fun p => arrow p (C ``False [])) := model.equation nEq [] rfl
  have negated : applyFn (C ``Not []) (C (name w) []) = neg (C (name w) []) := by
    rw [notDef, empty]; exact beta (capture neg) formed
  rintro ⟨t, deriv⟩
  have typed := ForkSets.typing_sound (Γ := []) ord model trivial deriv [] (ρ := ρ) trivial
  change Member _ (applyFn (C ``Not []) (C (name w) [])) at typed
  rw [negated] at typed
  have leaf := Logic.terminal_truth model empty disj w false nEq fEq
  exact of_mem_truthVal (app_mem_piV (B := fun _ => (bottom (V := V)).left) typed.left leaf)

theorem independence (V : Type u) [SetTheory V] {F ds} (s : Stream logical ds F) (w : Bool) (U : Nat) :
    (¬ ∃ t, F.HasType U [] t (.const (name w) [])) ∧
    (¬ ∃ t, F.HasType U [] t (.app (.const ``Not []) (.const (name w) []))) := by
  obtain ⟨C, model, same⟩ := extended V s
  exact independence_of_equations (s.ordered logical_ordered) model
    (same ``False ⟨_,rfl⟩ []) (same ``Or ⟨_,rfl⟩ []) w U (s.extends.defeqs not_def) (s.extends.defeqs (formula_def w))

/-- An independently permitted native inductive extends the displayed basis
    with a new recursor. Its native name has no typing derivation here. -/
theorem missing_list_rec {U Γ ls T} (wf : OnCtx Γ (logical.IsType U)) :
    ¬ logical.HasType U Γ (.const ``List.rec ls) T := by
  intro typed
  obtain ⟨ci,found⟩ := supported_typed logical_ordered wf typed
  have absent : logical.constants ``List.rec = none := rfl
  rw [absent] at found
  cases found

#print axioms permitted_headers
#print axioms extended
#print axioms independence
#print axioms missing_list_rec

end Owe200.ForkSets.Quotients
