import ForkListCalls

namespace Owe200.ForkSets.Lists

open Lean Lean4Lean ConLeche ConLeche.SetTheory ConLeche.SetModel Owe200.CoreModel Primitives
universe u
set_option maxRecDepth 16384

private theorem nil_root (V : Type u) [SetTheory V] (vs : List Nat) (ρ : Values (Value V))
    (h : Fits operations (symbols V) vs (domains 4 nilRule) ρ) :
    eval operations (symbols V) vs ρ (unlam 4 nilRule.lhs) = ρ 1 := by
  have p := nil_inputs _ _ _ _ h
  rw [nil_lhs]
  change call _ _ _ _ _ _ _ _ (applyFn _ _) = _
  rw [nil_lookup p.small, call_value p (nil_mem _), run_nil]

private theorem nil_leaf_eq (V : Type u) [SetTheory V] (vs : List Nat) (i : Bool) (τ : Values V)
    (h : Fits ClassicalSets.operations (leafSymbols i (symbols V)) vs (domains 4 nilRule) τ) :
    eval ClassicalSets.operations (leafSymbols i (symbols V)) vs τ (unlam 4 nilRule.lhs) = τ 1 := by
  have p := nil_inputs _ _ _ _ h
  rw [nil_lhs]
  change call _ _ _ _ _ _ _ _ (app ((symbols V ``List.nil [_]).leaf i) _) = _
  rw [nil_leaf_lookup i p.small, leaf_call_value p (leaf_nil_mem _), leaf_run_nil]

theorem nil_equation (V : Type u) [SetTheory V] (vs : List Nat) : SameAt (symbols V) vs [] nilRule.lhs nilRule.rhs := by
  iterate 4 apply SameAt.lam
  exact ⟨nil_root V vs,nil_leaf_eq V vs⟩

private theorem cons_root (V : Type u) [SetTheory V] (vs : List Nat) (ρ : Values (Value V))
    (h : Fits operations (symbols V) vs (domains 6 consRule) ρ) :
    eval operations (symbols V) vs ρ (unlam 6 consRule.lhs) = eval operations (symbols V) vs ρ (unlam 6 consRule.rhs) := by
  obtain ⟨p,hx,old⟩ := cons_inputs _ _ _ _ h
  have ht : Member (ρ 0) (carrier (ρ 5)) := (list_lookup p.small) ▸ old
  rw [cons_lhs,cons_rhs,cons_lookup p.small hx ht,call_value p (cons_mem hx ht),call_value p ht,run_cons _ _ _ ht]
  rfl

private theorem cons_leaf_eq (V : Type u) [SetTheory V] (vs : List Nat) (i : Bool) (τ : Values V)
    (h : Fits ClassicalSets.operations (leafSymbols i (symbols V)) vs (domains 6 consRule) τ) :
    eval ClassicalSets.operations (leafSymbols i (symbols V)) vs τ (unlam 6 consRule.lhs) =
      eval ClassicalSets.operations (leafSymbols i (symbols V)) vs τ (unlam 6 consRule.rhs) := by
  obtain ⟨p,hx,old⟩ := cons_inputs _ _ _ _ h
  have ht : τ 0 ∈ˢ words (τ 5) := (list_leaf_lookup i p.small) ▸ old
  rw [cons_lhs,cons_rhs]
  change call _ _ _ _ _ _ _ _ (applyCons _ ((symbols V ``List.cons [_]).leaf i) _ _ _) = _
  rw [cons_leaf_lookup i p.small hx ht,leaf_call_value p (leaf_cons_mem hx ht),leaf_call_value p ht,leaf_run_cons _ _ _ ht]
  rfl

theorem cons_equation (V : Type u) [SetTheory V] (vs : List Nat) : SameAt (symbols V) vs [] consRule.lhs consRule.rhs := by
  iterate 6 apply SameAt.lam
  exact ⟨cons_root V vs,cons_leaf_eq V vs⟩

theorem library_model (V : Type u) [SetTheory V] : Satisfies operations (symbols V) library := by
  have prior := rec_model V
  refine ⟨prior.header,?_⟩
  intro d h vs arity
  rcases h with rfl | rfl | h
  · exact (cons_equation V vs).root _ trivial
  · exact (nil_equation V vs).root _ trivial
  · exact prior.equation h vs arity

#print axioms nil_equation
#print axioms cons_equation
#print axioms library_model

end Owe200.ForkSets.Lists
