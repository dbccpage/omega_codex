import ListEquationInputs
import ForkComputations

namespace Owe200.ForkSets.Lists

open Lean Lean4Lean ConLeche ConLeche.SetTheory ConLeche.SetModel Owe200.CoreModel Primitives
universe u
variable {V : Type u} [SetTheory V]
noncomputable section

private theorem same_heads (V : Type u) [SetTheory V] (n : Nat) :
    heads (symbols V) n = heads (withCons V) n := rfl

private theorem same_leaves (V : Type u) [SetTheory V] (i : Bool) (n : Nat) :
    heads (leafSymbols i (symbols V)) n = heads (leafSymbols i (withCons V)) n := by
  exact congrArg (fun h : Heads (Value V) => (⟨h.list.leaf i,h.nil.leaf i,h.cons.leaf i⟩ : Heads V)) (same_heads V n)

private theorem rec_lookup (V : Type u) [SetTheory V] (vs : List Nat) :
    symbols V ``List.rec vs = recSymbol (withCons V) vs := rfl

theorem list_lookup {n A} (small : Member A (sort (V := V) (n+1))) :
    applyFn (symbols V ``List [n]) A = carrier A := by
  have found : symbols V ``List [n] = listValue (initial V) [n] := rfl
  rw [found]; exact list_apply _ small

theorem nil_lookup {n A} (small : Member A (sort (V := V) (n+1))) :
    applyFn (symbols V ``List.nil [n]) A = nilValue := by
  have found : symbols V ``List.nil [n] = nilSymbol (withList V) [n] := rfl
  rw [found]; exact nil_apply _ small

theorem cons_lookup {n A x t} (small : Member A (sort (V := V) (n+1))) (hx : Member x A) (ht : Member t (carrier A)) :
    applyCons operations (symbols V ``List.cons [n]) A x t = consValue x t := by
  have found : symbols V ``List.cons [n] = consSymbol (withNil V) [n] := rfl
  rw [found]; exact cons_apply small hx ht

theorem list_leaf_lookup {n A} (i : Bool) (small : A ∈ˢ univ (V := V) (n+1)) :
    app ((symbols V ``List [n]).leaf i) A = words A := list_leaf (initial V) i small
theorem nil_leaf_lookup {n A} (i : Bool) (small : A ∈ˢ univ (V := V) (n+1)) :
    app ((symbols V ``List.nil [n]).leaf i) A = emptyCode := nil_leaf (withList V) i small
theorem cons_leaf_lookup {n A x t} (i : Bool) (small : A ∈ˢ univ (V := V) (n+1)) (hx : x ∈ˢ A) (ht : t ∈ˢ words A) :
    applyCons ClassicalSets.operations ((symbols V ``List.cons [n]).leaf i) A x t = prepend x t := cons_leaf i small hx ht

private theorem args {C : Symbols (Value V)} {v n A m z s q} (p : Prefix operations (heads C n) v n A m z s)
    (hq : Member q (applyFn (C ``List [n]) A)) :
    Arguments C [v,n] (fun _ => sort 0) [A,m,z,s,q] recH.type :=
  .cons p.small (.cons p.motive (.cons p.base (.cons p.step (.cons hq .nil))))

private theorem leaf_args {C : Symbols (Value V)} {i v n A m z s q}
    (p : Prefix ClassicalSets.operations (heads (leafSymbols i C) n) v n A m z s)
    (hq : q ∈ˢ app ((C ``List [n]).leaf i) A) :
    LeafArguments C [v,n] i (fun _ => univ 0) [A,m,z,s,q] recH.type :=
  .cons p.small (.cons p.motive (.cons p.base (.cons p.step (.cons hq .nil))))

theorem call_value {v n A m z s q} (p : Prefix operations (heads (symbols V) n) v n A m z s)
    (hq : Member q (carrier A)) : call operations (symbols V) v n A m z s q = run z s q := by
  have cap : applyFn (withCons V ``List [n]) A = carrier A := list_apply (initial V) p.small
  rw [same_heads] at p
  have inputs := args p (cap.symm ▸ hq)
  unfold call; rw [rec_lookup]
  exact value_beta (h := recH) recBody inputs

theorem leaf_call_value {i v n A m z s q}
    (p : Prefix ClassicalSets.operations (heads (leafSymbols i (symbols V)) n) v n A m z s)
    (hq : q ∈ˢ words A) : call ClassicalSets.operations (leafSymbols i (symbols V)) v n A m z s q = runLeaf z s q := by
  have cap : app ((withCons V ``List [n]).leaf i) A = words A := list_leaf (initial V) i p.small
  rw [same_leaves] at p
  have inputs := leaf_args p (cap.symm ▸ hq)
  unfold call leafSymbols; rw [rec_lookup]
  exact value_leaf_beta (h := recH) recBody inputs

#print axioms call_value
#print axioms leaf_call_value

end
end Owe200.ForkSets.Lists
