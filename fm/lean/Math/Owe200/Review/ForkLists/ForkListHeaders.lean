import ForkListFold
import ForkHeaders

namespace Owe200.ForkSets.Lists

open Lean Lean4Lean ConLeche ConLeche.SetTheory ConLeche.SetModel Owe200.CoreModel Owe200.DeclarationBridge Primitives
universe u
variable {V : Type u} [SetTheory V]
noncomputable section

def listH : VConstVal := primitiveHeader% List
def nilH : VConstVal := primitiveHeader% List.nil
def consH : VConstVal := primitiveHeader% List.cons
def recH : VConstVal := primitiveHeader% List.rec

def listEnv := insertH .empty listH
def nilEnv := insertH listEnv nilH
def consEnv := insertH nilEnv consH
def recEnv := insertH consEnv recH
theorem list_ordered : listEnv.Ordered := addHeader_ordered (ci := listH) .empty rfl
theorem nil_ordered : nilEnv.Ordered := addHeader_ordered (ci := nilH) list_ordered rfl
theorem cons_ordered : consEnv.Ordered := addHeader_ordered (ci := consH) nil_ordered rfl
theorem rec_ordered : recEnv.Ordered := addHeader_ordered (ci := recH) cons_ordered rfl

def listBody : OpenTerm V where
  root ρ := carrier (ρ 0)
  leaf _ τ := words (τ 0)
  restrict i _ := by cases i <;> rfl
def consBody : OpenTerm V where
  root ρ := consValue (ρ 1) (ρ 0)
  leaf _ τ := prepend (τ 1) (τ 0)
  restrict i _ := by cases i <;> rfl

def initial (V : Type u) [SetTheory V] : Symbols (Value V) := fun _ _ => nilValue
def listValue (C : Symbols (Value V)) := value C listH 1 listBody
def nilSymbol (C : Symbols (Value V)) := value C nilH 1 (.fixed nilValue)
def consSymbol (C : Symbols (Value V)) := value C consH 3 consBody
def withList (V : Type u) [SetTheory V] := replace (initial V) listH (listValue (initial V))
def withNil (V : Type u) [SetTheory V] := replace (withList V) nilH (nilSymbol (withList V))
def withCons (V : Type u) [SetTheory V] := replace (withNil V) consH (consSymbol (withNil V))

def param (vs : List Nat) : Nat := (VLevel.param 0).eval vs

theorem list_model (V : Type u) [SetTheory V] : Satisfies operations (withList V) listEnv := by
  have start : Satisfies operations (initial V) .empty := ⟨nofun,nofun⟩
  apply install_term VEnv.Ordered.empty start (h := listH) (by rfl)
  intro vs _
  constructor
  · intro ρ h; exact carrier_small (n := param vs) (A := ρ 0) h.2
  · intro i τ h; exact words_small (n := param vs) (A := τ 0) (mem_tg_of_mem_univ h.2)

theorem list_apply (C : Symbols (Value V)) {n A} (ha : Member A (sort (n+1))) :
    applyFn (listValue C [n]) A = carrier A :=
  value_beta (C := C) (h := listH) (vs := [n]) (xs := [A]) listBody (.cons ha .nil)
theorem list_leaf (C : Symbols (Value V)) {n A} (i : Bool) (ha : A ∈ˢ univ (n+1)) :
    app ((listValue C [n]).leaf i) A = words A :=
  value_leaf_beta (C := C) (h := listH) (vs := [n]) (xs := [A]) listBody (.cons ha .nil)

theorem nil_model (V : Type u) [SetTheory V] : Satisfies operations (withNil V) nilEnv := by
  apply install_term list_ordered (list_model V) (h := nilH) (by rfl)
  intro vs _
  constructor
  · intro ρ h
    change Member nilValue (applyFn (listValue _ [param vs]) (ρ 0))
    rw [list_apply (initial V) (n := param vs) h.2]; exact nil_mem _
  · intro i τ h
    change (nilValue (V := V)).leaf i ∈ˢ app ((listValue _ [param vs]).leaf i) (τ 0)
    rw [list_leaf (initial V) (n := param vs) i h.2]; cases i <;> exact leaf_nil_mem _

theorem nil_apply (C : Symbols (Value V)) {n A} (ha : Member A (sort (n+1))) :
    applyFn (nilSymbol C [n]) A = nilValue :=
  value_beta (C := C) (h := nilH) (vs := [n]) (xs := [A]) (.fixed nilValue) (.cons ha .nil)
theorem nil_leaf (C : Symbols (Value V)) {n A} (i : Bool) (ha : A ∈ˢ univ (n+1)) :
    app ((nilSymbol C [n]).leaf i) A = emptyCode := by
  have h := value_leaf_beta (C := C) (h := nilH) (vs := [n]) (xs := [A]) (i := i) (.fixed nilValue) (.cons ha .nil)
  cases i <;> exact h

theorem cons_model (V : Type u) [SetTheory V] : Satisfies operations (withCons V) consEnv := by
  apply install_term nil_ordered (nil_model V) (h := consH) (by rfl)
  intro vs _
  constructor
  · intro ρ h
    have small : Member (ρ 2) (sort (param vs+1)) := h.1.1.2
    have eq := list_apply (initial V) small
    change Member (consValue (ρ 1) (ρ 0)) (applyFn (listValue _ [param vs]) (ρ 2))
    rw [eq]; exact cons_mem h.1.2 (eq ▸ h.2)
  · intro i τ h
    have small : τ 2 ∈ˢ univ (param vs+1) := h.1.1.2
    have eq := list_leaf (initial V) i small
    change prepend (τ 1) (τ 0) ∈ˢ app ((listValue _ [param vs]).leaf i) (τ 2)
    rw [eq]; exact leaf_cons_mem h.1.2 (eq ▸ h.2)

theorem cons_apply {n A x t} (small : Member A (sort (V := V) (n+1))) (hx : Member x A) (ht : Member t (carrier A)) :
    [A,x,t].foldl applyFn (consSymbol (withNil V) [n]) = consValue x t := by
  apply value_beta (C := withNil V) (h := consH) (vs := [n]) (xs := [A,x,t]) consBody
  refine .cons small (.cons hx (.cons ?_ .nil))
  change Member t (applyFn (listValue (initial V) [n]) A)
  rw [list_apply _ small]; exact ht

theorem cons_leaf {n A x t} (i : Bool) (small : A ∈ˢ univ (V := V) (n+1)) (hx : x ∈ˢ A) (ht : t ∈ˢ words A) :
    [A,x,t].foldl app ((consSymbol (withNil V) [n]).leaf i) = prepend x t := by
  apply value_leaf_beta (C := withNil V) (h := consH) (vs := [n]) (xs := [A,x,t]) (i := i) consBody
  refine .cons small (.cons hx (.cons ?_ .nil))
  change t ∈ˢ app ((listValue (initial V) [n]).leaf i) A
  rw [list_leaf _ i small]; exact ht

#print axioms rec_ordered
#print axioms list_model
#print axioms nil_model
#print axioms cons_model
#print axioms cons_apply

end
end Owe200.ForkSets.Lists
