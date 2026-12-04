import ListEquations

namespace Owe200.ForkSets.Lists

open Lean Lean4Lean Owe200.CoreModel Primitives
universe u
variable {D : Type u}

@[ext] structure Heads (D : Type u) where
  list : D
  nil : D
  cons : D

def heads (C : Symbols D) (n : Nat) : Heads D := ⟨C ``List [n],C ``List.nil [n],C ``List.cons [n]⟩
def applyCons (M : Operations D) (ctor A x t : D) := M.app (M.app (M.app ctor A) x) t
def call (M : Operations D) (C : Symbols D) (v n : Nat) (A m z s q : D) := [A,m,z,s,q].foldl M.app (C ``List.rec [v,n])

/-- The common four arguments of the native recursor, with their complete
    dependent types and the two universe levels in native order. -/
structure Prefix (M : Operations D) (H : Heads D) (v n : Nat) (A m z s : D) : Prop where
  small : M.mem A (M.sort (n+1))
  motive : M.mem m (M.pi (M.app H.list A) fun _ => M.sort v)
  base : M.mem z (M.app m (M.app H.nil A))
  step : M.mem s (M.pi A fun x => M.pi (M.app H.list A) fun t => M.pi (M.app m t) fun _ =>
    M.app m (applyCons M H.cons A x t))

variable (M : Operations D) (C : Symbols D) (vs : List Nat) (ρ : Values D)

theorem nil_inputs (h : Fits M C vs (domains 4 nilRule) ρ) :
    Prefix M (heads C (elementLevel vs)) (param vs) (elementLevel vs) (ρ 3) (ρ 2) (ρ 1) (ρ 0) :=
  ⟨h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

theorem cons_inputs (h : Fits M C vs (domains 6 consRule) ρ) :
    Prefix M (heads C (elementLevel vs)) (param vs) (elementLevel vs) (ρ 5) (ρ 4) (ρ 3) (ρ 2) ∧
    M.mem (ρ 1) (ρ 5) ∧ M.mem (ρ 0) (M.app (C ``List [elementLevel vs]) (ρ 5)) :=
  ⟨⟨h.1.1.1.1.1.2,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2⟩,h.1.2,h.2⟩

theorem nil_lhs : eval M C vs ρ (unlam 4 nilRule.lhs) = call M C (param vs) (elementLevel vs)
    (ρ 3) (ρ 2) (ρ 1) (ρ 0) (M.app (C ``List.nil [elementLevel vs]) (ρ 3)) := rfl

theorem cons_lhs : eval M C vs ρ (unlam 6 consRule.lhs) = call M C (param vs) (elementLevel vs)
    (ρ 5) (ρ 4) (ρ 3) (ρ 2) (applyCons M (C ``List.cons [elementLevel vs]) (ρ 5) (ρ 1) (ρ 0)) := rfl

theorem cons_rhs : eval M C vs ρ (unlam 6 consRule.rhs) = M.app (M.app (M.app (ρ 2) (ρ 1)) (ρ 0))
    (call M C (param vs) (elementLevel vs) (ρ 5) (ρ 4) (ρ 3) (ρ 2) (ρ 0)) := rfl

#print axioms nil_inputs
#print axioms cons_inputs

end Owe200.ForkSets.Lists
