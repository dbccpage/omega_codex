import ForkListRecursor
import OpenPrimitiveRules

namespace Owe200.ForkSets.Lists

open Lean Lean4Lean Owe200.DeclarationBridge Primitives
universe u v

noncomputable def nilRedex (A : Type u) (m : List A → Sort v) (z : m []) (s : ∀ x t, m t → m (x::t)) :
    m [] := @List.rec A m z s []
def nilBranch (A : Type u) (m : List A → Sort v) (z : m []) (_s : ∀ x t, m t → m (x::t)) : m [] := z

noncomputable def consRedex (A : Type u) (m : List A → Sort v) (z : m []) (s : ∀ x t, m t → m (x::t)) (x : A) (t : List A) :
    m (x::t) := @List.rec A m z s (x::t)
noncomputable def consBranch (A : Type u) (m : List A → Sort v) (z : m []) (s : ∀ x t, m t → m (x::t)) (x : A) (t : List A) :
    m (x::t) := s x t (@List.rec A m z s t)

def nilRule : VDefEq := primitiveRule% nilRedex nilBranch [v,u]
def consRule : VDefEq := primitiveRule% consRedex consBranch [v,u]

theorem nil_typed : nilRule.WF recEnv := ⟨inferred_hasType rfl,inferred_hasType rfl⟩
theorem cons_typed : consRule.WF recEnv := ⟨inferred_hasType rfl,inferred_hasType rfl⟩

def library := (recEnv.addDefEq nilRule).addDefEq consRule
theorem library_ordered : library.Ordered := .defeq (.defeq rec_ordered nil_typed)
  ⟨cons_typed.1.mono VEnv.addDefEq_le,cons_typed.2.mono VEnv.addDefEq_le⟩

theorem nil_iota : OpenJudgment library 4 nilRule := by
  have mem : library.defeqs nilRule := Or.inr (Or.inl rfl)
  have wf := (telescope_formed library_ordered (Γ := []) trivial
    ((library_ordered.defEqWF mem).1.isType library_ordered trivial) 4).1
  apply under_lambdas library_ordered _ wf (inferred_hasType rfl) (inferred_hasType rfl)
  exact .extra (df := nilRule) (ls := [.param 0,.param 1]) mem (by decide) rfl

theorem cons_iota : OpenJudgment library 6 consRule := by
  have mem : library.defeqs consRule := Or.inl rfl
  have wf := (telescope_formed library_ordered (Γ := []) trivial
    ((library_ordered.defEqWF mem).1.isType library_ordered trivial) 6).1
  apply under_lambdas library_ordered _ wf (inferred_hasType rfl) (inferred_hasType rfl)
  exact .extra (df := consRule) (ls := [.param 0,.param 1]) mem (by decide) rfl

#print axioms nil_iota
#print axioms cons_iota
#print axioms library_ordered

end Owe200.ForkSets.Lists
