import QuotientRules

namespace Owe200.ForkSets.Quotients

open Lean4Lean Owe200.CoreModel Primitives
universe u
variable {D : Type u} (M : Operations D) (C : Symbols D) (vs : List Nat) (ρ : Values D)

/-- Expose the finite syntax before specializing the interpretation to the
    set operations. Only one constant, equality at the output level, occurs
    in the consistency binder. -/
def condition (eq B f R A : D) : D :=
  M.pi A fun a => M.pi A fun b => M.pi (M.app (M.app R a) b) fun _ =>
    M.app (M.app (M.app eq B) (M.app f a)) (M.app f b)

theorem condition_eval : eval M C vs ρ invariantType =
    condition M (C ``Eq [outputLevel vs]) (ρ 1) (ρ 0) (ρ 2) (ρ 3) := rfl

structure Inputs : Prop where
  small : M.mem (ρ 5) (M.sort (level vs))
  rel : M.mem (ρ 4) (M.pi (ρ 5) fun _ => M.pi (ρ 5) fun _ => M.sort 0)
  output : M.mem (ρ 3) (M.sort (outputLevel vs))
  map : M.mem (ρ 2) (M.pi (ρ 5) fun _ => ρ 3)
  consistency : M.mem (ρ 1) (condition M (C ``Eq [outputLevel vs]) (ρ 3) (ρ 2) (ρ 4) (ρ 5))
  element : M.mem (ρ 0) (ρ 5)

theorem inputs (h : Fits M C vs (domains 6 liftRule) ρ) : Inputs M C vs ρ :=
  ⟨h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem Inputs.invariant_at (h : Inputs M C vs ρ) (C' : Symbols D) (us : List Nat) (σ : Values D)
    (same : C' ``Eq [outputLevel us] = C ``Eq [outputLevel vs])
    (a : σ 3 = ρ 5) (r : σ 2 = ρ 4) (b : σ 1 = ρ 3) (f : σ 0 = ρ 2) :
    M.mem (ρ 1) (eval M C' us σ invariantType) := by
  rw [condition_eval,same,a,r,b,f]
  exact h.consistency

theorem redex_value : eval M C vs ρ (unlam 6 liftRule.lhs) =
    [ρ 5,ρ 4,ρ 3,ρ 2,ρ 1,[ρ 5,ρ 4,ρ 0].foldl M.app (C ``Quot.mk [level vs])].foldl M.app
      (C ``Quot.lift [level vs,outputLevel vs]) := rfl

theorem branch_value : eval M C vs ρ (unlam 6 liftRule.rhs) = M.app (ρ 2) (ρ 0) := rfl

#print axioms inputs
#print axioms redex_value

end Owe200.ForkSets.Quotients
