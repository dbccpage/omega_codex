import ForkPropositions
import CertifiedStream

namespace Owe200.ForkSets

open Lean4Lean ConLeche ConLeche.SetTheory ConLeche.SetModel Owe200.CoreModel Owe200.DeclarationBridge
universe u
variable {V : Type u} [SetTheory V] {C : Symbols (Value V)} {E : VEnv}

/-- One point supplies the value in the root and both leaf valuations of
    an open expression. Its assigned type may be data when a binder is empty. -/
structure PointAt (C : Symbols (Value V)) (vs : List Nat) (Γ : List VExpr) (t : VExpr) : Prop where
  root : ∀ ρ, Fits operations C vs Γ ρ → Member point (eval operations C vs ρ t)
  leaf : ∀ i τ, Fits ClassicalSets.operations (leafSymbols i C) vs Γ τ →
    pt ∈ˢ eval ClassicalSets.operations (leafSymbols i C) vs τ t

theorem forall_point (ord : E.Ordered) (model : Satisfies operations C E) {vs U Γ A B l}
    (wf : OnCtx (A::Γ) (E.IsType U)) (typed : E.HasType U (A::Γ) B (.sort l))
    (h : PointAt C vs (A::Γ) B) : PointAt C vs Γ (.forallE A B) where
  root ρ fits := by
    apply point_forall (body_small ord model wf typed fits)
    have leaf (i : Bool) x (hx : x ∈ˢ (eval operations C vs ρ A).leaf i) :
        pt ∈ˢ (body C vs ρ B).leaf i x := by
      rw [eval_leaf] at hx
      rw [body_leaf]
      exact h.leaf i _ ((fits_leaf i fits).extend _ _ hx)
    refine ⟨leaf false, leaf true, fun x hx => ?_⟩
    rw [body_value]
    exact h.root _ (fits.extend _ _ hx)
  leaf i τ fits := by
    apply (pt_mem_piV_iff _).mpr (fun x hx => h.leaf i _ (fits.extend _ _ hx))
    intro x hx
    exact IsTy_of_mem_univ (CoreModel.typing_sound ClassicalSets.laws ord (satisfies_leaf i model)
      wf typed vs (fits.extend _ _ hx))

private def universeOf (E : VEnv) (U : Nat) (Γ : List VExpr) (t : VExpr) :
    Option {l : VLevel // E.HasType U Γ t (.sort l)} := do
  let ⟨.sort l, h⟩ ← infer E U Γ t | none
  return ⟨l, h⟩

private def context (E : VEnv) (U : Nat) : (Γ : List VExpr) → Option (PLift (OnCtx Γ (E.IsType U)))
  | [] => some ⟨trivial⟩
  | A::Γ => do
    let rest ← context E U Γ
    let ⟨l, h⟩ ← universeOf E U Γ A
    return ⟨rest.down, l, h⟩

theorem checked_forall (ord : E.Ordered) (model : Satisfies operations C E) (U : Nat) {vs Γ A B}
    (ctx : (context E U (A::Γ)).isSome = true) (pass : (universeOf E U (A::Γ) B).isSome = true)
    (b : PointAt C vs (A::Γ) B) : PointAt C vs Γ (.forallE A B) :=
  forall_point ord model ((context E U (A::Γ)).get ctx).down
    ((universeOf E U (A::Γ) B).get pass).property b

#print axioms forall_point
#print axioms checked_forall

end Owe200.ForkSets
