import QuotientConstructorArgument

namespace Owe200.ForkSets.Quotients

open Lean Lean4Lean ConLeche ConLeche.SetTheory ConLeche.SetModel Owe200.CoreModel Owe200.DeclarationBridge
open Primitives
universe u v
set_option maxRecDepth 32768
set_option maxHeartbeats 110000


private theorem root_calculation (V : Type u) [SetTheory V] (vs : List Nat) (ρ : Values (Value V))
    (h : Fits operations (withLift V) vs (domains 6 liftRule) ρ) :
    eval operations (withLift V) vs ρ (unlam 6 liftRule.lhs) = eval operations (withLift V) vs ρ (unlam 6 liftRule.rhs) := by
  let n := level vs
  let v := outputLevel vs
  let A := ρ 5
  let R := ρ 4
  let f := ρ 2
  have input := inputs operations (withLift V) vs ρ h
  have keep := input.invariant_at operations (withLift V) vs ρ (withInd V) vs (fun j => ρ (j+2))
    (lookup_eq V [v]).symm rfl rfl rfl rfl
  have inv := root_invariant vs (fun j => ρ (j+2)) (h := ρ 1) input.output input.map keep
  have consistency := input.consistency
  rw [lookup_eq] at consistency
  have args := arguments (C := withInd V) (n := n) (v := v) input.small input.rel input.output input.map consistency
    (constructed_typed input.small input.rel input.element)
  rw [redex_value,branch_value,lookup_lift]
  exact (apply_lift _ args).trans ((congrArg (liftAt n A R f) (constructed input.small input.rel input.element)).trans
    (lift_beta input.small input.element inv))

private theorem leaf_calculation (V : Type u) [SetTheory V] (vs : List Nat) (i : Bool) (τ : Values V)
    (h : Fits ClassicalSets.operations (leafSymbols i (withLift V)) vs (domains 6 liftRule) τ) :
    eval ClassicalSets.operations (leafSymbols i (withLift V)) vs τ (unlam 6 liftRule.lhs) =
      eval ClassicalSets.operations (leafSymbols i (withLift V)) vs τ (unlam 6 liftRule.rhs) := by
  let n := level vs
  let v := outputLevel vs
  let A := τ 5
  let R := τ 4
  let f := τ 2
  have input := inputs ClassicalSets.operations (leafSymbols i (withLift V)) vs τ h
  have keep := input.invariant_at ClassicalSets.operations (leafSymbols i (withLift V)) vs τ
    (leafSymbols i (withInd V)) vs (fun j => τ (j+2)) (congrArg (fun x : Value V => x.leaf i) (lookup_eq V [v]).symm)
      rfl rfl rfl rfl
  have inv := leaf_invariant i vs (fun j => τ (j+2)) (h := τ 1) input.output input.map keep
  have consistency := input.consistency
  simp only [leafSymbols, lookup_eq] at consistency
  have args := arguments_leaf (C := withInd V) (n := n) (v := v) (i := i) input.small input.rel input.output input.map consistency
    (constructed_leaf_typed i input.small input.rel input.element)
  rw [redex_value,branch_value]
  simp only [leafSymbols,lookup_lift]
  exact (apply_lift_leaf _ args).trans ((congrArg (liftLeaf n A R f) (constructed_leaf i input.small input.rel input.element)).trans
    (liftLeaf_beta input.small input.element inv))

/-- The new equation is a strict equality of data-valued open terms at
    the root and every leaf. It holds for every universe assignment. -/
theorem calculation (V : Type u) [SetTheory V] (vs : List Nat) : SameAt (withLift V) vs [] liftRule.lhs liftRule.rhs := by
  iterate 6 apply SameAt.lam
  exact ⟨root_calculation V vs,leaf_calculation V vs⟩

theorem computation_model (V : Type u) [SetTheory V] : Satisfies operations (withLift V) computationEnv := by
  have prior := lift_model V
  refine ⟨prior.header, ?_⟩
  intro d included vs arity
  rcases included with rfl | old
  · exact (calculation V vs).root _ trivial
  · exact prior.equation old vs arity

#print axioms calculation
#print axioms computation_model

end Owe200.ForkSets.Quotients
