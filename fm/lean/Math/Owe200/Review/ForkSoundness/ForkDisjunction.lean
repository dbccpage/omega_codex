import ForkPropositions

namespace Owe200.ForkSets

open ConLeche ConLeche.SetTheory ConLeche.SetModel Owe200.CoreModel
universe u
variable {V : Type u} [SetTheory V]
noncomputable section

/-- Every small leaf type has a root code restricting to it. The fibre is
    empty in this lift. Its leaf elements need not themselves lift. -/
def liftType (a : V) : Value V := ⟨a,a,pairLam a a (fun _ _ => empty)⟩

theorem lift_small {a : V} {n} (ha : a ∈ˢ univ n) : Member (liftType a) (sort n) := by
  refine ⟨ha, ha, ?_⟩
  change pairLam a a _ ∈ˢ fibre (sort n) a a
  rw [fibre_sort ha ha]
  exact pair_intro (fun _ _ _ _ => empty_mem_univ _) (fun _ _ _ _ => IsTy_univ _)

theorem over_universe {F B : Family V} {n} (h : ∀ x, Member x (sort n) → Member (F.val x) (B.val x)) :
    InFamily (sort n) F B :=
  ⟨fun a ha => (h (liftType a) (lift_small ha)).left, fun a ha => (h (liftType a) (lift_small ha)).right, h⟩

def disjunction : Value V :=
  operations.lam (sort 0) fun p => operations.lam (sort 0) (orCode p)

theorem or_apply {P Q : Value V} (hp : Member P (sort 0)) (hq : Member Q (sort 0)) :
    applyFn (applyFn disjunction P) Q = orCode P Q := by
  have first := beta (capture (fun p : Value V => operations.lam (sort 0) (orCode p))) hp
  change applyFn disjunction P = operations.lam (sort 0) (orCode P) at first
  rw [first]
  exact beta (capture (orCode P)) hq

theorem arrow_small {P Q : Value V} {i j} (p : Member P (sort i)) (q : Member Q (sort j)) :
    Member (arrow P Q) (sort (Lean.Nat.imax i j)) := product_small p (constant_in q)

theorem disjunction_typed : Member (disjunction (V := V)) (arrow (sort 0) (arrow (sort 0) (sort 0))) := by
  apply abstract_member (j := 1) _ (constant_in (arrow_small (sort_member 0) (sort_member 0)))
  apply over_universe
  intro p _
  change Member (operations.lam (sort 0) (orCode p)) (arrow (sort 0) (sort 0))
  apply abstract_member _ (constant_in (sort_member 0))
  apply over_universe
  intro q _
  exact prop_small _ _ _

private def injDomain (right : Bool) (p q : Value V) := if right then q else p
private def branchTy (right : Bool) (p q : Value V) :=
  arrow (injDomain right p q) (applyFn (applyFn disjunction p) q)

private theorem capture_branch (right : Bool) (p q : Value V) : (capture (branchTy right p)).val q = branchTy right p q := by
  cases right <;> rfl

def injectionType (right : Bool) : Value V :=
  operations.pi (sort 0) fun p => operations.pi (sort 0) (branchTy right p)

private theorem branch_small (right : Bool) {p q : Value V} (hp : Member p (sort 0)) (hq : Member q (sort 0)) :
    Member (branchTy right p q) (sort 0) := by
  dsimp only [branchTy]
  rw [or_apply hp hq]
  cases right
  · exact arrow_small hp (prop_small _ _ _)
  · exact arrow_small hq (prop_small _ _ _)

private theorem branch_forced (right : Bool) {p q : Value V} (hp : Member p (sort 0)) (hq : Member q (sort 0)) :
    Member point (branchTy right p q) := by
  dsimp only [branchTy]
  rw [or_apply hp hq]
  apply point_forall (constant_in (prop_small _ _ _))
  have leafProof {a P : V} (type : P ∈ˢ univ 0) (h : a ∈ˢ P) : pt ∈ˢ P := by
    rw [univ_zero] at type
    exact eq_pt_of_mem_univZero type h ▸ h
  cases right with
  | false =>
    exact ⟨fun _ h => pt_mem_truthVal (Or.inl (leafProof hp.left h)),
      fun _ h => pt_mem_truthVal (Or.inl (leafProof hp.right h)),
      fun _ h => (or_truth p q).mpr (Or.inl (proof_point hp h ▸ h))⟩
  | true =>
    exact ⟨fun _ h => pt_mem_truthVal (Or.inr (leafProof hq.left h)),
      fun _ h => pt_mem_truthVal (Or.inr (leafProof hq.right h)),
      fun _ h => (or_truth p q).mpr (Or.inr (proof_point hq h ▸ h))⟩

/-- One uniform proof point realizes each polymorphic constructor at
    its actual type, including predicates unsupported at the root. -/
theorem injections (right : Bool) : Member (point (V := V)) (injectionType right) := by
  have innerType (p : Value V) (hp : Member p (sort 0)) :
      Member (operations.pi (sort 0) (branchTy right p)) (sort 0) := by
    apply product_small (j := 0) (sort_member 0) (over_universe _)
    intro q hq
    rw [capture_branch]; exact branch_small right hp hq
  have innerProof (p : Value V) (hp : Member p (sort 0)) :
      Member point (operations.pi (sort 0) (branchTy right p)) := by
    apply point_forall (j := 0)
    · apply over_universe; intro q hq; rw [capture_branch]; exact branch_small right hp hq
    · apply over_universe; intro q hq; rw [capture_branch]; exact branch_forced right hp hq
  apply point_forall (j := 0)
  · apply over_universe; intro p hp; cases right <;> exact innerType p hp
  · apply over_universe; intro p hp; cases right <;> exact innerProof p hp

#print axioms over_universe
#print axioms or_apply
#print axioms disjunction_typed
#print axioms injections

end
end Owe200.ForkSets
