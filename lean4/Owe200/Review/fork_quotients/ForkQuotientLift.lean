import ForkQuotientInduction

namespace Owe200.ForkSets.Quotients

open Lean Lean4Lean ConLeche ConLeche.SetTheory ConLeche.SetModel Owe200.CoreModel Owe200.DeclarationBridge
open Primitives
universe u
variable {V : Type u} [SetTheory V]
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

def invariantType := domain (afterBinders 4 liftH.type)
def outputLevel (vs : List Nat) := (VLevel.param 1).eval vs

theorem leaf_invariant (i : Bool) (vs : List Nat) (τ : Values V) {h : V}
    (small : τ 1 ∈ˢ univ (outputLevel vs)) (f : τ 0 ∈ˢ piV (τ 3) (fun _ => τ 1))
    (proof : h ∈ˢ eval ClassicalSets.operations (leafSymbols i (withInd V)) vs τ invariantType) :
    LeafInvariant (τ 3) (τ 2) (τ 0) := by
  rintro a b ha hb ⟨p,hp⟩
  have eq := consume_leaf (C := withInd V) (vs := vs) (i := i) (τ := τ) (xs := [a,b,p]) proof
    (.cons ha (.cons hb (.cons hp .nil)))
  have fa := app_mem_piV (B := fun _ => τ 1) f ha
  have fb := app_mem_piV (B := fun _ => τ 1) f hb
  change _ ∈ˢ app (app (app ((eqValue _ [outputLevel vs]).leaf i) (τ 1)) (app (τ 0) a)) (app (τ 0) b) at eq
  rw [eq_leaf_apply _ i small fa fb] at eq
  exact of_mem_truthVal eq

theorem root_invariant (vs : List Nat) (ρ : Values (Value V)) {h : Value V}
    (small : Member (ρ 1) (sort (outputLevel vs))) (f : Member (ρ 0) (arrow (ρ 3) (ρ 1)))
    (proof : Member h (eval operations (withInd V) vs ρ invariantType)) :
    Invariant (ρ 3) (ρ 2) (ρ 0) := by
  have leaves (i : Bool) : LeafInvariant ((ρ 3).leaf i) ((ρ 2).leaf i) ((ρ 0).leaf i) := by
    have hp := member_leaf proof i
    rw [eval_leaf] at hp
    apply leaf_invariant i vs (leafValues i ρ) _ _ hp
    · cases i <;> first | exact small.left | exact small.right
    · cases i <;> first | exact f.left | exact f.right
  refine ⟨leaves false, leaves true, ?_⟩
  rintro a b ha hb ⟨p,hp⟩
  have eq := consume (C := withInd V) (vs := vs) (ρ := ρ) (xs := [a,b,p]) proof
    (.cons ha (.cons hb (.cons hp .nil)))
  have fa : Member (applyFn (ρ 0) a) (ρ 1) := apply_member (B := constant _) f ha
  have fb : Member (applyFn (ρ 0) b) (ρ 1) := apply_member (B := constant _) f hb
  change Member _ (applyFn (applyFn (applyFn (eqValue _ [outputLevel vs]) (ρ 1)) (applyFn (ρ 0) a)) (applyFn (ρ 0) b)) at eq
  rw [eq_apply _ small fa fb] at eq
  exact (identity_forced _ _).mp (proof_point (prop_small _ _ _) eq ▸ eq)

def liftBody (vs : List Nat) : OpenTerm V where
  root ρ := liftAt (level vs) (ρ 5) (ρ 4) (ρ 2) (ρ 0)
  leaf _ τ := liftLeaf (level vs) (τ 5) (τ 4) (τ 2) (τ 0)
  restrict i _ := by cases i <;> rfl

def liftValue (C : Symbols (Value V)) (vs : List Nat) := value C liftH 6 (liftBody vs) vs
def liftEnv := insertH indEnv liftH
def withLift (V : Type u) [SetTheory V] := replace (withInd V) liftH (liftValue (withInd V))
theorem lift_ordered : liftEnv.Ordered := addHeader_ordered (ci := liftH) ind_ordered rfl

theorem lift_model (V : Type u) [SetTheory V] : Satisfies operations (withLift V) liftEnv := by
  apply install_poly ind_ordered (ind_model V) (h := liftH) (by rfl)
  intro vs _
  constructor
  · intro ρ fits
    let σ (j : Nat) := ρ (j+2)
    have small : Member (ρ 5) (sort (level vs)) := fits.1.1.1.1.1.2
    have rel : Member (ρ 4) (relationType (ρ 5)) := fits.1.1.1.1.2
    have inv := root_invariant vs σ (h := ρ 1) fits.1.1.1.2 fits.1.1.2 fits.1.2
    have q : Member (ρ 0) (applyFn (applyFn (quotientValue _ [level vs]) (ρ 5)) (ρ 4)) := fits.2
    rw [quotient_apply _ small rel] at q
    exact lift_member small fits.1.1.2 inv q
  · intro i τ fits
    let σ (j : Nat) := τ (j+2)
    have small : τ 5 ∈ˢ univ (level vs) := fits.1.1.1.1.1.2
    have rel : τ 4 ∈ˢ leafRelationType (τ 5) := fits.1.1.1.1.2
    have inv := leaf_invariant i vs σ (h := τ 1) fits.1.1.1.2 fits.1.1.2 fits.1.2
    have q : τ 0 ∈ˢ app (app ((quotientValue _ [level vs]).leaf i) (τ 5)) (τ 4) := fits.2
    rw [quotient_leaf _ i small rel] at q
    exact liftLeaf_member small fits.1.1.2 inv q

#print axioms leaf_invariant
#print axioms root_invariant
#print axioms lift_model

end
end Owe200.ForkSets.Quotients
