import ForkPropext

namespace Owe200.ForkSets.Primitives

open Lean Lean4Lean ConLeche ConLeche.SetTheory ConLeche.SetModel Owe200.CoreModel Owe200.DeclarationBridge
universe u
variable {V : Type u} [SetTheory V]
noncomputable section

def eqRecEnv := insertH extEnv eqRecH
def eqRecValue (C : Symbols (Value V)) := value C eqRecH 6 (.var 2)
def withEqRec (V : Type u) [SetTheory V] := replace (withExt V) eqRecH (eqRecValue (withExt V))
theorem eqRec_ordered : eqRecEnv.Ordered := addHeader_ordered (ci := eqRecH) ext_ordered rfl

/-- At the root a proof of identity forces equality of the full root
    values, so a dependent motive takes equal values at both endpoints.
    At each leaf the same argument applies to the two restricted values. -/
theorem eqRec_model (V : Type u) [SetTheory V] : Satisfies operations (withEqRec V) eqRecEnv := by
  apply install_term ext_ordered (propext_model V) (h := eqRecH) (by rfl)
  intro vs _
  constructor
  · intro ρ fits
    let n := (VLevel.param 1).eval vs
    have hA : Member (ρ 5) (sort n) := fits.1.1.1.1.1.2
    have ha : Member (ρ 4) (ρ 5) := fits.1.1.1.1.2
    have hb : Member (ρ 1) (ρ 5) := fits.1.2
    have h : Member (ρ 0) (applyFn (applyFn (applyFn (eqValue _ [n]) (ρ 5)) (ρ 4)) (ρ 1)) := fits.2
    rw [eq_apply _ hA ha hb] at h
    have one := proof_point (prop_small _ _ _) h
    have same : ρ 4 = ρ 1 := (identity_forced _ _).mp (one ▸ h)
    have d : Member (ρ 2) (applyFn (applyFn (ρ 3) (ρ 4)) (applyFn (applyFn point (ρ 5)) (ρ 4))) := fits.1.1.2
    simp only [point_apply] at d
    change Member (ρ 2) (applyFn (applyFn (ρ 3) (ρ 1)) (ρ 0))
    rw [← same, one]; exact d
  · intro i τ fits
    let n := (VLevel.param 1).eval vs
    have hA : τ 5 ∈ˢ univ n := fits.1.1.1.1.1.2
    have ha : τ 4 ∈ˢ τ 5 := fits.1.1.1.1.2
    have hb : τ 1 ∈ˢ τ 5 := fits.1.2
    have h : τ 0 ∈ˢ app (app (app ((eqValue _ [n]).leaf i) (τ 5)) (τ 4)) (τ 1) := fits.2
    rw [eq_leaf_apply _ i hA ha hb] at h
    have one := eq_pt_of_mem_truthVal h
    have same := of_mem_truthVal h
    have d : τ 2 ∈ˢ app (app (τ 3) (τ 4)) (app (app ((point (V := V)).leaf i) (τ 5)) (τ 4)) := fits.1.1.2
    have ptLeaf : (point (V := V)).leaf i = pt := by cases i <;> rfl
    simp only [ptLeaf, app_pt] at d
    change τ 2 ∈ˢ app (app (τ 3) (τ 1)) (τ 0)
    rw [← same, one]; exact d

theorem transport_value (C : Symbols (Value V)) {vs A a m d b h}
    (args : Arguments C vs (fun _ => sort 0) [A,a,m,d,b,h] eqRecH.type) :
    [A,a,m,d,b,h].foldl applyFn (eqRecValue C vs) = d := value_beta (h := eqRecH) (.var 2) args

theorem transport_leaf (C : Symbols (Value V)) {vs i A a m d b h}
    (args : LeafArguments C vs i (fun _ => univ 0) [A,a,m,d,b,h] eqRecH.type) :
    [A,a,m,d,b,h].foldl app ((eqRecValue C vs).leaf i) = d := value_leaf_beta (h := eqRecH) (.var 2) args

#print axioms eqRec_model
#print axioms transport_value
#print axioms transport_leaf

end
end Owe200.ForkSets.Primitives
