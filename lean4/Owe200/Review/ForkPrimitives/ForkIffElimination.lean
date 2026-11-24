import ForkTransport

namespace Owe200.ForkSets.Primitives

open Lean Lean4Lean ConLeche ConLeche.SetTheory ConLeche.SetModel Owe200.CoreModel Owe200.DeclarationBridge
universe u
variable {V : Type u} [SetTheory V]
noncomputable section

def iffRecEnv := insertH eqRecEnv iffRecH
def iffRecBody : OpenTerm V := .ap (.ap (.var 1) (.fixed point)) (.fixed point)
def iffRecValue (C : Symbols (Value V)) := value C iffRecH 5 iffRecBody
def withRecs (V : Type u) [SetTheory V] := replace (withEqRec V) iffRecH (iffRecValue (withEqRec V))
theorem recs_ordered : iffRecEnv.Ordered := addHeader_ordered (ci := iffRecH) eqRec_ordered rfl

set_option maxRecDepth 8192 in
theorem recs_model (V : Type u) [SetTheory V] : Satisfies operations (withRecs V) iffRecEnv := by
  apply install_term eqRec_ordered (eqRec_model V) (h := iffRecH) (by rfl)
  intro vs _
  constructor
  · intro ρ fits
    have hp : Member (ρ 4) (sort 0) := fits.1.1.1.1.2
    have hq : Member (ρ 3) (sort 0) := fits.1.1.1.2
    have h : Member (ρ 0) (applyFn (applyFn (iffValue _ []) (ρ 4)) (ρ 3)) := fits.2
    rw [iff_apply _ hp hq] at h
    have one := proof_point (prop_small _ _ _) h
    have same := iff_equal hp hq h
    have mp : Member point (arrow (ρ 4) (ρ 3)) := by rw [← same]; exact identity_implication hp
    have mpr : Member point (arrow (ρ 3) (ρ 4)) := by rw [← same]; exact identity_implication hp
    have d : Member (ρ 1) (operations.pi (arrow (ρ 4) (ρ 3)) fun f => operations.pi (arrow (ρ 3) (ρ 4))
      (fun g => applyFn (ρ 2) (applyFn (applyFn (applyFn (applyFn point (ρ 4)) (ρ 3)) f) g))) := fits.1.2
    simp only [point_apply] at d
    have first : Member (applyFn (ρ 1) point) (arrow (arrow (ρ 3) (ρ 4)) (applyFn (ρ 2) point)) :=
      apply_member (B := constant _) d mp
    change Member (applyFn (applyFn (ρ 1) point) point) (applyFn (ρ 2) (ρ 0))
    rw [one]; exact apply_member (B := constant _) first mpr
  · intro i τ fits
    have hp : τ 4 ∈ˢ univ 0 := fits.1.1.1.1.2
    have hq : τ 3 ∈ˢ univ 0 := fits.1.1.1.2
    have h : τ 0 ∈ˢ app (app ((iffValue _ []).leaf i) (τ 4)) (τ 3) := fits.2
    rw [iff_leaf_apply _ i hp hq] at h
    have one := eq_pt_of_mem_truthVal h
    have same := leaf_equal hp hq h
    have mp : pt ∈ˢ piV (τ 4) (fun _ => τ 3) := by rw [← same]; exact leaf_identity_implication hp
    have mpr : pt ∈ˢ piV (τ 3) (fun _ => τ 4) := by rw [← same]; exact leaf_identity_implication hp
    let k := (point (V := V)).leaf i
    have ptLeaf : k = pt := by cases i <;> rfl
    have d : τ 1 ∈ˢ piV (piV (τ 4) (fun _ => τ 3)) (fun f => piV (piV (τ 3) (fun _ => τ 4))
      (fun g => app (τ 2) (app (app (app (app k (τ 4)) (τ 3)) f) g))) := fits.1.2
    simp only [ptLeaf, app_pt] at d
    have first : app (τ 1) pt ∈ˢ piV (piV (τ 3) (fun _ => τ 4)) (fun _ => app (τ 2) pt) :=
      app_mem_piV (B := fun _ => piV (piV (τ 3) (fun _ => τ 4)) (fun _ => app (τ 2) pt)) d mp
    change app (app (τ 1) k) k ∈ˢ app (τ 2) (τ 0)
    rw [one, ptLeaf]; exact app_mem_piV (B := fun _ => app (τ 2) pt) first mpr

theorem iff_eliminate (C : Symbols (Value V)) {vs P Q m d h}
    (args : Arguments C vs (fun _ => sort 0) [P,Q,m,d,h] iffRecH.type) :
    [P,Q,m,d,h].foldl applyFn (iffRecValue C vs) = applyFn (applyFn d point) point :=
  value_beta (h := iffRecH) iffRecBody args

theorem iff_eliminate_leaf (C : Symbols (Value V)) {vs i P Q m d h}
    (args : LeafArguments C vs i (fun _ => univ 0) [P,Q,m,d,h] iffRecH.type) :
    [P,Q,m,d,h].foldl app ((iffRecValue C vs).leaf i) = app (app d pt) pt := by
  have direct := value_leaf_beta (h := iffRecH) iffRecBody args
  cases i <;> exact direct

#print axioms recs_model
#print axioms iff_eliminate

end
end Owe200.ForkSets.Primitives
