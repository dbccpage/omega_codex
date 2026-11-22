import ForkBiconditional

namespace Owe200.ForkSets.Primitives

open Lean Lean4Lean ConLeche ConLeche.SetTheory ConLeche.SetModel Owe200.CoreModel Owe200.DeclarationBridge
universe u

def extEnv := insertH introEnv extH
noncomputable def withExt (V : Type u) [SetTheory V] := replace (withIntro V) extH (fun _ => point)
theorem ext_ordered : extEnv.Ordered := addHeader_ordered (ci := extH) intro_ordered rfl

/-- The actual axiom header is realized, including equality of the two
    small proposition codes as elements of the data type Prop. -/
theorem propext_model (V : Type u) [SetTheory V] : Satisfies operations (withExt V) extEnv := by
  apply install_value intro_ordered (intro_model V) (h := extH) (by rfl)
  intro vs _
  suffices h : PointAt (withIntro V) vs [] extH.type from h.root _ trivial
  iterate 3 apply checked_forall intro_ordered (intro_model V) 0 rfl rfl
  constructor
  · intro ρ h
    have hp : Member (ρ 2) (sort 0) := h.1.1.2
    have hq : Member (ρ 1) (sort 0) := h.1.2
    have e : Member (ρ 0) (applyFn (applyFn (iffValue _ []) (ρ 2)) (ρ 1)) := h.2
    rw [iff_apply _ hp hq] at e
    change Member point (applyFn (applyFn (applyFn (eqValue _ [1]) (sort 0)) (ρ 2)) (ρ 1))
    rw [eq_apply _ (sort_member 0) hp hq]
    exact (identity_forced _ _).mpr (iff_equal hp hq e)
  · intro i τ h
    have hp : τ 2 ∈ˢ univ 0 := h.1.1.2
    have hq : τ 1 ∈ˢ univ 0 := h.1.2
    have e : τ 0 ∈ˢ app (app ((iffValue _ []).leaf i) (τ 2)) (τ 1) := h.2
    rw [iff_leaf_apply _ i hp hq] at e
    change pt ∈ˢ app (app (app ((eqValue _ [1]).leaf i) (univ 0)) (τ 2)) (τ 1)
    rw [eq_leaf_apply _ i (univ_mem_univ 0) hp hq]
    exact pt_mem_truthVal (leaf_equal hp hq e)

#print axioms ext_ordered
#print axioms propext_model

end Owe200.ForkSets.Primitives
