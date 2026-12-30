import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open Matrix

theorem stSpan : StSpan := by
  intro k _ _ N S w hw
  classical
  let b := Module.Basis.ofVectorSpace ℚ k
  let T := (Finset.univ : Finset (Fin N × Fin N)).biUnion fun p => (b.repr (w p.1 p.2)).support
  have e : w = ∑ t ∈ T, b t • rat k (w.map (b.coord t)) := by
    ext i j
    have h := b.linearCombination_repr (w i j)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (s := T)
      (Finset.subset_biUnion_of_mem (fun p : Fin N × Fin N => (b.repr (w p.1 p.2)).support) (Finset.mem_univ (i, j)))
      (fun t a => a • b t)
      (fun _ _ => zero_smul _ _)] at h
    rw [Matrix.sum_apply]
    refine h.symm.trans (Finset.sum_congr rfl fun t _ => ?_)
    simp [Rat.smul_def, mul_comm]
  rw [e]
  refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun d hd => ?_, rfl⟩)
  ext i j
  have h := congrArg (b.coord t) (congrFun (congrFun (hw d hd).eq i) j)
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, mul_comm (w _ _), ← Rat.smul_def, map_smul, smul_eq_mul] at h
  simp only [Matrix.mul_apply, Matrix.map_apply]
  rw [← h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end AbelianMotives.ClassicalResults₂.HalfTwist₂
