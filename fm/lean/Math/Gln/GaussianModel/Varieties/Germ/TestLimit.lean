import Gln.GaussianModel.Varieties.Germ.Basic
import Gln.GaussianModel.Varieties.MarkedSpace.Divisor

namespace GaussianVarieties.Germs
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Problem

variable {S : Blocks} {F R α : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α] (γ : Germs F R) {V W : Problem S F α}

@[simp] theorem dim_union_ker_one [DecidableEq α] (a) : γ.dim (W ∪ .ker (1 : Matrix α α F)) a = 0 := by
  refine le_antisymm ((γ.dim_anti Set.subset_union_right).trans (le_of_tendsto' (γ.tendsto_dim (fun _ => .zero) _ (fun b a _ => if a = b then 1 else 0)
    (fun b a => show toUltraPower Qbar R γ.filter (if a = b then 1 else 0) = γ.emb (if a = b then 1 else 0) by split <;> simp) a) fun i => ?_)) γ.dim_nonneg
  rw [scaled, size, (Submodule.eq_bot_iff (sol ..)).2 fun x m => funext fun b => ?_]; · simp
  simpa [Blocks.Mark.map_zero (S.units_pos (γ.pos i)), Matrix.one_apply, TensorProduct.ite_tmul, ← Algebra.TensorProduct.one_def] using (mem_sol.1 m).2 _ ⟨b, rfl⟩

namespace IsTest
variable {γ} {μ : ∀ ⦃α : Type⦄ [Fintype α], Problem S F α → ℝ} {grid C} (t : γ.IsTest μ grid C)
include t

theorem abs_sub_le (f : W.Finite) (h : V ⊆ W) : |μ W - μ V| ≤ C * ∑ a ∈ grid, (γ.defect W a + γ.defect V a + (γ.dim V a - γ.dim W a)) := by
  classical
  have z := t.bounded (W := W ∪ .ker (1 : Matrix α α F)) (f.union (Set.finite_range _))
  have d (a) : γ.defect (W ∪ .ker (1 : Matrix α α F)) a = 0 := (γ.defect_le.trans (by simp)).antisymm γ.defect_nonneg
  have e : W ∪ V.comap (1 : Matrix α α F) = W := Set.union_eq_left.2 (Set.image_subset_iff.2 fun ⟨_, _⟩ m => by simpa using h m)
  simp only [dim_union_ker_one, Finset.sum_const_zero, mul_zero, abs_nonpos_iff] at z
  refine le_of_eq_of_le (by rw [z, sub_zero]) ((t.additive 1 f (f.subset h)).trans_eq (congrArg _ (Finset.sum_congr rfl fun a _ => ?_)))
  rw [gap, d, e, dim_union_ker_one]; ring

theorem tendsto (h : ∀ a ∈ grid, γ.defect W a = 0) : Tendsto (fun s => μ (W.part s)) atTop (𝓝 (limUnder atTop fun s => μ (W.part s))) := by
  classical
  refine (cauchySeq_of_le_tendsto_0' (fun s => |C| * ∑ a ∈ grid, (2 * γ.defect (W.part s) a +
    ∑ T : Finset (Fin (S.width + 1)), (γ.dim (W.part s) (a · + T.card) - γ.dim W (a · + T.card)) + (γ.dim (W.part s) a - γ.dim W a)))
    (fun s s' l => ?_) ?_).tendsto_limUnder
  · refine (dist_comm ..).trans_le ((t.abs_sub_le (W.part_finite s') (W.part_mono l)).trans (mul_le_mul (le_abs_self C) (Finset.sum_le_sum fun a _ => ?_)
      (Finset.sum_nonneg fun a _ => add_nonneg (add_nonneg γ.defect_nonneg γ.defect_nonneg) (sub_nonneg.2 (γ.dim_anti (W.part_mono l)))) (abs_nonneg C)))
    have := (abs_le.1 ((γ.abs_defect_sub (a := a) (W.part_mono l)).trans (Finset.sum_le_sum fun _ _ => sub_le_sub_left (γ.dim_anti (W.part_subset s')) _))).1
    linarith [γ.dim_anti (a := a) (W.part_subset s')]
  · have z (a) := tendsto_sub_nhds_zero_iff.2 (γ.tendsto_dim_part W a)
    convert (tendsto_finsetSum grid fun a m => (((h a m ▸ γ.tendsto_defect_part W a).const_mul 2).add
      (tendsto_finsetSum .univ fun (T : Finset (Fin (S.width + 1))) _ => z (a · + T.card))).add (z a)).const_mul |C| using 2
    simp

end IsTest
end GaussianVarieties.Germs
