import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Roof.Subquotients.Petridis

noncomputable section
namespace FormsAsCovers.Rate.Seed
open GaussianFoundations.Laurent QuaternionForms Finset

variable {K V : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] {I n : ℕ}

section
variable [Algebra ℚ K]

theorem mem_of_zsmul {W : Sub K V} {z : ℤ} {v : V} (n : z ≠ 0) (h : z • v ∈ W) : v ∈ W := by
  rw [← Int.cast_smul_eq_zsmul Kᵐᵒᵖ, ← map_intCast (algebraMap ℚ Kᵐᵒᵖ)] at h
  exact (W.smul_mem_iff_of_isUnit ((Int.cast_ne_zero.2 n).isUnit.map _)).1 h

theorem map_nsmul_eq (f : Module.End Kᵐᵒᵖ V) (X : Sub K V) (h : n ≠ 0) : X.map (n • f) = X.map f :=
  le_antisymm (Submodule.map_le_iff_le_comap.2 fun v m => ⟨_, nsmul_mem m n, map_nsmul ..⟩)
    (Submodule.map_le_iff_le_comap.2 fun v m => mem_of_zsmul (W := X.map (n • f)) (Int.natCast_ne_zero.2 h) ⟨v, m, (natCast_zsmul (f v) n).symm⟩)

open Polynomial in
theorem mem_of_powers {W : Sub K V} {v : Fin I → V} (h : ∀ n < I, ∑ i : Fin I, (2 ^ i.1) ^ n • v i ∈ W) (i) : v i ∈ W := by
  obtain ⟨P, deg, root⟩ : ∃ P : ℤ[X], P.natDegree < I ∧ ∀ j : Fin I, P.eval (2 ^ j.1) = 0 ↔ j ≠ i :=
    ⟨∏ j ∈ univ.erase i, (X - C (2 ^ j.1)), by rw [natDegree_finsetProd_X_sub_C_eq_card]; simpa using i.pos, by simp [eval_prod, prod_eq_zero_iff, sub_eq_zero, Fin.val_inj]⟩
  refine mem_of_zsmul (mt (root i).1 (by simp)) ?_
  rw [← Fintype.sum_eq_single (f := fun j : Fin I => P.eval (2 ^ j.1) • v j) i fun j n => by rw [(root j).2 n, zero_smul]]
  simp only [eval_eq_sum_range' deg, sum_smul, mul_smul]
  rw [sum_comm]
  exact sum_mem fun n m => by rw [← Finset.smul_sum]; exact zsmul_mem (mod_cast h n (mem_range.1 m)) _

end

end FormsAsCovers.Rate.Seed
