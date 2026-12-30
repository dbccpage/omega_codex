import Gln.GaussianModel.Ramanujan.Automorphic.Lattice.Eigenform
import Gln.GaussianModel.Ramanujan.Primitive.LatticeCount

namespace RamanujanBound

open Finset

variable {n i j : ℕ} {α : Fin n → ℂ}

@[simp] theorem esym_zero (α : Fin n → ℂ) : esym α 0 = 1 := by simp [esym]

theorem esym_top (α : Fin n → ℂ) : esym α n = ∏ i, α i := by
  have := powersetCard_self (univ : Finset (Fin n))
  simp_all [esym]

theorem esym_of_lt (α : Fin n → ℂ) (h : n < j) : esym α j = 0 := by rw [esym, powersetCard_eq_empty.2 (by simpa), sum_empty]

theorem esym_smul (c : ℂ) (α : Fin n → ℂ) (j : ℕ) : esym (c • α) j = c ^ j * esym α j := by
  rw [esym, esym, mul_sum]
  exact sum_congr rfl fun s m => by simp [prod_mul_distrib, (mem_powersetCard.1 m).2]

theorem esym_compl (ne : ∀ i, α i ≠ 0) (h : i + j = n) : esym α j = (∏ i, α i) * esym α⁻¹ i := by
  rw [esym, esym, mul_sum]
  refine sum_equiv compl_involutive.toPerm (fun s => ?_) fun s _ => ?_
  · have := card_finset_fin_le s
    simp [card_compl]; omega
  · simp [← prod_mul_prod_compl s α, prod_ne_zero_iff.2 fun i _ => ne i]

theorem IsGeneric.ne_zero {q : ℕ} (h : IsGeneric q α) (i) : α i ≠ 0 := fun e => h i i (by simp [e])

namespace Lat

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
  [Finite (IsLocalRing.ResidueField O)] {V : Type*} [AddCommGroup V] [Module ℂ V] {f : Lat O K n → V}

theorem sum_down_up {M : Type*} [AddCommMonoid M] (f : Lat O K n → M) (a b : ℕ) (A : Lat O K n) :
    ∑ C ∈ down b A, ∑ B ∈ up a C, f B = ∑ B ∈ between (A.scale 1) (A.scale (-1)) (A.level - b + a),
      #(between ((A ⊔ B).scale 1) (A ⊓ B) (A.level - b)) • f B := by
  simp only [← sum_const]
  refine sum_comm' fun C B => ?_
  simp only [mem_down, mem_up, mem_between, scale_sup, sup_le_iff, le_inf_iff, ← scale_le_iff]
  grind

namespace IsEigen

theorem scale_neg_one (h : IsEigen α f) (A : Lat O K n) : f (A.scale (-1)) = (∏ i, α i) • f A := by
  simpa [heckeValue, esym_top] using h n A

theorem scale_zpow (h : IsEigen α f) (a : ℤ) (A : Lat O K n) : f (A.scale a) = (∏ i, α i) ^ (-a) • f A := by
  obtain rfl | ne := eq_or_ne f 0
  · simp
  have ne : ∏ i, α i ≠ 0 := prod_ne_zero_iff.2 fun i _ => h.ne_zero ne i
  have step (a : ℤ) : f (A.scale (a - 1)) = (∏ i, α i) ^ (-(a - 1)) • f A ↔ f (A.scale a) = (∏ i, α i) ^ (-a) • f A := by
    rw [neg_sub, sub_eq_add_neg, sub_eq_add_neg, ← scale_scale, h.scale_neg_one, zpow_one_add₀ ne, mul_smul, smul_right_inj ne]
  induction a with
  | zero => simp
  | succ a ih => exact (step _).1 (by rwa [add_sub_cancel_right])
  | pred a ih => exact (step _).2 ih

theorem down (h : IsEigen α f) (j : ℕ) (A : Lat O K n) : ∑ B ∈ down j A, f B = heckeValue (residues O) α⁻¹ j • f A := by
  obtain rfl | ne := eq_or_ne f 0
  · simp
  exact (isEigen_iff_down (h.ne_zero ne)).1 h j A

theorem down_up (h : IsEigen α f) (a b : ℕ) (A : Lat O K n) :
    ∑ B ∈ between (A.scale 1) (A.scale (-1)) (A.level - b + a), #(between ((A ⊔ B).scale 1) (A ⊓ B) (A.level - b)) • f B =
      (heckeValue (residues O) α a * heckeValue (residues O) α⁻¹ b) • f A := by
  rw [← sum_down_up]; simp only [h _, ← smul_sum, h.down, mul_smul]

end IsEigen

end Lat

end RamanujanBound
