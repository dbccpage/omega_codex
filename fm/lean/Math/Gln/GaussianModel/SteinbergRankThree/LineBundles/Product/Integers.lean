import Gln.GaussianModel.SteinbergRankThree.Adic.OperatorNorm

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms ValuedField MulOpposite
open scoped ENNReal

variable [Datum] {K : Lin} [Tensor K] [ValuedField K]

variable (K) in
def UnitBallSubring₆ : Subring (Bop K)ᵐᵒᵖ where
  carrier := {a | ‖a.unop‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' {a b} h k := (IsUltrametricDist.norm_add_le_max a.unop b.unop).trans (max_le h k)
  mul_mem' {a b} h k := (norm_mul_le b.unop a.unop).trans ((mul_le_of_le_one_right (norm_nonneg _) h).trans k)

theorem mem_unitBallSubring_iff {a : (Bop K)ᵐᵒᵖ} : a ∈ UnitBallSubring₆ K ↔ ‖a.unop‖ ≤ 1 := .rfl

def openSpan (a : Bop K) : Submodule (UnitBallSubring₆ K) (Bop K) where
  carrier := {x | ∃ c, ‖c‖ < 1 ∧ a * c = x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨c, h, rfl⟩ ⟨d, k, rfl⟩
    exact ⟨c + d, (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt h k), mul_add ..⟩
  smul_mem' := by
    rintro d _ ⟨c, h, rfl⟩
    exact ⟨c * d.1.unop, (norm_mul_le ..).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) d.2).trans_lt h), (mul_assoc ..).symm⟩

theorem mem_openSpan {a x : Bop K} : x ∈ openSpan a ↔ ∃ c, ‖c‖ < 1 ∧ a * c = x := .rfl

end SteinbergRankThree.Bundles
