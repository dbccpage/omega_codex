import Gln.GaussianModel.SteinbergRankThree.Adic.OperatorNorm

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms MulOpposite
open scoped ENNReal

variable {K : Lin} [Tensor K] [ValuedField K] {M : Type*} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] {ι : Type}

def column [Finite ι] (a : ι → Bop K) : K.Map Unit ι := (Lin.Map.ofMat (.pull (·, ()))).comp (.tuple fun i => Bop.val (a i))

def colSpan [Finite ι] (A : Submodule (Bop K)ᵐᵒᵖ (ι → Bop K)) : K.Sub ι := ⨆ a ∈ A, (column a).range

def opSpan (A : Submodule (Bop K)ᵐᵒᵖ (Bop K)) : K.Sub Unit := ⨆ a ∈ A, (Bop.val a).range

variable (K) in
@[simps] def combine [Fintype ι] (x : ι → M) : (ι → Bop K) →ₗ[(Bop K)ᵐᵒᵖ] M where
  toFun a := ∑ i, op (a i) • x i
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum, mul_smul]

@[irreducible] def dim (A : Submodule (Bop K)ᵐᵒᵖ M) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (x : Fin n → M) (_ : ∀ i, x i ∈ A), .ofReal (n - rk (colSpan (LinearMap.ker (combine K x))))

def realModuleDim₂ (A : Submodule (Bop K)ᵐᵒᵖ M) : ℝ := (dim A).toReal

def Almost (A B : Submodule (Bop K)ᵐᵒᵖ M) : Prop := dim (A.map B.mkQ) = 0

def Full (B : Submodule (Bop K)ᵐᵒᵖ M) : Prop := ∀ ⦃A⦄, Almost A B → A ≤ B

end SteinbergRankThree.Lam
