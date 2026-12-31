import Gln.GaussianModel.SteinbergRankThree.Adic.Defs
import Gln.GaussianModel.SteinbergRankThree.Adic.OperatorNorm

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms ValuedField Half Filter

variable [Datum] {σ : Scale} {ι κ : σ → Type} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

theorem exists_divisible_ordMap (R : Chart ι) (a : ∀ i, Matrix (ι i) (ι i) Cl) : ∃ t, Divisible t (ordMap K R a) := by
  unfold ordMap; split_ifs with h
  · obtain ⟨C, l⟩ := h.bounded
    obtain ⟨t, e⟩ := Bop.exists_rpow (Real.exp_pos C)
    refine ⟨t, AdicField.act_le R h (l.mono fun i l => ?_)⟩
    rwa [Real.rpow_mul (by simp), e, ← Real.exp_mul]
  · exact ⟨0, .zero⟩

variable (K) in
def ordOp (R : Chart ι) (a : ∀ i, Matrix (ι i) (ι i) Cl) : Bop K := .mk _ (exists_divisible_ordMap R a)

@[simp] theorem val_ordOp (R : Chart ι) (a) : Bop.val (ordOp K R a) = ordMap K R a := rfl

end SteinbergRankThree
