import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.ConjugateThetaPointDefs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
open ShtukaTheory.Abelian Matrix Complex
open CanonicalThetaHeight (cst)
open SiegelFamily (sym siegel pos classicalThetaSeries IsClassicalThetaFunction)
open scoped Real

namespace ThetaQuasiPeriodicity₂
variable {g : ℕ}

def bil (τ : sym g) : LinearMap.BilinForm ℂ (Fin g → ℂ) := Matrix.toBilin' (Matrix.of τ.1)

def fst (a : HomologyBasisIndex g → ℚ) (i : Fin g) : ℂ := a (.inl i)

def snd (a : HomologyBasisIndex g → ℚ) (i : Fin g) : ℂ := a (.inr i)

def toC (ν : Fin g → ℤ) (i : Fin g) : ℂ := ν i

theorem bil_apply (τ : sym g) (x y : Fin g → ℂ) : bil τ x y = ∑ i, ∑ j, x i * τ.1 i j * y j :=
  Matrix.toBilin'_apply _ _ _

theorem bil_comm (τ : sym g) (x y : Fin g → ℂ) : bil τ x y = bil τ y x := by
  rw [bil_apply, bil_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [τ.2 i j]
  ring

theorem fst_add (a b : HomologyBasisIndex g → ℚ) : fst (a + b) = fst a + fst b := by
  funext i
  simp [fst]

theorem snd_add (a b : HomologyBasisIndex g → ℚ) : snd (a + b) = snd a + snd b := by
  funext i
  simp [snd]

theorem toC_add (a b : Fin g → ℤ) : toC (a + b) = toC a + toC b := by
  funext i
  simp [toC]

theorem pos_apply (τ : sym g) (a : HomologyBasisIndex g → ℚ) (i : Fin g) : pos τ (toR a) i = ∑ j, τ.1 i j * fst a j + snd a i := by
  simp [pos, toR, fst, snd]

theorem pos_add (τ : sym g) (a b : HomologyBasisIndex g → ℚ) : pos τ (toR (a + b)) = pos τ (toR a) + pos τ (toR b) := by
  funext i
  simp only [pos_apply, fst_add, snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

theorem dot_pos (τ : sym g) (x : Fin g → ℂ) (a : HomologyBasisIndex g → ℚ) : x ⬝ᵥ pos τ (toR a) = bil τ x (fst a) + x ⬝ᵥ snd a := by
  simp only [dotProduct, pos_apply, bil_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem qd_eq_dotProduct (τ : sym g) (a : HomologyBasisIndex g → ℚ) : qd τ a = fst a ⬝ᵥ pos τ (toR a) := rfl

theorem symmetricThetaConstant_eq_tsum (τ : sym g) (a : HomologyBasisIndex g → ℚ) : SiegelHeight τ a = ∑' ν : Fin g → ℤ,
    exp (π * I * bil τ (toC ν + fst a) (toC ν + fst a) + 2 * π * I * ((toC ν + fst a) ⬝ᵥ snd a) - π * I * (fst a ⬝ᵥ snd a)) := by
  rw [SiegelHeight, cst, ← tsum_mul_right]
  refine tsum_congr fun ν => ?_
  rw [ex, ← exp_add]
  congr 1
  simp only [bil_apply, dotProduct, Pi.add_apply, toC, fst, snd]
  ring

theorem vth_eq_tsum_bil (τ : sym g) (z : Fin g → ℂ) :
    classicalThetaSeries 1 0 τ z = ∑' ν : Fin g → ℤ, exp (π * I * bil τ (toC ν) (toC ν) + 2 * π * I * (toC ν ⬝ᵥ z)) := by
  simp [classicalThetaSeries, bil_apply, dotProduct, toC]

theorem symmetricThetaConstant_eq_theta_value (τ : sym g) (a : HomologyBasisIndex g → ℚ) : SiegelHeight τ a = ex (qd τ a / 2) * classicalThetaSeries 1 0 τ (pos τ (toR a)) := by
  rw [symmetricThetaConstant_eq_tsum, vth_eq_tsum_bil, ← tsum_mul_left]
  refine tsum_congr fun ν => ?_
  rw [ex, ← exp_add, qd_eq_dotProduct, dot_pos, dot_pos]
  congr 1
  simp only [map_add, LinearMap.add_apply, add_dotProduct, bil_comm τ (fst a) (toC ν)]
  ring

theorem symmetricThetaConstant_add_int (τ : sym g) (b : HomologyBasisIndex g → ℚ) (n : HomologyBasisIndex g → ℤ) : SiegelHeight τ (b + fun i => (n i : ℚ)) =
    ex ((∑ i, ((b (.inl i) : ℂ) * n (.inr i) - n (.inl i) * b (.inr i) - n (.inl i) * n (.inr i))) / 2) * SiegelHeight τ b := by
  have h1 : fst (fun i => (n i : ℚ)) = toC fun i => n (.inl i) := by
    funext i
    simp [fst, toC]
  have h2 : snd (fun i => (n i : ℚ)) = toC fun i => n (.inr i) := by
    funext i
    simp [snd, toC]
  have h3 : (∑ i, ((b (.inl i) : ℂ) * n (.inr i) - n (.inl i) * b (.inr i) - n (.inl i) * n (.inr i))) =
      fst b ⬝ᵥ toC (fun i => n (.inr i)) - toC (fun i => n (.inl i)) ⬝ᵥ snd b -
        toC (fun i => n (.inl i)) ⬝ᵥ toC (fun i => n (.inr i)) := by
    simp only [dotProduct, fst, snd, toC, Finset.sum_sub_distrib]
  rw [symmetricThetaConstant_eq_tsum, symmetricThetaConstant_eq_tsum, fst_add, snd_add, h1, h2, h3, ← tsum_mul_left]
  generalize (fun i => n (.inl i)) = n₁
  generalize (fun i => n (.inr i)) = n₂
  refine Eq.trans (tsum_congr fun ν => ?_) ((Equiv.addRight n₁).tsum_eq _)
  rw [ex, ← exp_add]
  refine exp_eq_exp_iff_exists_int.2 ⟨(ν + n₁) ⬝ᵥ n₂, ?_⟩
  have h4 : (((ν + n₁) ⬝ᵥ n₂ : ℤ) : ℂ) = (toC ν + toC n₁) ⬝ᵥ toC n₂ := by simp [dotProduct, toC]
  rw [h4, Equiv.coe_addRight, toC_add, show toC ν + (fst b + toC n₁) = toC ν + toC n₁ + fst b by abel]
  simp only [add_dotProduct, dotProduct_add]
  ring

variable {d : ℕ} {s : Fin d → HomologyBasisIndex g → ℚ}

theorem sum_cast (hs : ∑ i, s i = 0) (k : HomologyBasisIndex g) : ∑ i, (s i k : ℂ) = 0 := by
  have h := congrFun hs k
  rw [Finset.sum_apply, Pi.zero_apply] at h
  rw [← Rat.cast_sum, h, Rat.cast_zero]

theorem sum_fst (hs : ∑ i, s i = 0) : ∑ i, fst (s i) = 0 := by
  funext k
  rw [Finset.sum_apply]
  exact sum_cast hs _

theorem sum_pos (τ : sym g) (hs : ∑ i, s i = 0) : ∑ i, pos τ (toR (s i)) = 0 := by
  funext k
  simp only [Finset.sum_apply, pos_apply, Finset.sum_add_distrib, fst, snd, sum_cast hs, Pi.zero_apply, add_zero]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_cast hs, mul_zero, Finset.sum_const_zero]

theorem sum_qd_add (τ : sym g) (hs : ∑ i, s i = 0) (a : HomologyBasisIndex g → ℚ) : ∑ i, qd τ (a + s i) = d * qd τ a + ∑ i, qd τ (s i) := by
  simp only [qd_eq_dotProduct, fst_add, pos_add, add_dotProduct, dotProduct_add, Finset.sum_add_distrib]
  rw [← sum_dotProduct Finset.univ fun i => fst (s i), ← dotProduct_sum (fst a) Finset.univ fun i => pos τ (toR (s i)),
    sum_fst hs, sum_pos τ hs]
  simp

theorem prod_ex (x : Fin d → ℂ) : ∏ i, ex (x i / 2) = ex ((∑ i, x i) / 2) := by
  simp only [ex, ← exp_sum, Finset.sum_div, Finset.mul_sum]

theorem prod_symmetricThetaConstant (τ : sym g) (hs : ∑ i, s i = 0) (a : HomologyBasisIndex g → ℚ) :
    ∏ i, SiegelHeight τ (a + s i) = ex (d * qd τ a / 2) * prodTh τ s (pos τ (toR a)) := by
  simp only [symmetricThetaConstant_eq_theta_value, prodTh, pos_add, Finset.prod_mul_distrib]
  rw [prod_ex fun i => qd τ (a + s i), prod_ex fun i => qd τ (s i), sum_qd_add τ hs, ← mul_assoc]
  congr 1
  rw [ex, ex, ex, ← exp_add]
  congr 1
  ring

theorem cl_prodTh {τ : sym g} (h : ∀ u, IsClassicalThetaFunction 1 τ u fun z => classicalThetaSeries 1 0 τ (z + u)) (hs : ∑ i, s i = 0) : IsClassicalThetaFunction d τ 0 (prodTh τ s) where
  diff := by
    have h1 : prodTh τ s = ∏ i, fun z => ex (qd τ (s i) / 2) * classicalThetaSeries 1 0 τ (z + pos τ (toR (s i))) := by
      funext z
      rw [Finset.prod_apply, prodTh]
    rw [h1]
    exact Finset.prod_induction _ (Differentiable ℂ) (fun _ _ ha hb => ha.mul hb) (differentiable_const 1)
      fun i _ => (h _).diff.const_mul _
  one j z := Finset.prod_congr rfl fun i _ => congrArg _ ((h _).one j z)
  tau j z := by
    have h1 : ∀ u, classicalThetaSeries 1 0 τ (z + τ.1 j + u) = _ := fun u => (h u).tau j z
    have h2 := congrFun (sum_pos τ hs) j
    rw [Finset.sum_apply, Pi.zero_apply] at h2
    simp only [prodTh, h1, Finset.prod_mul_distrib, ← exp_sum]
    rw [mul_left_comm]
    congr 2
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, h2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Pi.zero_apply, Nat.cast_one]
    ring

end ThetaQuasiPeriodicity₂
open ThetaQuasiPeriodicity₂

theorem lQuasi : SiegelFamily.StSeries → LQuasi := fun h g τ hτ =>
  ⟨symmetricThetaConstant_eq_theta_value τ, symmetricThetaConstant_add_int τ, fun _ _ hs => ⟨cl_prodTh (((h g).2.2 1 0 one_pos).2 τ hτ).2 hs, prod_symmetricThetaConstant τ hs⟩⟩

end AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
