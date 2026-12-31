import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.ThetaSeriesConvergence
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.OsgoodLemma

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open ShtukaTheory.Abelian Matrix Complex
open SiegelFamily (sym siegel classicalThetaSeries pos)
open SiegelFamily.ThetaSeriesConvergence (expo vth_eq_tsum₂ summable_norm)
open scoped Real

namespace HtQuasi
variable {g : ℕ}

theorem quadratic_add_exponent (d : ℕ) (x y : Fin g → ℝ) (τ : sym g) (a : HomologyBasisIndex g → ℝ) (hy : ∀ i, y i = x i + a (.inl i)) :
    π * I * d * quad τ a + expo d x τ (pos τ a) =
      expo d y τ (fun i => a (.inr i)) - π * I * d * ∑ i, (a (.inl i) : ℂ) * a (.inr i) := by
  have h1 : ∑ i, ∑ j, (a (.inl i) : ℂ) * τ.1 i j * x j = ∑ i, ∑ j, (x i : ℂ) * τ.1 i j * a (.inl j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [τ.2 j i]; ring
  have h2 (u : Fin g → ℝ) : ∑ i, (u i : ℂ) * pos τ a i =
      ∑ i, ∑ j, (u i : ℂ) * τ.1 i j * a (.inl j) + ∑ i, (u i : ℂ) * a (.inr i) := by
    simp only [pos, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have h3 := h2 fun i => a (.inl i)
  rw [expo, expo, quad, h2 x, h3]
  simp only [hy, ofReal_add, add_mul, mul_add, Finset.sum_add_distrib, h1]
  ring

theorem th_eq (τ : sym g) (a : HomologyBasisIndex g → ℝ) : th τ a = ∑' ν : Fin g → ℤ,
    exp (expo 1 (fun i => ν i + a (.inl i)) τ (fun i => a (.inr i)) - π * I * ∑ i, (a (.inl i) : ℂ) * a (.inr i)) := by
  rw [th, vth_eq_tsum₂, ← tsum_mul_left]
  refine tsum_congr fun ν => ?_
  rw [← exp_add]
  simpa using congrArg exp (quadratic_add_exponent 1 (fun i => ν i) _ τ a fun _ => rfl)

theorem P_eq (τ : sym g) (a : HomologyBasisIndex g → ℝ) (c : Fin g → Fin 4) : P τ a c = ∑' ν : Fin g → ℤ,
    exp (expo 4 (fun i => ν i + ((c i : ℕ) : ℝ) / 4 + a (.inl i)) τ (fun i => a (.inr i)) -
      π * I * 4 * ∑ i, (a (.inl i) : ℂ) * a (.inr i)) := by
  rw [P, vth_eq_tsum₂, ← tsum_mul_left]
  refine tsum_congr fun ν => ?_
  rw [← exp_add]
  refine congrArg exp (Eq.trans ?_ (quadratic_add_exponent 4 (fun i => ν i + ((c i : ℕ) : ℝ) / 4) _ τ a fun _ => rfl))
  simp only [Nat.cast_ofNat]
  ring

theorem differentiable_pos (a : HomologyBasisIndex g → ℝ) : Differentiable ℂ fun τ : sym g => pos τ a := by
  have h : Differentiable ℂ fun τ : sym g => τ.1 := (sym g).subtypeL.differentiable
  refine differentiable_pi.2 fun i => ?_
  exact (Differentiable.fun_sum fun j _ => (differentiable_pi.1 (differentiable_pi.1 h i) j).mul_const _).add_const _

end HtQuasi
open HtQuasi

theorem stQuasi : StQuasi := by
  refine fun g a => ⟨SiegelFamily.ThetaSeriesConvergence.osgood AppellHumbert₂.osgood SiegelFamily.ThetaSeriesConvergence.isOpen_siegel fun τ hτ =>
    DifferentiableAt.differentiableWithinAt ?_, fun τ _ n => ?_⟩
  · have h := differentiable_pos a
    refine DifferentiableAt.mul ?_ ((SiegelFamily.ThetaSeriesConvergence.differentiableAt_thetaSeries one_pos _ (p := (τ, pos τ a)) hτ).comp τ
      (f := fun τ => (τ, pos τ a)) (differentiableAt_id.prodMk (h τ)))
    simp only [quad]
    fun_prop
  · rw [th_eq, th_eq, ← tsum_mul_left, ← (Equiv.addRight fun i => n (.inl i)).tsum_eq fun ν => exp _ * exp _]
    refine tsum_congr fun ν => ?_
    rw [← exp_add]
    refine exp_eq_exp_iff_exists_int.2 ⟨∑ i, ν i * n (.inr i), ?_⟩
    have h1 : (fun i => (ν i : ℝ) + (a + fun i => (n i : ℝ)) (.inl i)) =
        fun i => ((Equiv.addRight (fun i => n (.inl i)) ν i : ℤ) : ℝ) + a (.inl i) := by
      funext i
      simp only [Equiv.coe_addRight, Pi.add_apply]
      push_cast
      ring
    rw [h1, expo, expo]
    have h2 : ∀ A B C D E F G : ℂ, B - C = D + E - F + G → A + B - C = D + (A + E - F) + G :=
      fun A B C D E F G h => by linear_combination h
    refine h2 _ _ _ _ _ _ _ ?_
    simp only [Equiv.coe_addRight, Pi.add_apply]
    push_cast
    simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring

end AbelianMotives.ClassicalResults₂.HalfTwist₂
