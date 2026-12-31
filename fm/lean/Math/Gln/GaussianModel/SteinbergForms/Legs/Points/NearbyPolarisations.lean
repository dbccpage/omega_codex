import Gln.GaussianModel.SteinbergForms.Theta.Torus.Main
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Complex.Main

noncomputable section
namespace SteinbergForms.CM
open GaussianFoundations Maass Abelian Theta Lin.Sub
open Fintype (card)
open scoped ComplexOrder

variable {V ι α : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Nonempty ι] [Fintype α] {A : Torus V ι} [A.Algebraic]
  {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) [HasAdic W] (γ : Qbar →+* Qbar) {y z : Polarised A} {c w : ℝ}

theorem below_of_near (o : 1 ≤ c) (lat : y.Λ = z.Λ) (frame : y.frame = z.frame) (size : y.size = z.size) (pol : (c • z.pol - y.pol).PosSemidef)
    (wt : ∀ i, y.weight i ≤ c * z.weight i) (h : 0 < w) (a : α → V) (ν : α → ℝ) :
    ((y.family W γ w).comap fun k => (a k, ν k)).Below ((z.family W γ w).comap fun k => (a k, ν k))
      (1 - 1 / c ^ card ι / c ^ card ι + (1 - 1 / c ^ card ι) + ∑ k, |(ν k - ν k / c) * ν k ^ (card ι - 1) / (w ^ card ι * z.size)|) := by
  have p : 0 < c := by positivity
  have := z.lattice
  have v : 0 < A.vol z.Λ z.pol := Torus.vol_pos z.posDef
  have one := Polarised.below_of_le W γ h (mul_pos h p) lat (by simpa only [smul_sub, smul_smul] using pol.smul h.le) a (ν := ν) (ν' := (ν · / c))
    fun k n _ f m => z.mem_ideal.2 fun d l => frame ▸ y.mem_ideal.1 m d <| by
      rw [div_mul_eq_mul_div, lt_div_iff₀' p] at l
      refine lt_of_le_of_lt ?_ l
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
      exact Finset.sum_le_sum fun i _ => nsmul_le_nsmul_right (wt i) _
  have two := Polarised.below_of_ge W γ (y := z) (y' := z) h (mul_pos h p) rfl
    (sub_smul (w * c) w z.pol ▸ z.posDef.posSemidef.smul (by nlinarith)) a (ν := (ν · / c)) (ν' := (ν · / c)) fun _ _ _ => le_rfl
  refine ((one.mono (sub_le_sub_left ?_ _)).trans (two.mono (sub_le_sub_left (le_of_eq ?_) _))).trans ((Config.below_sum _ _ _).mono (Finset.sum_le_sum fun k _ => ?_))
  · have : A.vol z.Λ z.pol ≤ A.vol y.Λ y.pol * c ^ card ι := le_of_mul_le_mul_right (size.ge.trans <| by
      rw [mul_assoc, ← Finset.card_univ, Finset.pow_card_mul_prod, Polarised.size]
      have := y.lattice
      gcongr with i _ i
      exacts [(Torus.vol_pos y.posDef).le, fun i _ => (y.weight_pos i).le, wt _]) (Finset.prod_pos fun i _ => z.weight_pos i)
    rw [Torus.vol_smul, Torus.vol_smul, mul_pow]
    rw [lat] at this ⊢
    field_simp
    linarith
  · rw [Torus.vol_smul, Torus.vol_smul, mul_pow]; field_simp
  obtain l | l := le_total (ν k) 0
  · rw [z.ker_of_nonpos W γ w _ l, excess_eq_zero₂.2 le_top]; exact abs_nonneg _
  · exact (z.excess_ker_le W γ h _ (by positivity) (div_le_self l o)).trans (le_abs_self _)

end SteinbergForms.CM
