import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.ThetaNullValues
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.ThetaSeriesConvergence
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.ThetaBasis
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.PeriodMatrix
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.ParameterExistence

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
open ShtukaTheory.Abelian Matrix Complex
open AppellHumbert₂ (E Period lat Theta Principal)
open SiegelFamily (sym siegel classicalThetaSeries pos Std chg)
open SiegelFamily.TorusParameterExistence (factor factor_diff factor_ne fac_factor)
open scoped Real
open LatticeAveraging Null

namespace Series
variable {g : ℕ}

def th (τ : sym g) (a : HomologyBasisIndex g → ℝ) (z : Fin g → ℂ) : ℂ := ∑' ν : Fin g → ℤ,
  exp (π * I * ∑ i, ∑ j, ((ν i : ℂ) + a (.inl i)) * τ.1 i j * ((ν j : ℂ) + a (.inl j)) +
    2 * π * I * ∑ i, ((ν i : ℂ) + a (.inl i)) * (z i + a (.inr i)))

theorem vth_eq_tsum (τ : sym g) (z : Fin g → ℂ) : classicalThetaSeries 1 0 τ z = ∑' ν : Fin g → ℤ,
    exp (π * I * ∑ i, ∑ j, (ν i : ℂ) * τ.1 i j * ν j + 2 * π * I * ∑ i, (ν i : ℂ) * z i) := by
  simp [classicalThetaSeries]

theorem th_rat (τ : sym g) (a : HomologyBasisIndex g → ℚ) : th τ (fun i => a i) 0 = cst τ a := by
  simp [th, cst]

theorem th_int (τ : sym g) (a : HomologyBasisIndex g → ℤ) (z : Fin g → ℂ) : th τ (fun i => a i) z = classicalThetaSeries 1 0 τ z := by
  rw [vth_eq_tsum, th, ← (Equiv.addRight fun i => a (.inl i)).tsum_eq fun ν : Fin g → ℤ =>
    exp (π * I * ∑ i, ∑ j, (ν i : ℂ) * τ.1 i j * ν j + 2 * π * I * ∑ i, (ν i : ℂ) * z i)]
  refine tsum_congr fun ν => exp_eq_exp_iff_exists_int.2 ⟨∑ i, (ν i + a (.inl i)) * a (.inr i), ?_⟩
  simp only [Equiv.coe_addRight, Pi.add_apply, mul_add _ (z _), Finset.sum_add_distrib]
  push_cast
  ring

theorem th_eq (τ : sym g) (a : HomologyBasisIndex g → ℝ) (z : Fin g → ℂ) :
    exp (π * I * ∑ i, pos τ a i * a (.inl i) + 2 * π * I * ∑ i, z i * a (.inl i)) * classicalThetaSeries 1 0 τ (z + pos τ a) =
      ee (-∑ i, a (.inl i) * a (.inr i)) * th τ a z := by
  rw [vth_eq_tsum, th, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun ν => ?_
  rw [ee, ← exp_add, ← exp_add]
  congr 1
  have h1 : ∑ i, ∑ j, (a (.inl i) : ℂ) * τ.1 i j * ν j = ∑ i, ∑ j, (ν i : ℂ) * τ.1 i j * a (.inl j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [τ.2 i j]; ring
  have h2 : ∀ x : Fin g → ℂ, ∑ i, x i * pos τ a i = ∑ i, ∑ j, x i * τ.1 i j * a (.inl j) + ∑ i, x i * a (.inr i) := fun x => by
    simp only [pos, mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
  simp only [mul_comm (pos τ a _), mul_comm (z _), Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib, h1, h2]
  push_cast
  ring

def can (τ : sym g) (L : (Fin g → ℂ) ≃L[ℂ] E g) (w : E g) : ℂ := classicalThetaSeries 1 0 τ (L.symm w) / factor L 1 0 (L.symm w)

variable {τ : sym g} {L : (Fin g → ℂ) ≃L[ℂ] E g} (hS : Std fun a => L (pos τ a))
include hS

theorem mem_siegel : τ ∈ siegel g := fun a ha => SiegelFamily.SymplecticPeriodMatrix.pos_of_std (L := (L : (Fin g → ℂ) →L[ℂ] E g)) (τ := τ.1) hS a ha

theorem can_diff : Differentiable ℂ (can τ L) := by
  have h : Differentiable ℂ (classicalThetaSeries 1 0 τ) := fun z =>
    (SiegelFamily.ThetaSeriesConvergence.differentiableAt_thetaSeries one_pos 0 (p := (τ, z)) (mem_siegel hS)).comp z (f := fun z => (τ, z)) (by fun_prop)
  have h1 : can τ L = fun w => classicalThetaSeries 1 0 τ (L.symm w) * (factor L 1 0 (L.symm w))⁻¹ := funext fun w => div_eq_mul_inv _ _
  rw [h1]
  exact (h.comp L.symm.differentiable).mul (((factor_diff L 1 0).comp L.symm.differentiable).inv fun w => factor_ne _ _ _ _)

theorem can_ne : can τ L ≠ 0 := fun h => by
  refine (SiegelFamily.ThetaSeriesBasis.indep one_pos (mem_siegel hS) 0).ne_zero 0 (funext fun z => ?_)
  have h1 := congrFun h (L z)
  rw [can, L.symm_apply_apply] at h1
  simpa using (div_eq_zero_iff.1 h1).resolve_right (factor_ne _ _ _ _)

theorem sh_can (a : HomologyBasisIndex g → ℝ) (z : Fin g → ℂ) :
    sh 1 (L (pos τ a)) (can τ L) (L z) = ee (-∑ i, a (.inl i) * a (.inr i)) * (th τ a z / factor L 1 0 z) := by
  change (AppellHumbert₂.fac _ _ _)⁻¹ * can τ L _ = _
  rw [← map_add, can, L.symm_apply_apply, inv_mul_eq_div, div_div, mul_comm (factor _ _ _ _), fac_factor hS, ← mul_div_assoc,
    ← th_eq, ← div_div, div_eq_inv_mul (classicalThetaSeries _ _ _ _), ← exp_neg]
  congr 3
  simp only [Pi.zero_apply, ofReal_zero, zero_mul, Finset.sum_const_zero]
  push_cast
  ring

end Series
open Series

theorem lSeries (hHt : LHt) (hN : OrderFourThetaNullHeightBound) : LSeries := by
  intro g Ω T τ b hΩ hT ⟨hS, L, hL⟩ hb
  rw [funext hL] at hS
  obtain ⟨T', hT'⟩ := hT.exists_right_inv
  have h1 : ∀ n : HomologyBasisIndex g → ℤ, lat Ω n = L (pos τ fun i => (T' *ᵥ n) i) := fun n => by
    rw [← hL, chg, lat]
    congr 1
    funext i
    have h := congrFun (show n = T *ᵥ (T' *ᵥ n) by rw [mulVec_mulVec, hT', one_mulVec]) i
    generalize T' *ᵥ n = m at h
    rw [h]
    simp [mulVec, dotProduct]
  let χ : (HomologyBasisIndex g → ℤ) → ℂ := fun n => ee (-∑ i, ((T' *ᵥ n) (.inl i) : ℝ) * (T' *ᵥ n) (.inr i))
  have hχ : ∀ n, χ n ^ 2 = 1 := fun n => by
    rw [realExpChar_pow, ← ee_two_mul_eq_one (-∑ i, (T' *ᵥ n) (.inl i) * (T' *ᵥ n) (.inr i))]
    push_cast
    rfl
  have h : Theta Ω 1 χ (can τ L) := theta_one.2 (theta_iff.2 ⟨can_diff hS, fun n => funext fun w => by
    obtain ⟨z, rfl⟩ := L.surjective w
    rw [h1, sh_can hS, th_int, Pi.smul_apply, smul_eq_mul, can, L.symm_apply_apply]⟩)
  refine hN g Ω χ _ b hΩ hχ (can_ne hS) h ((hHt _ _ _ _ hb).2.2.1 (factor L 1 0 0)⁻¹ _ fun a => ?_)
  obtain ⟨t, s, hs⟩ := exists_rem four_pos (T' *ᵥ fun i => ((a i : ℕ) : ℤ))
  obtain ⟨ζ, hζ, hζ'⟩ := val_add_int hΩ ⟨2, two_pos, hχ⟩ h (T *ᵥ t) fun i => ∑ j, T i j * (((s j : ℕ) : ℚ) / 4)
  have h2 : (fun i => ((a i : ℕ) : ℚ) / 4) = (fun i => ((T *ᵥ t) i : ℚ)) + fun i => ∑ j, T i j * (((s j : ℕ) : ℚ) / 4) := by
    funext i
    have h := congrFun (show (fun i => ((a i : ℕ) : ℤ)) = T *ᵥ (T' *ᵥ fun i => ((a i : ℕ) : ℤ)) by
      rw [mulVec_mulVec, hT', one_mulVec]) i
    rw [funext hs] at h
    have h' := congrArg (Int.cast : ℤ → ℚ) h
    simp only [mulVec, dotProduct, Pi.add_apply] at h' ⊢
    push_cast at h' ⊢
    rw [h', Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : (rat Ω fun i => ∑ j, T i j * (((s j : ℕ) : ℚ) / 4)) = L (pos τ fun i => ((((s i : ℕ) : ℚ) / 4 : ℚ) : ℝ)) := by
    rw [← hL, chg, rat]
    congr 1
    funext i
    simp [mulVec, dotProduct]
  refine ⟨ζ * ee ((-∑ i, ((s (.inl i) : ℕ) : ℚ) / 4 * (((s (.inr i) : ℕ) : ℚ) / 4) : ℚ)), s, root_mul hζ (root_ee_rat _), ?_⟩
  rw [h2, hζ', val_eq, h3, ← map_zero L, sh_can hS, th_rat τ fun i => ((s i : ℕ) : ℚ) / 4, Rat.cast_neg, Rat.cast_sum]
  simp only [Rat.cast_mul]
  ring

end AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
