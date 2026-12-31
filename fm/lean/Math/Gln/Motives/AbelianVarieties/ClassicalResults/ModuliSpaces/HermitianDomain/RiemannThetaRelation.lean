import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NormalGeneration.MultiplicationFormula

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open ShtukaTheory.Abelian Matrix Complex
open SiegelFamily (sym siegel classicalThetaSeries pos)
open SiegelFamily.ThetaSeriesConvergence (expo vth_eq_tsum₂ summable_norm)
open scoped Real

namespace HtFour
variable {g : ℕ}

theorem exists_thetaSeries_eq_mod_level (c : Fin g → ℤ) : ∃ c' : Fin g → Fin 4, ∀ τ z, Cv.th 4 c τ z = classicalThetaSeries 4 c' τ z := by
  have hc (i) : ∃ (u : Fin 4) (r : ℤ), c i = (u : ℕ) + 4 * r :=
    ⟨⟨(c i % 4).toNat, by omega⟩, c i / 4, by simp only []; omega⟩
  choose u r hc using hc
  refine ⟨u, fun τ z => ?_⟩
  rw [Cv.KoizumiMultiplicationFormula.th_eq (by norm_num), vth_eq_tsum₂]
  refine Eq.trans (tsum_congr fun ν => ?_) ((Equiv.addRight r).tsum_eq _)
  congr 2
  funext i
  simp only [Equiv.coe_addRight, Pi.add_apply, hc]
  push_cast
  ring

theorem sq_one {τ : sym g} (hτ : τ ∈ siegel g) (z : Fin g → ℂ) : classicalThetaSeries 1 (fun _ => 0) τ z ^ 2 =
    ∑ μ : Fin g → Fin 2, Cv.th 2 (fun i => (μ i : ℕ)) τ z * Cv.th 2 (fun i => (μ i : ℕ)) τ 0 := by
  have h0 : classicalThetaSeries 1 (fun _ => 0) τ z = Cv.th 1 0 τ z := by simp [classicalThetaSeries, Cv.th]
  rw [h0, sq]
  refine (Cv.kProduct_of g 1 1 1 0 0 τ z z one_pos one_pos one_pos hτ).trans (Finset.sum_congr rfl fun μ _ => ?_)
  refine congrArg₂ _ (congrArg₂ (Cv.th 2 · τ ·) ?_ ?_) (congrArg₂ (Cv.th 2 · τ ·) ?_ ?_) <;> funext i <;> simp
  ring

theorem mul_two (α β : Fin g → ℤ) : ∃ p q : (Fin g → Fin 2) → Fin g → Fin 4, ∀ τ ∈ siegel g, ∀ z,
    Cv.th 2 α τ z * Cv.th 2 β τ z = ∑ l, classicalThetaSeries 4 (p l) τ z * classicalThetaSeries 4 (q l) τ 0 := by
  choose f hf using exists_thetaSeries_eq_mod_level (g := g)
  refine ⟨fun l => f fun i => α i + β i + 2 * (l i : ℕ), fun l => f fun i => α i - β i + 2 * (l i : ℕ), fun τ hτ z => ?_⟩
  refine (Cv.kProduct_of g 2 1 1 α β τ z z two_pos one_pos one_pos hτ).trans (Finset.sum_congr rfl fun μ _ => ?_)
  rw [← hf, ← hf]
  refine congrArg₂ _ (congrArg₂ (Cv.th 4 · τ ·) ?_ ?_) (congrArg₂ (Cv.th 4 · τ ·) ?_ ?_) <;> funext i <;> simp
  ring

theorem P_zero (τ : sym g) (c : Fin g → Fin 4) : P τ 0 c = classicalThetaSeries 4 c τ 0 := by
  have h : pos τ 0 = 0 := funext fun i => by simp [pos]
  simp [P, quad, h]

theorem pow_four : ∃ (ι : Type) (_ : Fintype ι) (c : ι → Fin 4 → Fin g → Fin 4), ∀ τ ∈ siegel g, ∀ a,
    th τ a ^ 4 = ∑ r, P τ a (c r 0) * P τ 0 (c r 1) * P τ 0 (c r 2) * P τ 0 (c r 3) := by
  choose p q h using fun μ μ' : Fin g → Fin 2 => mul_two (fun i => ((μ i : ℕ) : ℤ)) fun i => ((μ' i : ℕ) : ℤ)
  refine ⟨(Fin g → Fin 2) × (Fin g → Fin 2) × (Fin g → Fin 2) × (Fin g → Fin 2), inferInstance,
    fun r => ![p r.1 r.2.1 r.2.2.1, q r.1 r.2.1 r.2.2.1, p r.1 r.2.1 r.2.2.2, q r.1 r.2.1 r.2.2.2], fun τ hτ a => ?_⟩
  have h1 : th τ a ^ 4 = exp (4 * π * I * quad τ a) *
      (classicalThetaSeries 1 (fun _ => 0) τ (pos τ a) ^ 2 * classicalThetaSeries 1 (fun _ => 0) τ (pos τ a) ^ 2) := by
    rw [th, mul_pow, ← exp_nat_mul, ← pow_add]
    congr 2
    push_cast
    ring
  rw [h1, sq_one hτ, Finset.sum_mul_sum, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun μ' _ => ?_
  rw [mul_mul_mul_comm, h μ μ' τ hτ, h μ μ' τ hτ, Finset.sum_mul_sum, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l' _ => ?_
  change _ = P τ a (p μ μ' l) * P τ 0 (q μ μ' l) * P τ 0 (p μ μ' l') * P τ 0 (q μ μ' l')
  rw [P_zero, P_zero, P_zero, P]
  ring

theorem sum_mul_four {ι : Type} [Fintype ι] (f₀ f₁ f₂ f₃ : ι → ℂ) : (∑ i, f₀ i) * (∑ i, f₁ i) * (∑ i, f₂ i) * ∑ i, f₃ i =
    ∑ η : Fin 4 → ι, f₀ (η 0) * f₁ (η 1) * f₂ (η 2) * f₃ (η 3) := by
  have h := Fintype.prod_sum (κ := fun _ => ι) ![f₀, f₁, f₂, f₃]
  simp only [Fin.prod_univ_four] at h
  exact h

end HtFour
open HtFour

theorem stFour : StQuasi → StComb → StFour := by
  intro _ hc g a
  choose k hk using (hc g).1
  obtain ⟨ι, _, c, h⟩ := pow_four (g := g)
  refine ⟨fun η => ∑ r, k a (c r 0) (η 0) * k 0 (c r 1) (η 1) * k 0 (c r 2) (η 2) * k 0 (c r 3) (η 3), fun τ hτ => ?_⟩
  simp only [Finset.sum_mul]
  rw [h τ hτ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hk _ _ τ hτ, hk _ _ τ hτ, hk _ _ τ hτ, hk _ _ τ hτ, sum_mul_four]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp only [smul_zero, zero_add]
  ring

end AbelianMotives.ClassicalResults₂.HalfTwist₂
