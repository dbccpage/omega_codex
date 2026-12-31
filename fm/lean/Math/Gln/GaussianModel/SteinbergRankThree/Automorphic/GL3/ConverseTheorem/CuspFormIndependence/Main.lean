import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.CuspFormIndependence.HermitianEntries
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.CuspFormIndependence.LogDerivativeContinuation
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ZeroRepulsion.MeanSquare

noncomputable section
namespace AutomorphicGLn.Converse
open AutomorphicGLn.Statement Filter Real Finset

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {F : Forms k} (P : F.ImaginaryQuadraticCuspFormHypotheses)

namespace Dual
open Zeros (pole dir naive)

include P in
theorem sum_coef_le (K : ℕ) : ∀ᶠ T : ℝ in atTop, ∀ σ ∈ F.small K T, ∀ τ ∈ F.small K T, ∀ s,
    ∑ n ∈ s, ‖coef F σ τ n‖ * exp (-T⁻¹ * deg n) ≤ T * (T + T) := by
  obtain ⟨C, h⟩ := hasMeanSquares P K
  filter_upwards [h, eventually_ge_atTop 1, eventually_ge_atTop C] with T h one hC σ hσ τ hτ s
  replace h (σ) (hσ) := (h σ hσ T⁻¹ ⟨by positivity, inv_le_one_of_one_le₀ one⟩ s).trans (c := T * (T + T))
    (mul_le_mul hC (by simpa using log_le_self (by positivity)) (add_nonneg (by positivity) (log_nonneg one)) (by positivity))
  have := add_le_add (h σ hσ) (h τ hτ)
  rw [← sum_add_distrib, ← two_mul, ← div_le_iff₀' two_pos, sum_div] at this
  refine (sum_le_sum fun n _ => ?_).trans this
  have := mul_le_mul_of_nonneg_left (two_mul_le_add_sq ‖F.seq σ n‖ ‖F.seq τ n‖)
    (mul_nonneg (weight_nonneg n) (exp_nonneg (-T⁻¹ * deg n)))
  simp only [coef, norm_mul, Complex.norm_conj, Complex.norm_real, norm_of_nonneg (weight_nonneg n), neg_add, add_mul, exp_add, neg_one_mul]
  unfold weight at this ⊢
  linarith only [this]

theorem hasFormula : HasFormula P := by
  intro K
  obtain ⟨r, hr, d, h⟩ := exists_remainder P K
  obtain ⟨η, η0, hη⟩ := exists_between (lt_min (sub_pos.2 hr) one_pos)
  rw [lt_min_iff] at hη
  refine ⟨η, η0, d + 4, ?_⟩
  filter_upwards [h, sum_coef_le P K, eventually_ge_atTop 5] with T h sum five σ hσ τ hτ
  obtain ⟨Z, hZ, le, G, hG⟩ := h σ hσ τ hτ
  refine ⟨Z, fun ρ hρ => ((hZ ρ).1 hρ).1, fun f E hf => ?_⟩
  have lt (ρ) (hρ : ρ ∈ Z) := ((hZ ρ).1 hρ).1.2.1
  have out : 1 ∉ Z := fun h => by simpa using lt 1 h
  have one : 1 ≤ T := by linarith
  have hε : T⁻¹ ∈ Set.Ioc 0 1 := ⟨by positivity, inv_le_one_of_one_le₀ one⟩
  have big : 5 * (T ^ d * (T * T)) ≤ T ^ (d + 3) := by grw [five]; exact le_of_eq (by ring)
  have Td := one_le_pow₀ (n := d) one
  have b₁ : T * T ≤ T ^ d * (T * T) := le_mul_of_one_le_left (by positivity) Td
  have b₂ : T ^ d * T ≤ T ^ d * (T * T) := by gcongr; nlinarith only [one]
  have : Countable (Power k) := Set.countable_univ_iff.1 (by simpa [Function.support] using (summable_deg k one_lt_two).countable_support)
  let m (ρ : ℂ) : ℂ := if ρ ∈ Z then -analyticOrderNatAt (P.L σ τ) ρ else pole σ τ
  have hm (g : ℂ → ℂ) : ∑ ρ ∈ insert 1 Z, m ρ * g ρ = pole σ τ * g 1 - ∑ ρ ∈ Z, analyticOrderNatAt (P.L σ τ) ρ * g ρ := by
    simp +contextual [m, out, sub_eq_add_neg]
  have := hf.explicit (B := T ^ (d + 3)) hε ⟨η0.le, hη.2.le⟩ (by positivity) (fun s => (sum σ hσ τ hτ s).trans (by nlinarith only [big, b₁, one]))
    (Z := insert 1 Z) (m := m) (w := (· - 1)) (by simpa using fun ρ hρ => (lt ρ hρ).le) ?_ (G := fun z => G (1 + z)) fun z hz => ?_
  · refine le_trans (le_of_eq ?_) (this.trans ?_)
    · simp [hm, pole, sub_add]
    · rw [pow_succ' T (d + 3)]; gcongr; exacts [hf.nonneg (by positivity), by linarith]
  · have : ∑ ρ ∈ insert 1 Z, ‖m ρ‖ = pole σ τ + ∑ ρ ∈ Z, (analyticOrderNatAt (P.L σ τ) ρ : ℝ) := by simp +contextual [m, out]
    grw [this, le, show (pole σ τ : ℝ) ≤ 1 by unfold pole; split_ifs <;> simp, div_inv_eq_mul]
    nlinarith only [big, b₂, Td, one]
  · obtain ⟨a, b, e⟩ := hG (1 + z) (by simpa using (abs_le.2 hz.2).trans_lt (lt_add_of_pos_right T (show 0 < 2⁻¹ by simp)))
      (by rw [Complex.add_re, Complex.one_re, abs_lt]; constructor <;> linarith [hz.1.1, hz.1.2, hε.2, hη.1])
    refine ⟨a.differentiableAt.comp z (by fun_prop), by nlinarith only [b, big, b₁, b₂, Td, one], fun re => ?_⟩
    simp only [div_eq_mul_inv, hm]
    rw [e (by simpa [re] using hε.1), sub_add, dir]
    congr 1
    · refine tsum_congr fun n => ?_
      simp only [shift, naive, Zeros.mangoldt, coef, weight, neg_add, add_mul, Complex.exp_add, neg_one_mul]
      push_cast; ring
    · simp only [sub_sub_eq_add_sub z, add_comm z]

end Dual

theorem hasDualSums (h : ZeroRepulsion P) : HasDualSums F := (Dual.hasEntries P (Dual.hasFormula P) h).hasDualSums P

end AutomorphicGLn.Converse
