import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.StabilityConditions.SumsAndDistance
import Mathlib.MeasureTheory.Group.Integral

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Angles
open Filter Real Set Triangles Topology MeasureTheory

variable {C : Type*} [Triangles C] {σ₀ σ₁ ρ : Angles C} {A E Q : C} {w₀ w₁ : ℂ}

private theorem le_of_small {x y : ℝ} (K : ℝ) (H : ∀ ε ∈ Ioo (0 : ℝ) 1, x ≤ y + K * ε) : x ≤ y :=
  ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 0 y (by simp)))
    (eventually_of_mem (Ioo_mem_nhdsGT one_pos) H)

private theorem lin_le_near (σ : Angles C) (T : Tri A E Q) (θ t : ℝ) (l : θ ≤ t + π / 2 := by linarith) (u : t ≤ θ + π / 2 := by linarith) :
    σ.lin t A ≤ σ.χ t E + (σ.above θ A + σ.below θ Q) / 2 := by
  have p := σ.abs_χ_sub_le_above A (θ := θ) (t := t + π) ⟨pi_div_two_pos.le, le_rfl⟩ (by linarith)
  have q := σ.abs_χ_le_below Q (θ := θ) (t := t - π) ⟨pi_div_two_pos.le, le_rfl⟩ (by linarith)
  rw [sin_pi_div_two] at p q
  linarith [σ.lin_le T t]

private theorem difference_le (H : (σ₀ + σ₁).HasCuts) (l : ρ ≤ w₀ • σ₀ + w₁ • σ₁) {c φ δ p q : ℝ} (e₀ : w₀.arg = c - φ) (e₁ : w₁.arg = c + φ)
    (m : φ ∈ Icc (-(π / 2)) (π / 2)) (n : δ ∈ Icc (-(π / 2)) (π / 2)) (hp : 0 ≤ p) (hq : 0 ≤ q) (es : sin φ = q * sin δ)
    (ec : cos φ = p - q * cos δ) (E : C) (t : ℝ) :
    ‖w₀‖ * (p * σ₀.χ t E - q * σ₀.χ (t - δ) E) + ‖w₁‖ * (p * σ₁.χ t E - q * σ₁.χ (t + δ) E) ≤ ρ.χ (t + c) E := by
  obtain ⟨⟨_, _⟩, _, _⟩ := And.intro m n
  refine le_of_small ((‖w₀‖ + ‖w₁‖) * (3 * p + q + 1)) fun ε i => ?_
  obtain ⟨A, Q, K⟩ := H.exists_isCut E t i.1
  have a := add_above (σ := σ₀) ▸ K.above_le
  have b := add_below (σ := σ₀) ▸ K.below_le
  have a₀ : σ₀.above t A ≤ ε := by linarith [σ₁.above_nonneg t A]
  have a₁ : σ₁.above t A ≤ ε := by linarith [σ₀.above_nonneg t A]
  have b₀ : σ₀.below t Q ≤ ε := by linarith [σ₁.below_nonneg t Q]
  have b₁ : σ₁.below t Q ≤ ε := by linarith [σ₀.below_nonneg t Q]
  have s : (σ₀ + σ₁).χ t E ≤ (σ₀ + σ₁).lin t A + 2 * ε := by
    linarith [(σ₀ + σ₁).χ_le K.tri t, le_of_abs_le (K.left le_rfl), le_of_abs_le (K.right le_rfl)]
  rw [add_χ, add_lin] at s
  have l₀ : σ₀.χ t E ≤ σ₀.lin t A + 3 * ε := by linarith [lin_le_near σ₁ K.tri t t]
  have l₁ : σ₁.χ t E ≤ σ₁.lin t A + 3 * ε := by linarith [lin_le_near σ₀ K.tri t t]
  have u₀ : σ₀.lin (t - δ) A ≤ σ₀.χ (t - δ) E + ε := by linarith [lin_le_near σ₀ K.tri t (t - δ)]
  have u₁ : σ₁.lin (t + δ) A ≤ σ₁.χ (t + δ) E + ε := by linarith [lin_le_near σ₁ K.tri t (t + δ)]
  have x := ρ.abs_χ_sub_le_above A (θ := t + c + π / 2) (t := t + c + π) ⟨pi_div_two_pos.le, le_rfl⟩ (by linarith)
  have y := ρ.abs_χ_le_below Q (θ := t + c - π / 2) (t := t + c - π) ⟨pi_div_two_pos.le, le_rfl⟩ (by linarith)
  rw [sin_pi_div_two] at x y
  have x' : ρ.above (t + c + π / 2) A ≤ ‖w₀‖ * ε + ‖w₁‖ * ε := by
    grw [above_le_above l, add_above, smul_above, smul_above]
    gcongr
    exacts [(σ₀.above_anti A (by linarith)).trans a₀, (σ₁.above_anti A (by linarith)).trans a₁]
  have y' : ρ.below (t + c - π / 2) Q ≤ ‖w₀‖ * ε + ‖w₁‖ * ε := by
    grw [below_le_below l, add_below, smul_below, smul_below]
    gcongr
    exacts [(σ₀.below_mono Q (by linarith)).trans b₀, (σ₁.below_mono Q (by linarith)).trans b₁]
  have e : ρ.lin (t + c) A = ‖w₀‖ * (p * σ₀.lin t A - q * σ₀.lin (t - δ) A) + ‖w₁‖ * (p * σ₁.lin t A - q * σ₁.lin (t + δ) A) := by
    rw [lin_eq_lin l, add_lin, smul_lin, smul_lin, show t + c - w₀.arg = t + φ by linarith, show t + c - w₁.arg = t - φ by linarith]
    simp only [lin, sin_add, sin_sub, cos_add, cos_sub, es, ec]; ring
  linear_combination ρ.lin_le K.tri (t + c) + (x + x' + y + y') / 2 - e + ‖w₀‖ * (p * l₀ + q * u₀) + ‖w₁‖ * (p * l₁ + q * u₁)

theorem HasCuts.cos_mul_mass_le (H : (σ₀ + σ₁).HasCuts) (l : ρ ≤ w₀ • σ₀ + w₁ • σ₁) (u : |w₁.arg - w₀.arg| < π) (E : C) :
    cos ((w₁.arg - w₀.arg) / 2) * (‖w₀‖ * σ₀.mass E + ‖w₁‖ * σ₁.mass E) ≤ ρ.mass E := by
  have m : (w₁.arg - w₀.arg) / 2 ∈ Icc (-(π / 2)) (π / 2) := by constructor <;> linarith [abs_lt.1 u]
  generalize e : (w₁.arg - w₀.arg) / 2 = φ at m
  refine le_of_small (‖w₀‖ * σ₀.mass E + ‖w₁‖ * σ₁.mass E) fun ε ⟨i, j⟩ => ?_
  obtain ⟨δ, n, s⟩ := surjOn_sin (show ε * sin φ ∈ Icc (-1) 1 by constructor <;> nlinarith [sin_le_one φ, neg_one_le_sin φ])
  have c₀ := cos_nonneg_of_mem_Icc m
  have c₁ := cos_nonneg_of_mem_Icc n
  have D := difference_le H l (c := w₀.arg + φ) (p := cos φ + ε⁻¹ * cos δ) (q := ε⁻¹) (by ring) (by linarith) m n (by positivity) (by positivity)
    (by rw [s]; field_simp) (by ring) E
  have k : ε⁻¹ * (1 - cos δ) ≤ ε := by
    have : sin δ ^ 2 ≤ ε * ε := by grw [s, mul_pow, sin_sq_le_one]; linarith
    rw [inv_mul_le_iff₀ i]; nlinarith [sin_sq_add_cos_sq δ, cos_le_one δ]
  generalize ep : cos φ + ε⁻¹ * cos δ = p at D
  have I₀ := (σ₀.integrable_h E).const_mul p
  have I₁ := (σ₁.integrable_h E).const_mul p
  have J₀ := ((σ₀.integrable_h E).comp_sub_right δ).const_mul ε⁻¹
  have J₁ := ((σ₁.integrable_h E).comp_add_right δ).const_mul ε⁻¹
  have K₀ := (I₀.sub J₀).const_mul ‖w₀‖
  have K₁ := (I₁.sub J₁).const_mul ‖w₁‖
  have I := integral_mono (K₀.add K₁) ((ρ.integrable_h E).comp_add_right (w₀.arg + φ)) fun t => by
    have := D (t + π)
    simp only [add_right_comm t π, add_sub_right_comm t π] at this
    simp only [Pi.add_apply, Pi.sub_apply, h]
    linarith [D t]
  rw [integral_add' K₀ K₁, integral_const_mul, integral_const_mul, integral_sub' I₀ J₀, integral_sub' I₁ J₁] at I
  simp only [integral_const_mul, integral_sub_right_eq_self (σ₀.h · E), integral_add_right_eq_self (σ₁.h · E),
    integral_add_right_eq_self (ρ.h · E)] at I
  have := σ₀.mass_nonneg E
  have := σ₁.mass_nonneg E
  have k := mul_le_mul_of_nonneg_left k (show 0 ≤ ‖w₀‖ * σ₀.mass E + ‖w₁‖ * σ₁.mass E by positivity)
  subst ep
  simp only [mass] at k ⊢
  linear_combination k + I / 2

end SteinbergRankThree.Picard.Slices.Angles
