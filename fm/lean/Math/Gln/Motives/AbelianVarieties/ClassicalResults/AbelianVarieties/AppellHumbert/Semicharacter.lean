import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.AnalyticStatements

noncomputable section
namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂
open ShtukaTheory.Abelian Complex
open scoped Real

namespace SemiAux
variable {g : ℕ}

theorem lat_zero (Ω : Period g) : lat Ω 0 = 0 := by
  rw [lat, ← map_zero Ω]; congr 1; funext i; simp

theorem lat_neg (Ω : Period g) (a : HomologyBasisIndex g → ℤ) : lat Ω (-a) = -lat Ω a := by
  rw [lat, lat, ← map_neg Ω]; congr 1; funext i; simp

theorem period_mul (Ω : Period g) (N : ℕ) (a : HomologyBasisIndex g → ℤ) : (Ω fun i => N * a i) = (N : ℂ) • lat Ω a := by
  rw [Nat.cast_smul_eq_nsmul, lat, ← map_nsmul Ω]; congr 1; funext i; simp

theorem fac_eq (N k : ℕ) (w v : E g) : fac (((6 * k * N ^ 2 : ℕ) : ℂ) • 1) w v =
    exp (k * (6 * π * inner ℂ ((N : ℂ) • w) ((N : ℂ) • v) + 3 * π * (‖(N : ℂ) • w‖ : ℂ) ^ 2)) := by
  have h : (inner ℂ w w : ℂ) = (‖w‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K w
  rw [fac]
  congr 1
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, inner_smul_left, inner_smul_right,
    norm_smul, h, map_natCast, Complex.norm_natCast]
  push_cast
  ring

end SemiAux
open SemiAux

theorem semi : StSemi := by
  intro g Ω T χ hT he
  have hχ : ∀ a, χ a ≠ 0 := fun a => left_ne_zero_of_mul (he.ne a 0)
  refine ⟨fun a b => ?_, fun a => ?_⟩
  · have h1 := he.add a b 0
    have h2 := he.add b a 0
    rw [add_comm b a, h1] at h2
    simp only [fac, zero_add, map_zero, inner_zero_right, mul_zero, exp_add] at h2
    have h3 : exp (π * inner ℂ (lat Ω a) (T (lat Ω b))) = exp (π * inner ℂ (lat Ω b) (T (lat Ω a))) := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (hχ a) (hχ b)) (mul_ne_zero
        (exp_ne_zero (π / 2 * inner ℂ (lat Ω a) (T (lat Ω a)))) (exp_ne_zero (π / 2 * inner ℂ (lat Ω b) (T (lat Ω b))))))
      linear_combination h2
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h3
    rw [← hT (lat Ω b), ← inner_conj_symm (T (lat Ω b))] at hn
    refine ⟨n, ?_⟩
    generalize (inner ℂ (lat Ω a) (T (lat Ω b)) : ℂ) = x at hn
    have h4 := congrArg Complex.im hn
    simp at h4
    apply mul_left_cancel₀ Real.pi_ne_zero
    linarith
  · have h0 : χ 0 = 1 := by
      have h := he.add 0 0 0
      simp only [fac, add_zero, lat_zero, inner_zero_left, mul_zero, exp_zero, mul_one] at h
      exact (mul_left_cancel₀ (hχ 0) (by rw [mul_one]; exact h)).symm
    have h := he.add a (-a) 0
    simp only [fac, add_neg_cancel, h0, lat_zero, lat_neg, zero_add, add_zero, map_zero, map_neg, inner_zero_left,
      inner_zero_right, mul_zero, exp_zero, mul_one, inner_neg_left, inner_neg_right, neg_neg, neg_zero] at h
    generalize (inner ℂ (lat Ω a) (T (lat Ω a)) : ℂ) = x at h
    have h5 : exp (π * -x + π / 2 * x) * exp (π / 2 * x) = 1 := by
      rw [← exp_add, ← exp_zero]; congr 1; ring
    linear_combination -h - χ a * χ (-a) * h5

theorem isTheta : StIsTheta := by
  intro g Ω N k φ hN
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  simp only [← Nat.cast_smul_eq_nsmul ℂ N]
  constructor
  · intro h
    refine ⟨h.differentiable.comp (differentiable_id.const_smul (N : ℂ)), fun a v => ?_⟩
    have := h.shift a ((N : ℂ) • v)
    simp only [period_mul] at this
    rw [fac_eq, smul_add, this, Pi.one_apply, one_mul]
  · intro h
    refine ⟨?_, fun a z => ?_⟩
    · have := h.diff.comp (differentiable_id.const_smul (N : ℂ)⁻¹)
      convert this using 1
      funext z
      simp [smul_inv_smul₀ hN']
    · have := h.shift a ((N : ℂ)⁻¹ • z)
      rw [fac_eq, smul_add, Pi.one_apply, one_mul, smul_inv_smul₀ hN'] at this
      simp only [period_mul]
      exact this

end AbelianMotives.ClassicalResults₂.AppellHumbert₂
