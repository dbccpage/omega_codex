import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ZeroRepulsion.FejerKernel

noncomputable section
namespace AutomorphicGLn.Density
open PowerSeries AutomorphicGLn.Converse.Zeros
open Finset hiding mk
open scoped ComplexOrder

def expo (g : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | l + 1 => (∑ a : Fin (l + 1), expo g a * g (l - a)) / (l + 1)

variable {g : ℕ → ℂ} {ε : ℝ} {B : ℕ}

@[simp] theorem coeffOfLogDeriv_zero : expo g 0 = 1 := by rw [expo]

theorem coeffOfLogDeriv_succ (l : ℕ) : expo g (l + 1) * (l + 1) = ∑ a ∈ range (l + 1), expo g a * g (l - a) := by
  rw [expo, div_mul_cancel₀ _ l.cast_add_one_ne_zero, sum_range]

theorem derivative_iff {f : ℂ⟦X⟧} : d⁄dX f = f * mk g ↔ ∀ l : ℕ, coeff (l + 1) f * (l + 1) = ∑ a ∈ range (l + 1), coeff a f * g (l - a) := by
  simp only [PowerSeries.ext_iff, coeff_derivative, coeff_mul, coeff_mk, Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem coeffOfLogDeriv_sub_pow (z : ℂ) (l : ℕ) : expo (fun l => g l - z ^ (l + 1)) (l + 1) = expo g (l + 1) - z * expo g l := by
  have d : d⁄dX (mk (expo g)) = mk (expo g) * mk g := derivative_iff.2 (by simpa using coeffOfLogDeriv_succ)
  have geom : (1 - C z * X) * mk (fun l => z ^ (l + 1)) = C z := by
    ext (_ | l) <;> simp [sub_mul, mul_assoc, pow_succ']
  let f := (1 - C z * X) * mk (expo g)
  have e : d⁄dX f = f * mk fun l => g l - z ^ (l + 1) := by
    rw [show (mk fun l => g l - z ^ (l + 1)) = mk g - mk fun l => z ^ (l + 1) by ext; simp]
    simp only [f, Derivation.leibniz, d, map_sub, Derivation.map_one_eq_zero, derivative_X, derivative_C, smul_eq_mul]
    linear_combination mk (expo g) * geom
  have all (l) : expo (fun l => g l - z ^ (l + 1)) l = coeff l f := by
    induction l using Nat.case_strong_induction_on with
    | hz => simp [f]
    | hi l ih =>
      refine mul_right_cancel₀ l.cast_add_one_ne_zero ?_
      rw [derivative_iff.1 e, coeffOfLogDeriv_succ]
      exact sum_congr rfl fun a ha => by rw [ih a (mem_range_succ_iff.1 ha)]
  simp [all, f, sub_mul, mul_assoc]

theorem norm_coeffOfLogDeriv_le (ε0 : 0 < ε) (h : ∀ l, ‖g l‖ ≤ B * ε ^ (l + 1)) (l : ℕ) : ‖expo g l‖ ≤ 2 ^ (B + l) * ε ^ l := by
  have sum : ∑ a ∈ range (l + 1), ‖expo g a‖ / ε ^ a ≤ (B + l).choose l := by
    induction l with
    | zero => simp
    | succ l ih =>
      have step : ‖expo g (l + 1)‖ / ε ^ (l + 1) * (l + 1) ≤ B * (B + l).choose l := by
        grw [← ih, div_mul_eq_mul_div, show (l + 1 : ℝ) = ‖(l + 1 : ℂ)‖ by norm_cast, ← norm_mul, coeffOfLogDeriv_succ, norm_sum_le, sum_div, mul_sum]
        refine sum_le_sum fun a ha => ?_
        obtain ⟨b, rfl⟩ := exists_add_of_le (mem_range_succ_iff.1 ha)
        grw [norm_mul, h, Nat.add_sub_cancel_left]
        exact le_of_eq (by field_simp; ring)
      have e : ((B + l + 1) * (B + l).choose l : ℝ) = (B + (l + 1)).choose (l + 1) * (l + 1) := mod_cast Nat.add_one_mul_choose_eq (B + l) l
      grw [sum_range_succ, ih]
      exact le_of_mul_le_mul_right (by linarith) l.cast_add_one_pos
  rw [← div_le_iff₀ (by positivity)]
  exact (single_le_sum (f := fun a => ‖expo g a‖ / ε ^ a) (fun _ _ => by positivity) (self_mem_range_succ l)).trans
    (sum.trans (mod_cast Nat.choose_le_two_pow _ _))

theorem norm_expCoeff_le_of_isNeg (ε0 : 0 < ε) (ε1 : ε ≤ 1 / 2) {W} (h : IsNeg ε 0 B g W) (l : ℕ) :
    ε ^ B * ‖expo g l‖ ≤ 2 ^ (B + l) * ε ^ l := by
  grw [pow_le_pow_of_le_one ε0.le (by linarith) (Nat.cast_le.1 h.card)]
  obtain ⟨-, one, h⟩ := h
  simp only [zero_mul, add_zero] at h
  induction W using Multiset.induction generalizing g l with
  | empty => simpa using norm_coeffOfLogDeriv_le ε0 (by simpa using h) l
  | cons z W ih =>
    rw [Multiset.forall_mem_cons] at one
    replace ih (l) := ih (g := fun l => g l + z ^ (l + 1)) l one.2 (by simpa [add_assoc] using h)
    obtain _ | l := l
    · simpa using (pow_le_one₀ ε0.le (by linarith)).trans (one_le_pow₀ one_le_two)
    have e := coeffOfLogDeriv_sub_pow (g := fun l => g l + z ^ (l + 1)) z l
    simp only [add_sub_cancel_right] at e
    grw [e, norm_sub_le, norm_mul, one.1, Multiset.card_cons]
    linear_combination ε * ih (l + 1) + ε * ih l + 2 ^ (B + l + 1) * ε ^ (l + 1) * ε1

theorem posSemidef_expCoeff_sub {ι : Type} [Fintype ι] {G : ι → ι → ℕ → ℂ} (h : ∀ l, (Matrix.of (G · · l)).PosSemidef) (l : ℕ) :
    (Matrix.of fun i j => expo (G i j) (l + 1) * (l + 1) - G i j l).PosSemidef := by
  have all (l) : (Matrix.of fun i j => expo (G i j) l).PosSemidef := by
    induction l using Nat.case_strong_induction_on with
    | hz => simpa [Matrix.vecMulVec] using Matrix.posSemidef_vecMulVec_self_star (1 : ι → ℂ)
    | hi l ih =>
      convert (Matrix.posSemidef_sum (range (l + 1)) fun a ha => (ih a (mem_range_succ_iff.1 ha)).hadamard (h (l - a))).smul
        (a := (l + 1 : ℂ)⁻¹) (by positivity) using 1
      ext i j
      simp [Matrix.sum_apply, ← coeffOfLogDeriv_succ, field]
  convert Matrix.posSemidef_sum (range l) fun a _ => (all (a + 1)).hadamard (h (l - (a + 1))) using 1
  ext i j
  simp [Matrix.sum_apply, coeffOfLogDeriv_succ, sum_range_succ']

end AutomorphicGLn.Density
