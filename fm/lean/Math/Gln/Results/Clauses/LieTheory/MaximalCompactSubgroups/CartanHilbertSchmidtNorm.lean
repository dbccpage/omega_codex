import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

noncomputable section

open Matrix

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact.Cartan

variable {n : Type} [Fintype n] [DecidableEq n]

def N (x : Matrix n n ℂ) : ℝ := (xᴴ * x).trace.re

omit [DecidableEq n] in
theorem N_eq (x : Matrix n n ℂ) : N x = ∑ j, ∑ i, ‖x i j‖ ^ 2 := by
  simp only [N, Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp

omit [DecidableEq n] in
theorem N_nonneg (x : Matrix n n ℂ) : 0 ≤ N x := by
  rw [N_eq]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq n] in
theorem sq_le_N (x : Matrix n n ℂ) (i j : n) : ‖x i j‖ ^ 2 ≤ N x := by
  rw [N_eq]
  calc ‖x i j‖ ^ 2 ≤ ∑ i, ‖x i j‖ ^ 2 :=
        Finset.single_le_sum (f := fun i => ‖x i j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
    _ ≤ _ := Finset.single_le_sum (f := fun j => ∑ i, ‖x i j‖ ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)

omit [DecidableEq n] in
theorem eq_zero_of_N (x : Matrix n n ℂ) (h : N x ≤ 0) : x = 0 := by
  ext i j
  have := (sq_le_N x i j).trans h
  have h2 : ‖x i j‖ = 0 := by nlinarith [norm_nonneg (x i j)]
  simpa using h2

omit [DecidableEq n] in
theorem N_left {g g' : Matrix n n ℂ} (h : gᴴ * g = g'ᴴ * g') (y : Matrix n n ℂ) : N (g * y) = N (g' * y) := by
  have e (g : Matrix n n ℂ) : (g * y)ᴴ * (g * y) = yᴴ * (gᴴ * g) * y := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [N, N, e, e, h]

theorem N_right {u : Matrix n n ℂ} (h : u * uᴴ = 1) (y : Matrix n n ℂ) : N (y * u) = N y := by
  have e : (y * u) * (y * u)ᴴ = y * (u * uᴴ) * yᴴ := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [N, N, Matrix.trace_mul_comm, e, h, Matrix.mul_one, Matrix.trace_mul_comm]

theorem N_par {t : Matrix n n ℂ} (h : tᴴ = t) (y : Matrix n n ℂ) :
    N ((1 - t * t) * y) = N y + N (t * t * y) - N (t * y) - N (t * y) := by
  have e : ((1 - t * t) * y)ᴴ * ((1 - t * t) * y) =
      yᴴ * y + (t * t * y)ᴴ * (t * t * y) - (t * y)ᴴ * (t * y) - (t * y)ᴴ * (t * y) := by
    simp only [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, h]
    noncomm_ring
  simp only [N]
  rw [e]
  simp only [Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re]

def G (y : GL n ℂ) : ℝ := N y.val + N (star y⁻¹).val

omit [DecidableEq n] in
theorem continuous_N : Continuous (N : Matrix n n ℂ → ℝ) :=
  Complex.continuous_re.comp (continuous_id.matrix_conjTranspose.matrix_mul continuous_id).matrix_trace

theorem continuous_G : Continuous (G : GL n ℂ → ℝ) :=
  (continuous_N.comp Units.continuous_val).add (continuous_N.comp Units.continuous_coe_inv.matrix_conjTranspose)

theorem bound {y : GL n ℂ} {B : ℝ} (h : G y ≤ B) (i j : n) : ‖y.val i j‖ ≤ B + 1 ∧ ‖y⁻¹.val i j‖ ≤ B + 1 := by
  have h1 := sq_le_N y.val i j
  have h2 := sq_le_N (star y⁻¹).val j i
  have h3 := N_nonneg y.val
  have h4 := N_nonneg (star y⁻¹).val
  have h5 : ‖(star y⁻¹).val j i‖ = ‖y⁻¹.val i j‖ := norm_star (y⁻¹.val i j)
  rw [h5] at h2
  rw [G] at h
  constructor <;> nlinarith [sq_nonneg (‖y.val i j‖ - 1), sq_nonneg (‖y⁻¹.val i j‖ - 1), sq_nonneg ‖y.val i j‖, sq_nonneg ‖y⁻¹.val i j‖]

theorem dual_mul (g y : GL n ℂ) : star (g * y)⁻¹ = star g⁻¹ * star y⁻¹ := by
  rw [_root_.mul_inv_rev, star_mul]

theorem G_left {g g' : GL n ℂ} (h : star g * g = star g' * g') (y : GL n ℂ) : G (g * y) = G (g' * y) := by
  have h' : star (star g⁻¹) * star g⁻¹ = star (star g'⁻¹) * star g'⁻¹ := by
    rw [star_star, star_star, star_inv, star_inv, ← _root_.mul_inv_rev, ← _root_.mul_inv_rev, h]
  rw [G, G, dual_mul, dual_mul]
  exact congrArg₂ (· + ·) (N_left (congrArg Units.val h) _) (N_left (congrArg Units.val h') _)

theorem G_right {u : GL n ℂ} (h : star u * u = 1) (y : GL n ℂ) : G (y * u) = G y := by
  have h1 : star u = u⁻¹ := eq_inv_of_mul_eq_one_left h
  have h2 : u * star u = 1 := by rw [h1, mul_inv_cancel]
  have h3 : star u⁻¹ = u := by rw [← h1, star_star]
  rw [G, G, dual_mul, h3]
  exact congrArg₂ (· + ·) (N_right (congrArg Units.val h2) _) (N_right (congrArg Units.val h2) _)

theorem sq_eq_one {t y : GL n ℂ} (ht : star t = t) (h1 : G (t * t * y) = G y) (h2 : G y ≤ G (t * y)) : t * t = 1 := by
  have ht' : star (star t⁻¹) = star t⁻¹ := by rw [star_star, star_inv, ht]
  have a := N_par (t := t.val) (congrArg Units.val ht) y.val
  have b := N_par (t := (star t⁻¹).val) (congrArg Units.val ht') (star y⁻¹).val
  have b0 := N_nonneg ((1 - (star t⁻¹).val * (star t⁻¹).val) * (star y⁻¹).val)
  simp only [G, dual_mul, Units.val_mul] at h1 h2
  have z := eq_zero_of_N ((1 - t.val * t.val) * y.val) (by linarith)
  rw [Units.mul_left_eq_zero, sub_eq_zero] at z
  exact Units.ext z.symm

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact.Cartan
