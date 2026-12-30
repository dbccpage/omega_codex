import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace Maass.Further.Relation
open Finset Polynomial

variable {z : ℂ}

def character (m : ℕ) (z : ℂ) : ℂ := ∑ j ∈ range (m + 1), z ^ (m - 2 * j : ℤ)

theorem character_succ (h : z ≠ 0) (m : ℕ) : character (m + 1) z = z⁻¹ * character m z + z ^ (m + 1) := by
  rw [character, sum_range_succ', character, mul_sum]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [mul_comm z⁻¹, ← zpow_sub_one₀ h]
    congr 1
    push_cast
    ring

theorem eval_chebyshev (h : z ≠ 0) : ∀ m : ℕ, (Chebyshev.U ℂ m).eval ((z + z⁻¹) / 2) = character m z
  | 0 => by simp [character]
  | 1 => by
    rw [character_succ h]
    simp [character]
    ring
  | m + 2 => by
    have a := eval_chebyshev h (m + 1)
    push_cast at a ⊢
    simp only [Chebyshev.U_add_two, eval_sub, eval_mul, a, eval_chebyshev h m, character_succ h, eval_X, eval_ofNat]
    field_simp
    ring

theorem exists_relation {d : ℕ} {t : Finset ℂ} (h : t.card ≤ d) (n : t.Nonempty) : ∃ c : ℕ → ℂ, (∃ m, 0 < m ∧ m ≤ d ∧ c m ≠ 0) ∧
    ∀ z ≠ 0, z + z⁻¹ ∈ t → ∑ m ∈ Iic d, c m * character m z = 0 := by
  let S : Sequence ℂ := ⟨fun m => Chebyshev.U ℂ m, fun m => Chebyshev.degree_U_natCast ℂ m⟩
  let P : ℂ[X] := ∏ x ∈ t, (X - C (x / 2))
  have root {x} (m : x ∈ t) : P.eval (x / 2) = 0 := by
    rw [eval_prod]
    exact prod_eq_zero m (by simp)
  have deg : P.natDegree = t.card := by simp [P]
  have mem : P ∈ Submodule.span ℂ (S '' (Iic d : Finset ℕ)) := by
    rw [coe_Iic, S.span_degreeLE fun i _ => (leadingCoeff_ne_zero.2 (S.ne_zero i)).isUnit, mem_degreeLE]
    exact degree_le_of_natDegree_le (deg ▸ h)
  obtain ⟨c, e⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℂ).1 mem
  refine ⟨c, ?_, fun z ne m => ?_⟩
  · by_contra! k
    rw [sum_eq_single_of_mem 0 (by simp) fun m i ne => by rw [k m (by omega) (mem_Iic.1 i), zero_smul]] at e
    have := natDegree_smul_le (c 0) (S 0)
    rw [e, deg, S.natDegree_eq] at this
    exact n.card_pos.not_ge this
  · rw [← root m, ← e, eval_finsetSum]
    exact sum_congr rfl fun m _ => by rw [eval_smul, ← eval_chebyshev ne]; rfl

theorem trace_pow {A : Matrix (Fin 2) (Fin 2) ℂ} (h : z ≠ 0) (d : A.det = 1) (t : A.trace = z + z⁻¹) :
    ∀ k : ℕ, (A ^ k).trace = z ^ k + (z ^ k)⁻¹
  | 0 => by norm_num
  | 1 => by simpa
  | k + 2 => by
    have e : A ^ 2 = A.trace • A - A.det • 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring
    rw [pow_add A, e, d, t, one_smul, mul_sub, Matrix.mul_smul, ← pow_succ, mul_one, Matrix.trace_sub, Matrix.trace_smul,
      trace_pow h d t k, trace_pow h d t (k + 1), smul_eq_mul]
    field_simp
    ring

end Maass.Further.Relation
