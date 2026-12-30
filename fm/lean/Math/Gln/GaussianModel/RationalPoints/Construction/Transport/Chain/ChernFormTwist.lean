import Gln.GaussianModel.RationalPoints.Construction.Transport.LineSectionValues
import Gln.GaussianModel.RationalPoints.Construction.QuadraticForms.IntegerForms

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport
open LineBundle Matrix
variable (k : Type) [Field k] [Ground k] (g : (Fin 2 → ℤ) → ℝ) (t : Fin 2 → ℤ)

namespace Twist

def corner : ℝ := (g ![1, 0] - g ![1, -1] - g ![0, 1]) / 2
def sign : ℤ := if 0 ≤ corner g then 1 else -1

def row : Fin 3 → Fin 2 → ℤ := ![![1, 0], ![sign g, sign g], ![-1 - sign g, -sign g]]

def coeff : Fin 3 → ℝ := ![g ![1, -1] - |corner g|, g ![0, 1] - |corner g|, |corner g|]
def power (i : Fin 3) : ℤ := ⌊-coeff g i / 2⌋

theorem power_le (i) : 2 * power g i + coeff g i ≤ 0 := by linarith [show (power g i : ℝ) ≤ _ from Int.floor_le _]
theorem le_power (i) : -2 ≤ 2 * power g i + coeff g i := by linarith [show _ < (power g i : ℝ) + 1 from Int.lt_floor_add_one _]

theorem sign_eq : sign g = 1 ∧ |corner g| = corner g ∨ sign g = -1 ∧ |corner g| = -corner g := by unfold sign; grind

theorem form_eq {g} (h : g ∈ intForms (Fin 2 → ℤ)) (t) : g t = ∑ i, coeff g i * (row g i ⬝ᵥ t : ℤ) ^ 2 := by
  rcases sign_eq g with e | e <;> simp only [Fin.sum_univ_three, coeff, row, e.1, e.2] <;>
  · simp only [corner, ← IntForm.quad_matrix h]
    simp [quad, dotProduct, mulVec]; ring

end Twist

open Twist

def centringLineBundle : LineBundle (Torus k) := ∏ i, ofMap (fun ω : Torus k => ∑ j, Twist.row g i j • ω j) ^ power g i

def centringDegree : ℤ := ∑ i, 2 * power g i * (Twist.row g i ⬝ᵥ t) ^ 2

variable {k}

@[simp] theorem deg_centringLineBundle (ω : Torus k) : (onLine ω t (centringLineBundle k g)).deg = centringDegree g t := by
  have (a : Fin 2 → ℤ) : (onLine ω t (ofMap fun ω : Torus k => ∑ j, a j • ω j)).deg = (a ⬝ᵥ t) ^ 2 * 2 := by
    rw [onLine, pull_ofMap _ (by fun_prop), ← pull_ofMap (φ := fun p : M k => p) (by fun_prop) .id, deg_pull _ (∑ j, a j • ω j) (a ⬝ᵥ t : ℤ)]
    · rw [Zsqrtd.norm_intCast, deg_ofMap_id, sq]
    · intro s; rw [Int.cast_smul_eq_zsmul]; simp only [along, dotProduct, Fin.sum_univ_two]; module
  simp only [centringLineBundle, centringDegree, Fin.prod_univ_three, Fin.sum_univ_three, map_mul, map_zpow, deg_mul, deg_zpow, this]; ring

variable {g} (h : g ∈ intForms (Fin 2 → ℤ))
include h

theorem centringDegree_add_eq : centringDegree g t + g t = ∑ i, (2 * power g i + Twist.coeff g i) * (Twist.row g i ⬝ᵥ t : ℤ) ^ 2 := by
  rw [form_eq h t]; simp [centringDegree, add_mul, Finset.sum_add_distrib]

theorem centringDegree_add_le : centringDegree g t + g t ≤ 0 :=
  (centringDegree_add_eq t h).trans_le (Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (power_le g i) (sq_nonneg _))

theorem le_centringDegree_add : -(16 * ((t 0 : ℝ) ^ 2 + t 1 ^ 2)) ≤ centringDegree g t + g t := by
  grw [centringDegree_add_eq t h, ← le_power]
  rcases sign_eq g with e | e <;> simp [Fin.sum_univ_three, Twist.row, e.1, dotProduct] <;>
    nlinarith [sq_nonneg (t 0 - t 1 : ℝ), sq_nonneg (t 0 - 2 * t 1 : ℝ), sq_nonneg (t 0 : ℝ), sq_nonneg (t 1 : ℝ)]

variable (k) in
theorem exists_matrix_centringLineBundle : ∃ N : Herm (Fin 2), (centringLineBundle k g).HasMatrix N ∧ ∀ i j, (N i j).im = 0 ∧ |2 * (N i j).re + IntForm.matrix g i j| ≤ 12 := by
  refine ⟨∑ i, power g i • Herm.square (Twist.row g i ·), .of_cls (by
    simp only [centringLineBundle, cls_prod, cls_zpow, map_sum, map_zsmul, Pic.L_square]; congr! 5; simp [M.row, Int.cast_smul_eq_zsmul]), fun i j => ⟨by simp [Fin.sum_univ_three], ?_⟩⟩
  have q t := (IntForm.quad_matrix h t).trans (form_eq h t)
  have a := q ![1, 0]
  have b := q ![0, 1]
  have c := q ![1, 1]
  have s : IntForm.matrix g 1 0 = IntForm.matrix g 0 1 := (IntForm.isSymm_matrix g).apply ..
  rcases sign_eq g with e | e <;> simp [quad, dotProduct, mulVec, Fin.sum_univ_three, Twist.row, e.1] at a b c <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, Twist.row, e.1, abs_le] <;> constructor <;> linarith [power_le g 0, power_le g 1, power_le g 2, le_power g 0, le_power g 1, le_power g 2]

end GaussianFoundations.Points.Construction.Transport
