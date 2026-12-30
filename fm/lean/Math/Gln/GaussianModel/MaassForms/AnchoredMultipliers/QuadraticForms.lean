import Gln.GaussianModel.Foundations.LinearAlgebra.Basic

noncomputable section
namespace Maass.Anchored
open Function

variable {V : Type}

abbrev Form (V : Type) := QuadraticForm ℝ (V → ℝ)

def Short (ζ : V → ℝ) : Prop := ∃ s : Finset V, s.card ≤ 3 ∧ ∀ v ∉ s, ζ v = 0

def Uses (q : Form V) (A : Set V) : Prop := ∀ ζ ζ', (∀ v ∈ A, ζ v = ζ' v) → q ζ = q ζ'

def monomial (v w : V) : Form V := QuadraticMap.proj v w

@[simp] theorem monomial_apply (v w : V) (ζ) : monomial v w ζ = ζ v * ζ w := rfl

variable [DecidableEq V] (q q' : Form V) (v w : V) (s : ℝ)

abbrev axis (v : V) : V → ℝ := Pi.single v 1

def coeff : ℝ := QuadraticMap.polar q (axis v) (axis w) / 2

def pairing : ℝ := q (axis v) + q (axis w) + 2 * s * coeff q v w

def Unmixed (kind : V → Bool) (q : Form V) : Prop := ∀ v w, kind v ≠ kind w → coeff q v w = 0

theorem coeff_comm : coeff q v w = coeff q w v := by rw [coeff, coeff, QuadraticMap.polar_comm]

@[simp] theorem coeff_self : coeff q v v = q (axis v) := by simp [coeff, QuadraticMap.polar_self]

@[simp] theorem coeff_add : coeff (q + q') v w = coeff q v w + coeff q' v w := by simp [coeff, QuadraticMap.polar]; ring

@[simp] theorem coeff_sub : coeff (q - q') v w = coeff q v w - coeff q' v w := by simp [coeff, QuadraticMap.polar]; ring

@[simp] theorem coeff_smul : coeff (s • q) v w = s * coeff q v w := by simp [coeff, QuadraticMap.polar]; ring

@[simp] theorem coeff_zero : coeff (0 : Form V) v w = 0 := by simp [coeff, QuadraticMap.polar]

@[simp] theorem coeff_sum {α : Type*} (t : Finset α) (q : α → Form V) : coeff (∑ a ∈ t, q a) v w = ∑ a ∈ t, coeff (q a) v w := by
  induction t using Finset.cons_induction <;> simp [*]

theorem apply_two (a b : ℝ) : q (a • axis v + b • axis w) = a ^ 2 * q (axis v) + b ^ 2 * q (axis w) + 2 * a * b * coeff q v w := by
  rw [QuadraticMap.map_add q, q.polar_smul_left, q.polar_smul_right, q.map_smul, q.map_smul, coeff]; simp only [smul_eq_mul]; ring

theorem apply_eq_sum [Fintype V] (ζ : V → ℝ) : q ζ = ∑ v, ∑ w, ζ v * ζ w * coeff q v w := by
  have e : ζ = ∑ v, ζ v • axis v := by ext; simp [Pi.single_apply]
  have : q ζ = q.polarBilin ζ ζ / 2 := by simp [QuadraticMap.polar_self]
  rw [this]; conv_lhs => rw [e]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  rw [coeff_comm, coeff, QuadraticMap.polarBilin_apply_apply]; ring

theorem pairing_eq : pairing q v w s = (1 + s) / 2 * q (axis v + axis w) + (1 - s) / 2 * q (axis v - axis w) := by
  have a := apply_two q v w 1 1; have b := apply_two q v w 1 (-1)
  simp only [one_smul, neg_smul, ← sub_eq_add_neg] at a b
  rw [a, b, pairing]; ring

@[simp] theorem pairing_add : pairing (q + q') v w s = pairing q v w s + pairing q' v w s := by simp [pairing]; ring

@[simp] theorem pairing_sub : pairing (q - q') v w s = pairing q v w s - pairing q' v w s := by simp [pairing]; ring

@[simp] theorem pairing_smul (c : ℝ) : pairing (c • q) v w s = c * pairing q v w s := by simp [pairing]; ring

@[simp] theorem pairing_zero : pairing (0 : Form V) v w s = 0 := by simp [pairing]

@[simp] theorem pairing_sum {α : Type*} (t : Finset α) (q : α → Form V) : pairing (∑ a ∈ t, q a) v w s = ∑ a ∈ t, pairing (q a) v w s := by
  induction t using Finset.cons_induction <;> simp [*]

theorem short_three (a b c : ℝ) (u v w : V) : Short (a • axis u + b • axis v + c • axis w) :=
  ⟨{u, v, w}, Finset.card_le_three, by simp +contextual⟩

theorem short_two (a b : ℝ) (v w : V) : Short (a • axis v + b • axis w) := by simpa using short_three a b 0 v w w

@[simp] theorem short_add : Short (axis v + axis w) := by simpa using short_two 1 1 v w

@[simp] theorem short_sub : Short (axis v - axis w) := by simpa [sub_eq_add_neg] using short_two 1 (-1) v w

@[simp] theorem short_axis : Short (axis v) := by simpa using short_two 1 0 v v

end Maass.Anchored
