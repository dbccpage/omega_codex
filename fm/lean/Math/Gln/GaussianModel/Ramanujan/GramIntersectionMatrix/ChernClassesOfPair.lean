import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic

noncomputable section
namespace RamanujanBound.Gram
open Polynomial
variable {R R' : Type*} [CommRing R] [Algebra ℚ R] [CommRing R'] [Algebra ℚ R'] (q : ℚ)

def fall (u v : R) : ℕ → R
  | 0 => 1
  | k + 1 => (1 - q ^ (k + 1))⁻¹ • (fall u v k * (u - q ^ k • v))

def twist (u v t : R) : ℕ → R
  | 0 => 1
  | k + 1 => twist u v t k * t + fall q u v (k + 1)

variable {q} (u v t : R) (k : ℕ)
theorem one_sub_ne (hq : 1 < q) : 1 - q ^ (k + 1) ≠ 0 := sub_ne_zero.2 (one_lt_pow₀ hq k.succ_ne_zero).ne

theorem map_fall (f : R →ₐ[ℚ] R') : f (fall q u v k) = fall q (f u) (f v) k := by induction k <;> simp [fall, *]
theorem map_twist (f : R →ₐ[ℚ] R') : f (twist q u v t k) = twist q (f u) (f v) (f t) k := by
  induction k <;> simp [twist, map_fall, *]
@[simp] theorem eval_fall (u v : ℚ[X]) (c) : (fall q u v k).eval c = fall q (u.eval c) (v.eval c) k := map_fall u v k (aeval c)
@[simp] theorem eval_twist (u v t : ℚ[X]) (c) : (twist q u v t k).eval c = twist q (u.eval c) (v.eval c) (t.eval c) k :=
  map_twist u v t k (aeval c)

theorem fall_smul (c : ℚ) : fall q (c • u) (c • v) k = c ^ k • fall q u v k := by
  induction k with
  | zero => simp [fall]
  | succ k ih => simp only [fall, ih, mul_sub, smul_mul_assoc, mul_smul_comm]; module
theorem twist_smul (c : ℚ) : twist q (c • u) (c • v) (c • t) k = c ^ k • twist q u v t k := by
  induction k with
  | zero => simp [twist]
  | succ k ih => simp only [twist, ih, fall_smul, smul_mul_assoc, mul_smul_comm]; module

theorem fall_succ : fall q u v (k + 1) = (1 - q ^ (k + 1))⁻¹ • (fall q u (q • v) k * (u - v)) := by
  induction k with
  | zero => simp [fall]
  | succ k ih => rw [fall, ih]; simp only [fall, Algebra.smul_def, map_pow]; ring

theorem fall_pascal (hq : 1 < q) : fall q (q • u) (q • v) (k + 1) = fall q u (q • v) (k + 1) - fall q u (q • v) k * u := by
  have := one_sub_ne k hq
  rw [fall_smul, fall_succ, fall]
  simp only [mul_sub, mul_smul_comm]
  match_scalars <;> field_simp <;> ring

theorem twist_succ (hq : 1 < q) : twist q (q • u) (q • v) t (k + 1) = twist q u (q • v) t k * (t - u) + fall q u (q • v) (k + 1) := by
  induction k with
  | zero => simp only [twist, fall_pascal _ _ _ hq]; rw [fall.eq_1]; ring
  | succ k ih => rw [twist, ih, twist, fall_pascal _ _ _ hq]; ring

theorem twist_left (hq : 1 < q) : twist q (q • u) (q • v) u k = fall q u (q • v) k := by
  cases k
  · rfl
  · simp [twist_succ _ _ _ _ hq]

theorem fall_self (hq : 1 < q) (c : ℚ) : fall q c (q * c) k = c ^ k := by
  induction k with
  | zero => simp [fall]
  | succ k ih => have := one_sub_ne k hq; simp only [fall, ih, smul_eq_mul]; field_simp; ring
theorem twist_self (hq : 1 < q) (c : ℚ) : twist q c (q * c) c k = (k + 1) * c ^ k := by
  induction k with
  | zero => simp [twist]
  | succ k ih => simp [twist, ih, fall_self _ hq]; ring
theorem fall_sq (hq : 1 < q) (c : ℚ) : fall q c (q * (q * c)) k = c ^ k * (1 - q ^ (k + 1)) / (1 - q) := by
  have := sub_ne_zero.2 hq.ne
  induction k with
  | zero => simp [fall, this]
  | succ k ih => have := one_sub_ne k hq; simp only [fall, ih, smul_eq_mul]; field_simp; ring

theorem twist_eq_sum : twist q u v t k = ∑ i ∈ Finset.range (k + 1), fall q u v i * t ^ (k - i) := by
  induction k with
  | zero => simp [twist, fall]
  | succ k ih =>
    rw [twist, ih, Finset.sum_range_succ _ (k + 1), Finset.sum_mul]
    simp only [Nat.sub_self, pow_zero, mul_one, add_left_inj]
    refine Finset.sum_congr rfl fun i h => ?_
    rw [mul_assoc, ← pow_succ]; congr 2; grind

theorem coeff_eq_fall (hq : 1 < q) {P : R[X]} (one : P.coeff 0 = 1)
    (h : P.comp (C (algebraMap ℚ R q) * X) * (1 - C v * X) = P * (1 - C u * X)) : P.coeff k = fall q u v k := by
  induction k with
  | zero => exact one
  | succ k ih =>
    have := congr(($h).coeff (k + 1))
    simp only [mul_sub, mul_one, ← mul_assoc, coeff_sub, coeff_mul_X, coeff_mul_C, comp_C_mul_X_coeff] at this
    rw [fall, ← ih, eq_inv_smul_iff₀ (one_sub_ne k hq)]
    simp only [Algebra.smul_def, map_sub, map_pow, map_one]
    linear_combination -this

def homog (d : ℕ) : ℚ[X] →ₗ[ℚ] R := (MvPolynomial.aeval ![u, v]).toLinearMap ∘ₗ homogenizeLM d

def IsForm (d : ℕ) (P : ℚ[X]) (x : R) : Prop := P.natDegree ≤ d ∧ homog u v d P = x

namespace IsForm
variable {u v t k} {d e : ℕ} {P Q T : ℚ[X]} {x y : R}
theorem one : IsForm u v 0 1 1 := by simp [IsForm, homog]
theorem left : IsForm u v 1 X u := by simp [IsForm, homog]
theorem right : IsForm u v 1 (C 1) v := by simp [IsForm, homog]
theorem add (h : IsForm u v d P x) (g : IsForm u v d Q y) : IsForm u v d (P + Q) (x + y) :=
  ⟨natDegree_add_le_of_degree_le h.1 g.1, by simp [h.2, g.2]⟩
theorem smul (c : ℚ) (h : IsForm u v d P x) : IsForm u v d (c • P) (c • x) := ⟨(natDegree_smul_le ..).trans h.1, by simp [h.2]⟩
theorem sub (h : IsForm u v d P x) (g : IsForm u v d Q y) : IsForm u v d (P - Q) (x - y) := by
  simpa [sub_eq_add_neg] using h.add (g.smul (-1))
theorem mul (h : IsForm u v d P x) (g : IsForm u v e Q y) : IsForm u v (d + e) (P * Q) (x * y) :=
  ⟨natDegree_mul_le_of_le h.1 g.1, by simp [← h.2, ← g.2, homog, homogenize_mul _ _ h.1 g.1]⟩
protected theorem fall (h : IsForm u v 1 P x) (g : IsForm u v 1 Q y) : ∀ k, IsForm u v k (fall q P Q k) (fall q x y k)
  | 0 => one
  | k + 1 => ((h.fall g k).mul (h.sub (g.smul _))).smul _
protected theorem twist (h : IsForm u v 1 P x) (g : IsForm u v 1 Q y) (f : IsForm u v 1 T t) :
    ∀ k, IsForm u v k (twist q P Q T k) (twist q x y t k)
  | 0 => one
  | k + 1 => ((h.twist g f k).mul f).add (h.fall g _)
end IsForm

variable {P Q T : ℚ[X]}
theorem natDegree_fall (h : P.natDegree ≤ 1) (g : Q.natDegree ≤ 1) : (fall q P Q k).natDegree ≤ k :=
  (IsForm.fall (u := (0 : ℚ)) (v := 0) ⟨h, rfl⟩ ⟨g, rfl⟩ k).1
theorem natDegree_twist (h : P.natDegree ≤ 1) (g : Q.natDegree ≤ 1) (f : T.natDegree ≤ 1) : (twist q P Q T k).natDegree ≤ k :=
  (IsForm.twist (u := (0 : ℚ)) (v := 0) ⟨h, rfl⟩ ⟨g, rfl⟩ ⟨f, rfl⟩ k).1
end RamanujanBound.Gram
