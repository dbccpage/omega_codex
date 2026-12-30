import Gln.Reciprocity.FontaineMazur.Character.Trace.Operations

noncomputable section

open Polynomial Matrix Finset

namespace FontaineMazurTheory.Local.Parameters.Symmetric

variable {k : Type} [Field k] (A : Matrix (Fin 2) (Fin 2) k) (n : ℕ)

def character {R : Type} [CommRing R] (t d : R) : ℕ → R
  | 0 => 1
  | 1 => t
  | n + 2 => t * character t d (n + 1) - d * character t d n

def row (i : Fin 2) : k[X] := C (A i 1) * X + C (A i 0)

def matrix : Matrix (Fin (n + 1)) (Fin (n + 1)) k := .of fun m l => (row A 0 ^ (n - m) * row A 1 ^ m.1).coeff l

def veronese (v : Fin 2 → k) (m : Fin (n + 1)) : k := v 0 ^ (n - m) * v 1 ^ m.1

def form (v : Fin 2 → k) (f : k[X]) : k := MvPolynomial.eval ![v 1, v 0] (f.homogenize n)

theorem form_eq (v : Fin 2 → k) (f : k[X]) : form n v f = ∑ l : Fin (n + 1), f.coeff l * veronese n v l := by
  simp [form, homogenize, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype, veronese, mul_comm]

theorem form_mul {f g : k[X]} {a b : ℕ} (hf : f.natDegree ≤ a) (hg : g.natDegree ≤ b) (v) :
    form (a + b) v (f * g) = form a v f * form b v g := by simp only [form, homogenize_mul _ _ hf hg, map_mul]

theorem natDegree_row_pow (i) : (row A i ^ n).natDegree ≤ n := (natDegree_pow_le_of_le n natDegree_linear_le).trans (mul_one n).le

theorem form_row_pow (v i) : form n v (row A i ^ n) = (A *ᵥ v) i ^ n := by
  induction n with
  | zero => simp [form]
  | succ n ih =>
    rw [pow_succ, form_mul (g := row A i) (natDegree_row_pow A n i) natDegree_linear_le, ih, pow_succ, form_eq]
    simp [row, veronese, mulVec, dotProduct]

theorem matrix_mulVec (v) : matrix A n *ᵥ veronese n v = veronese n (A *ᵥ v) := funext fun m => by
  have := form_mul (natDegree_row_pow A (n - m) 0) (natDegree_row_pow A m 1) v
  rwa [Nat.sub_add_cancel m.is_le, form_row_pow, form_row_pow, form_eq] at this

theorem trace_matrix : (matrix A n).trace = character A.trace A.det n := by
  let g (i m : ℕ) := (row A 0 ^ i * row A 1 ^ m).coeff m
  have left i : g i 0 = A 0 0 ^ i := by simp [g, row, coeff_zero_eq_eval_zero]
  have right m : g 0 m = A 1 1 ^ m := by
    simpa [g, row] using coeff_pow_of_natDegree_le (p := row A 1) (m := m) natDegree_linear_le
  have step i m : g (i + 1) (m + 1) = A 0 0 * g i (m + 1) + A 1 1 * g (i + 1) m - A.det * g i m := by
    have : row A 0 ^ (i + 1) * row A 1 ^ (m + 1) = C (A 0 0) * (row A 0 ^ i * row A 1 ^ (m + 1)) +
        C (A 1 1) * (X * (row A 0 ^ (i + 1) * row A 1 ^ m)) - C A.det * (X * (row A 0 ^ i * row A 1 ^ m)) := by
      simp only [row, det_fin_two, map_sub, map_mul]; ring
    simp only [g, this, coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul]
  have eq : (matrix A n).trace = ∑ x ∈ antidiagonal n, g x.2 x.1 := by rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range]; rfl
  rw [eq]; clear eq; clear_value g
  induction n using Nat.twoStepInduction with
  | zero => simp [left, character]
  | one => simp [Nat.sum_antidiagonal_succ, left, right, character, trace_fin_two]
  | more n a b =>
    have c := b
    rw [Nat.sum_antidiagonal_succ] at b
    rw [Nat.sum_antidiagonal_succ'] at c
    rw [Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ', character, ← a]
    simp only [left, right, step, sum_sub_distrib, sum_add_distrib, ← mul_sum] at b c ⊢
    linear_combination A 0 0 * b + A 1 1 * c - character A.trace A.det (n + 1) * trace_fin_two A

variable [CharZero k]

theorem ext_veronese {M M' : Matrix (Fin (n + 1)) (Fin (n + 1)) k} (h : ∀ v, M *ᵥ veronese n v = M' *ᵥ veronese n v) : M = M' :=
  funext fun i => sub_eq_zero.1 <| eq_zero_of_forall_index_sum_mul_pow_eq_zero (f := fun l : Fin (n + 1) => (l.1 : k))
    (Nat.cast_injective.comp Fin.val_injective) fun l => by
      simpa [mulVec, dotProduct, veronese, sub_mul, sub_eq_zero] using congrFun (h ![1, l.1]) i

def hom : Matrix (Fin 2) (Fin 2) k →* Matrix (Fin (n + 1)) (Fin (n + 1)) k where
  toFun A := matrix A n
  map_one' := ext_veronese n fun v => by simp only [matrix_mulVec, one_mulVec]
  map_mul' A B := ext_veronese n fun v => by simp only [matrix_mulVec, ← mulVec_mulVec]

theorem isTrace {G : Type} [Group G] (ρ : G →* Matrix (Fin 2) (Fin 2) k) :
    Character.IsTrace ⊤ (character (fun g => (ρ g).trace) (fun g => (ρ g).det) n) := by
  refine ⟨by simp, _, ((hom n).comp ρ).comp (Subgroup.subtype ⊤), fun g => .trans ?_ (trace_matrix (ρ g) n).symm⟩
  induction n using Nat.twoStepInduction <;> simp [character, *]

end FontaineMazurTheory.Local.Parameters.Symmetric
