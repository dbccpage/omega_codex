import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Roots
open Finset Polynomial Submodule

variable {R : Type} [CommRing R]

def content (f : R[X]) : Submodule ℤ R := span ℤ (.range f.coeff)

theorem coeff_mem (f : R[X]) (c) : f.coeff c ∈ content f := subset_span ⟨c, rfl⟩

theorem content_le {f : R[X]} {M} : content f ≤ M ↔ ∀ c, f.coeff c ∈ M := span_le.trans Set.range_subset_iff

@[simp] theorem content_one : content (1 : R[X]) = 1 :=
  le_antisymm (content_le.2 fun c => by rw [coeff_one]; split_ifs; exacts [one_le.1 le_rfl, zero_mem _]) (one_le.2 (by simpa using coeff_mem (1 : R[X]) 0))

theorem content_prod_le {ι : Type} (s : Finset ι) (p q : ι → R) : content (∏ i ∈ s, (C (p i) * X + C (q i))) ≤ ∏ i ∈ s, span ℤ {p i, q i} := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ h =>
    simp only [prod_cons, content_le, coeff_mul] at h ⊢
    refine fun c => sum_mem fun a _ => mul_mem_mul ?_ (h _)
    rw [coeff_add, coeff_C_mul_X, coeff_C]
    apply add_mem <;> split_ifs <;> first | exact zero_mem _ | exact subset_span (by simp)

theorem pow_mul_content_le (p q : R) {y : R[X]} {k} (h : y.natDegree ≤ k) :
    span ℤ {p, q} ^ (k + 1) * content y ≤ span ℤ {p, q} ^ k * content ((C p * X + C q) * y) := by
  set G := span ℤ {p, q} ^ k * content ((C p * X + C q) * y)
  have m {a b} (e : a + b = k) (c) : p ^ a * q ^ b * ((C p * X + C q) * y).coeff c ∈ G := by
    refine mul_mem_mul ?_ (coeff_mem _ _)
    rw [← e, _root_.pow_add]
    apply Submodule.mul_mem_mul <;> exact pow_mem_pow _ (subset_span (by simp)) _
  have step {a b} (e : a + b = k) (c) : p ^ (a + 1) * q ^ b * y.coeff c + p ^ a * q ^ (b + 1) * y.coeff (c + 1) ∈ G := by
    convert m e (c + 1) using 1; simp only [add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul]; ring
  have up (a) : ∀ b c, a + b = k + 1 → b ≤ c → p ^ a * q ^ b * y.coeff c ∈ G := by
    induction a with
    | zero => intro b c e l; simp [coeff_eq_zero_of_natDegree_lt (p := y) (n := c) (by omega)]
    | succ a i => exact fun b c e l => (G.add_mem_iff_left (i _ _ (by omega) (by omega))).1 (step (by omega) c)
  have down (c) : ∀ a b, a + b = k → c ≤ b → p ^ a * q ^ (b + 1) * y.coeff c ∈ G := by
    induction c with
    | zero => intro a b e _; simpa [_root_.pow_succ, mul_assoc] using m e 0
    | succ c i =>
      rintro a (_ | b) e l
      exacts [by omega, (G.add_mem_iff_right (i _ _ (by omega) (by omega))).1 (step e c)]
  clear_value G
  rw [span_insert, ← Submodule.add_eq_sup, add_pow, sum_mul]
  refine sum_induction _ (· ≤ G) (fun _ _ => sup_le) bot_le fun a l => ?_
  rw [mem_range_succ_iff] at l
  rw [natCast_eq_one (Nat.choose_pos l).ne', mul_one]
  simp only [content, span_pow, span_mul_span, Set.singleton_pow, Set.singleton_mul_singleton, span_le]
  rintro _ ⟨_, rfl, _, ⟨c, rfl⟩, rfl⟩
  obtain o | o := le_or_gt (k + 1 - a) c
  · exact up _ _ _ (by omega) o
  · rw [show k + 1 - a = k - a + 1 by omega]; exact down _ _ _ (by omega) (by omega)

theorem natDegree_prod_linear {n} (p q : Fin n → R) : (∏ i, (C (p i) * X + C (q i))).natDegree ≤ n :=
  (natDegree_prod_le ..).trans <| (sum_le_sum fun _ _ => natDegree_linear_le).trans (by simp)

theorem prod_le_content {n} (p q : Fin n → R) :
    ∏ i, span ℤ {p i, q i} ^ (i.1 + 1) ≤ (∏ i, span ℤ {p i, q i} ^ i.1) * content (∏ i, (C (p i) * X + C (q i))) := by
  induction n with
  | zero => simp
  | succ n h =>
    simp only [Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    grw [h (p ·.castSucc) (q ·.castSucc), mul_assoc, mul_comm (content _), pow_mul_content_le _ _ (natDegree_prod_linear ..), mul_assoc,
      mul_comm (_ + _)]

end SteinbergRankThree.Picard.Slices.Roots
