import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.Tactic.Module

noncomputable section
namespace SteinbergRankThree.Half.Vertex
open Submodule MvPolynomial Set

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {U V W : Submodule K A} {r : ℕ}

theorem sup_pow_le (U V : Submodule K A) (n : ℕ) : (U ⊔ V) ^ (n + 1) ≤ U * (U ⊔ V) ^ n ⊔ V ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [pow_succ' _ (n + 1), Submodule.sup_mul]
    refine sup_le le_sup_left ((mul_le_mul' le_rfl h).trans ?_)
    rw [Submodule.mul_sup, ← pow_succ', mul_left_comm, pow_succ' (U ⊔ V)]
    exact sup_le_sup_right (mul_le_mul' le_rfl (mul_le_mul' le_sup_right le_rfl)) _

theorem sup_pow_two_mul (a : U ≤ W) (b : V ≤ W) (n : ℕ) : (U ⊔ V) ^ (2 * n) ≤ (U ^ n ⊔ V ^ n) * W ^ n := by
  have k {U V : Submodule K A} (a : U ≤ W) (b : V ≤ W) {i j} (e : i + j = 2 * n) (l : n ≤ i) : U ^ i * V ^ j ≤ U ^ n * W ^ n := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le l
    rw [pow_add, mul_assoc]; refine mul_le_mul' le_rfl ?_
    rw [show n = i + j by omega, pow_add]; exact mul_le_mul' (pow_le_pow_left' a _) (pow_le_pow_left' b _)
  rw [← Submodule.add_eq_sup, (Commute.all U V).add_pow', Submodule.sup_mul]
  refine Finset.sum_induction _ (· ≤ _) (fun _ _ => sup_le) bot_le fun i m => ?_
  rw [Finset.mem_antidiagonal] at m
  rw [nsmul_eq_self (Nat.choose_pos (by omega)).ne']
  obtain l | l := le_total n i.1
  · exact le_sup_of_le_left (k a b m l)
  · rw [mul_comm (U ^ i.1)]; exact le_sup_of_le_right (k b a (by omega) (by omega))

def Reduces (U W : Submodule K A) : Prop := U ≤ W ∧ ∃ d : ℕ, W ^ (d + 1) ≤ U * W ^ d

theorem Reduces.pow (h : Reduces U W) : ∃ d : ℕ, ∀ n, W ^ (d + n) ≤ U ^ n * W ^ d := by
  refine h.2.imp fun d h n => ?_
  induction n with
  | zero => simp
  | succ n k => calc
      _ = W ^ (d + n) * W := by ring
      _ ≤ U ^ n * W ^ (d + 1) := (mul_le_mul' k le_rfl).trans_eq (by ring)
      _ ≤ _ := (mul_le_mul' le_rfl h).trans_eq (by ring)

theorem Reduces.trans (a : Reduces U V) (b : Reduces V W) : Reduces U W := by
  obtain ⟨⟨e, k⟩, d, h⟩ := And.intro a.2 b.pow
  exact ⟨a.1.trans b.1, d + e, (h (e + 1)).trans <|
    (mul_le_mul' (k.trans (mul_le_mul' le_rfl (pow_le_pow_left' b.1 e))) le_rfl).trans_eq (by ring)⟩

variable (K) in
def lin (u : Fin r → A) : Submodule K A := 1 ⊔ span K (range u)

theorem one_le_lin (u : Fin r → A) : 1 ≤ lin K u := le_sup_left
theorem mem_lin (u : Fin r → A) (i) : u i ∈ lin K u := mem_sup_right (subset_span ⟨i, rfl⟩)
theorem lin_le {u : Fin r → A} (o : 1 ≤ W) (h : ∀ i, u i ∈ W) : lin K u ≤ W := sup_le o (span_le.2 (range_subset_iff.2 h))

theorem lin_two (u : Fin 2 → A) : lin K u = 1 ⊔ (K ∙ u 0 ⊔ K ∙ u 1) := by
  rw [lin, ← span_union]; congr 2; ext; simp [Fin.exists_fin_two, eq_comm, or_comm]

theorem Reduces.power {s u : Fin 2 → A} (h : Reduces (lin K s) W) {q : ℕ} (k : ∀ i, u i - s i ^ (q + 1) ∈ W ^ q) :
    Reduces (lin K u) (W ^ (q + 1)) := by
  have o := (one_le_lin s).trans h.1
  have m {a b : ℕ} (l : a ≤ b) := pow_le_pow_right' o l
  have w (i) := h.1 (mem_lin s i)
  have w' (i) := (span_singleton_le_iff_mem _ _).2 (w i)
  refine ⟨lin_le (m (Nat.zero_le _)) fun i => by simpa using add_mem (m q.le_succ (k i)) (pow_mem_pow _ (w i) (q + 1)), ?_⟩
  obtain ⟨d, e⟩ := h.pow
  have a (i) : (K ∙ s i) ^ (q + 1) ≤ lin K u ⊔ W ^ q := by
    rw [span_pow, singleton_pow, span_singleton_le_iff_mem]
    simpa using sub_mem_sup (mem_lin (K := K) u i) (k i)
  have b : lin K s ^ (2 * q + 1 + 1) ≤ W ^ (2 * q + 1) ⊔ lin K u * W ^ (q + 1) := by
    rw [lin_two s]; refine (sup_pow_le ..).trans (sup_le ?_ ?_)
    · rw [← lin_two, one_mul]; exact le_sup_of_le_left (pow_le_pow_left' h.1 _)
    · refine (sup_pow_two_mul (w' 0) (w' 1) (q + 1)).trans ((mul_le_mul' (sup_le (a 0) (a 1)) le_rfl).trans_eq ?_)
      simp only [← Submodule.add_eq_sup]; ring
  have c (j) : W ^ (d + 2 * q + 1 + j) ≤ W ^ (d + 2 * q + 1) ⊔ lin K u * W ^ (d + q + j) := by
    induction j with
    | zero => exact le_sup_left
    | succ j i => calc
        _ = W ^ (d + (2 * q + 1 + 1)) * W ^ j := by ring
        _ ≤ W ^ (d + 2 * q + 1 + j) ⊔ lin K u * W ^ (d + q + (j + 1)) :=
          (mul_le_mul' ((e _).trans (mul_le_mul' b le_rfl)) le_rfl).trans_eq (by simp only [← Submodule.add_eq_sup]; ring)
        _ ≤ _ := sup_le (i.trans (sup_le_sup_left (mul_le_mul' le_rfl (m (by omega))) _)) le_sup_right
  refine ⟨d + 2, ?_⟩
  rw [← pow_mul, ← pow_mul]
  refine (m (by nlinarith)).trans ((c (d * q + q + 2)).trans (sup_le ?_ (mul_le_mul' le_rfl (m (by nlinarith)))))
  exact le_mul_of_one_le_of_le (one_le_lin u) (m (by nlinarith))

theorem homogeneous_mem {u : Fin r → A} {a : Fin r → K} {v : A} (w : v ∈ W) (l : ∀ i, u i ∈ W) (m : ∀ i, u i - a i • v ∈ U) {d P}
    (h : P ∈ homogeneousSubmodule (Fin r) K d) : aeval u P ∈ W ^ d ∧ v * aeval u P - eval a P • v ^ (d + 1) ∈ U * W ^ d := by
  rw [← homogeneousSubmodule_one_pow, homogeneousSubmodule_one_eq_span_X, span_pow] at h
  induction h using span_induction with
  | zero => simp
  | add _ _ _ _ x y => exact ⟨by simpa using add_mem x.1 y.1, by simpa only [map_add, mul_add, add_smul, add_sub_add_comm] using add_mem x.2 y.2⟩
  | smul c _ _ x => exact ⟨by simpa using smul_mem _ c x.1, by simpa [smul_sub, mul_smul] using smul_mem _ c x.2⟩
  | mem P h =>
    induction d generalizing P with
    | zero => obtain rfl : P = 1 := h; exact ⟨by simpa only [map_one, pow_zero] using one_le.1 le_rfl, by simp⟩
    | succ d i =>
      obtain ⟨P, h, _, ⟨j, rfl⟩, rfl⟩ := h
      obtain ⟨x, y⟩ := i P h
      refine ⟨by simpa [pow_succ] using Submodule.mul_mem_mul x (l j), ?_⟩
      have y := Submodule.mul_mem_mul y (l j)
      rw [mul_assoc, ← pow_succ] at y
      convert add_mem y (smul_mem _ (eval a P) (Submodule.mul_mem_mul (m j) (pow_mem_pow _ w (d + 1)))) using 1
      simp only [map_mul, aeval_X, eval_X, Algebra.smul_def]; ring

variable [Infinite K]

theorem exists_reduces_succ {u : Fin (r + 1) → A} (h : ¬AlgebraicIndependent K u) : ∃ s : Fin r → A, Reduces (lin K s) (lin K u) := by
  simp only [algebraicIndependent_iff, not_forall] at h
  obtain ⟨P, e, n⟩ := h
  have t : homogeneousComponent P.totalDegree P ≠ 0 := by
    obtain ⟨α, m, k⟩ := P.support.exists_mem_eq_sup (by simpa) fun s => s.sum fun _ e => e
    exact ne_zero_iff.2 ⟨α, by rwa [coeff_homogeneousComponent, ite_eq_left (show α.degree = P.totalDegree from k.symm), ← mem_support_iff]⟩
  obtain ⟨a, z⟩ : ∃ a, eval a (X 0 * homogeneousComponent P.totalDegree P) ≠ 0 := by
    by_contra! c; exact mul_ne_zero (X_ne_zero 0) t (MvPolynomial.funext fun a => (c a).trans (map_zero _).symm)
  rw [map_mul, eval_X, mul_ne_zero_iff] at z
  obtain ⟨v, w, z'⟩ : ∃ v ∈ lin K u, a 0 • v = u 0 := ⟨_, smul_mem _ (a 0)⁻¹ (mem_lin u 0), smul_inv_smul₀ z.1 _⟩
  refine ⟨fun i => u i.succ - a i.succ • v, ?_⟩
  set U := lin K fun i : Fin r => u i.succ - a i.succ • v
  set W := lin K u
  have l : U ≤ W := lin_le (one_le_lin u) fun i => sub_mem (mem_lin u _) (smul_mem _ _ w)
  have m (i) : u i - a i • v ∈ U := Fin.cases (by simp [z']) (mem_lin fun i : Fin r => u i.succ - a i.succ • v) i
  have k (d) := homogeneous_mem w (mem_lin u) m (homogeneousComponent_mem d P)
  have s : U ⊔ K ∙ v = W := (sup_le l (by simpa)).antisymm <| lin_le (le_sup_of_le_left (one_le_lin _)) fun i => by
    simpa using add_mem_sup (m i) (smul_mem _ (a i) (mem_span_singleton_self (R := K) v))
  have c := sup_pow_le U (K ∙ v) P.totalDegree
  rw [s] at c
  refine ⟨l, _, c.trans (sup_le le_rfl ?_)⟩
  rw [span_pow, singleton_pow, span_singleton_le_iff_mem, ← smul_mem_iff _ z.2]
  refine (sub_mem_iff_right _ ?_).1 (k P.totalDegree).2
  rw [← sum_homogeneousComponent P, Finset.sum_range_succ, map_add, map_sum] at e
  rw [eq_neg_of_add_eq_zero_right e, mul_neg, Finset.mul_sum]
  refine neg_mem (sum_mem fun i m => ?_)
  exact le_mul_of_one_le_of_le (one_le_lin _) (pow_le_pow_right' (one_le_lin u) (Finset.mem_range.1 m)) 
    ((pow_succ' W i).ge (Submodule.mul_mem_mul w (k i).1))

theorem exists_reduces (h : ∀ r (u : Fin r → A), AlgebraicIndependent K u → r ≤ 2) (f : W.FG) (o : 1 ≤ W) :
    ∃ s : Fin 2 → A, Reduces (lin K s) W := by
  obtain ⟨r, u, rfl⟩ : ∃ r, ∃ u : Fin (r + 2) → A, lin K u = W := by
    obtain ⟨r, u, e⟩ := fg_iff_exists_fin_generating_family.1 f
    exact ⟨r, Fin.cons 0 (Fin.cons 0 u), by simpa only [lin, Fin.range_cons, span_insert_zero, e, sup_eq_right]⟩
  clear f o
  induction r with
  | zero => exact ⟨u, le_rfl, 0, by simp⟩
  | succ r i =>
    obtain ⟨v, k⟩ := exists_reduces_succ (K := K) (u := u) fun k => by have := h _ _ k; omega
    exact (i v).imp fun _ h => h.trans k

end SteinbergRankThree.Half.Vertex
