import Gln.GaussianModel.RankTwo.Points.Grid.ExplicitRing

namespace RankTwoForms.Points.Grid
open Submodule Polynomial Finset

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {l m k w θ : ℕ} {t u x y f g : A} {π : R} {I : Submodule R A} {O : Subalgebra R A}
  {J : Submodule O A} {q : R[X]}

variable (I) in
def stabiliser : Subalgebra R A := (I / I).toSubalgebra (fun _ h => by simpa) fun _ _ h k _ m => by rw [mul_assoc]; exact h _ (k _ m)

variable (O I) in
def core : Submodule O A := ⟨(I / O.toSubmodule).toAddSubmonoid, fun g f h g' m => by
  convert h _ (O.mul_mem g.2 m) using 1; change g.1 * f * g' = _; ring⟩

theorem mul_mem_module (h : g ∈ O) (m : f ∈ J) : g * f ∈ J := J.smul_mem ⟨g, h⟩ m

theorem pow_mul_pow_eq_sum (h : t * (y - x) = algebraMap R A π) (le : k ≤ w) :
    t ^ w * y ^ k = ∑ j ∈ range (k + 1), (k.choose j : R) • π ^ j • (t ^ (w - j) * x ^ (k - j)) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' le
  rw [pow_add, mul_assoc, ← mul_pow, show t * y = algebraMap R A π + t * x by linear_combination h, add_pow, mul_sum]
  refine sum_congr rfl fun j m => ?_
  simp only [Nat.add_sub_assoc (mem_range_succ_iff.1 m), Algebra.smul_def, map_pow, map_natCast]; ring

theorem sub_mem_of_terms (h : t * (y - x) = algebraMap R A π) (o : y ∈ O) (m : ∀ i j, i + j + 1 = w → π ^ (j + 1) • t ^ i ∈ J) {i j} (e : i + j = w)
    (le : k ≤ i) : π ^ j • (t ^ i * (x ^ k - y ^ k)) ∈ J := by
  induction k generalizing i j with
  | zero => simp
  | succ k ih =>
    obtain _ | i := i; omega
    convert J.sub_mem (J.sub_mem (mul_mem_module o (ih e (by omega))) (@ih i (j + 1) (by omega) (by omega)))
      (mul_mem_module (O.pow_mem o k) (m i j (by omega))) using 1
    simp only [Algebra.smul_def, map_pow, pow_succ _ j]; rw [map_mul, map_pow]; linear_combination -(algebraMap R A π ^ j * t ^ i * x ^ k) * h

theorem mem_of_terms (h : t * (y - x) = algebraMap R A π) (o : y ∈ O) (m : ∀ i j, i + j + 1 = w → π ^ (j + 1) • t ^ i ∈ J) {i j} (e : i + j = w)
    (le : k ≤ i) (first : π ^ j • t ^ i ∈ J) : π ^ j • (t ^ i * x ^ k) ∈ J := by
  convert J.add_mem (sub_mem_of_terms h o m e le) (mul_mem_module (O.pow_mem o k) first) using 1
  simp only [Algebra.smul_def]; ring

theorem monomial_mem (i) {a b} (h : a ≤ l * i) (k : b ≤ m * i) : t ^ i * u ^ a * x ^ b ∈ functions R l m t u x := mem_ring i h k

variable (l m θ t u x π I) in
structure IsModulus : Prop where
  rel : t * (u ^ l - x ^ m) = algebraMap R A π
  le : functions R l m t u x ≤ stabiliser I
  pow : π ^ θ • 1 ∈ I

namespace IsModulus
variable (H : IsModulus l m θ t u x π I)
include H

theorem smul_mem (le : θ ≤ k) (h : g ∈ stabiliser I) : π ^ k • g ∈ I := by
  simpa [smul_smul, pow_sub_mul_pow _ le] using I.smul_mem (π ^ (k - θ)) (h _ H.pow)

theorem adjoin_le (h : u ∈ stabiliser I) : Algebra.adjoin R {t, u} ≤ stabiliser I := by
  have := H.le (monomial_mem 1 (l * 1).zero_le (m * 1).zero_le)
  rw [pow_zero, pow_zero, mul_one, mul_one, pow_one] at this
  exact Algebra.adjoin_le (by rintro _ (rfl | rfl); exacts [this, h])

theorem mul_mem (h : f ∈ functions R l m t u x) (k : g ∈ ring R l m 0 t u x ⊔ I) : f * g ∈ ring R l m 0 t u x ⊔ I := by
  obtain ⟨a, p, b, q, rfl⟩ := mem_sup.1 k
  exact mem_sup.2 ⟨f * a, mem_functions.1 (Subalgebra.mul_mem _ h (mem_functions.2 p)), f * b, H.le h b q, (mul_add f a b).symm⟩

variable [Nontrivial R] (hu : u ∈ stabiliser I) (o : q.Monic) (z : aeval u q ∈ I)
include hu o z

theorem pow_mem_core (le : q.natDegree + l * θ ≤ 2 * l * k) : t ^ k ∈ core (ring R l m 0 t u x ⊔ I) (Algebra.adjoin R {t, u}) := by
  intro g h; rw [Algebra.adjoin_eq_span] at h
  refine (span_le (p := .comap (.mulLeft R (t ^ k)) (ring R l m 0 t u x ⊔ I))).2 (fun g h => ?_) h
  obtain ⟨i, a, rfl⟩ := (Submonoid.mem_closure_pair ..).1 h
  change _ * _ ∈ ring R l m 0 t u x ⊔ I
  rw [← mul_assoc, ← pow_add, ← aeval_X_pow (R := R) u, ← modByMonic_add_div (X ^ a) q, map_add, mul_add, mul_comm q, map_mul]
  have le : q.natDegree + l * θ ≤ 2 * l * (k + i) := le.trans (by gcongr; simp)
  generalize k + i = w at le
  refine add_mem (below_le (U := .comap (.mulLeft R (t ^ w)) (ring R l m 0 t u x ⊔ I)) (fun a lt => ?_)
    (aeval_mem_below ((degree_modByMonic_lt _ o).trans_le degree_le_natDegree))) <| mem_sup_right <|
      H.adjoin_le hu (pow_mem (Algebra.subset_adjoin (by simp)) w) _ (Algebra.adjoin_singleton_le hu (aeval_mem_adjoin_singleton R u) _ z)
  change _ * _ ∈ ring R l m 0 t u x ⊔ I
  obtain s | s := le_total a (l * w)
  · rw [← mul_one (_ * _), ← pow_zero x]; exact mem_sup_left (mem_ring w s (by simp))
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le s
  rw [pow_add, pow_mul, ← mul_assoc, pow_mul_pow_eq_sum H.rel le_rfl, sum_mul]
  refine Submodule.sum_mem _ fun j h => ?_
  rw [smul_mul_assoc, smul_mul_assoc, mul_right_comm, ← pow_mul]; refine Submodule.smul_mem _ _ ?_
  obtain s | s := le_total j θ
  · exact mem_sup_left (Submodule.smul_mem _ _ (mem_ring _ (by have := Nat.sub_add_cancel (mem_range_succ_iff.1 h); nlinarith) le_rfl))
  refine mem_sup_right (H.smul_mem s ?_)
  convert Subalgebra.mul_mem _ (pow_mem hu a) (H.le (monomial_mem (w - j) (Nat.zero_le _) le_rfl)) using 1; ring

theorem mul_mem_core (le : q.natDegree + l * θ ≤ 2 * l * k) (lt : k + θ < w) (h : f ∈ below R x (m * w + 1)) :
    t ^ w * f ∈ core (ring R l m 0 t u x ⊔ I) (Algebra.adjoin R {t, u}) := by
  obtain _ | w := w; omega
  have terms i j (e : i + j = w) : π ^ j • t ^ i ∈ core (ring R l m 0 t u x ⊔ I) (Algebra.adjoin R {t, u}) := by
    obtain s | s := le_total j θ
    · exact smul_of_tower_mem _ _ (H.pow_mem_core hu o z (le.trans (by gcongr; omega)))
    intro g h; rw [smul_mul_assoc]
    exact mem_sup_right (H.smul_mem s (H.adjoin_le hu (Subalgebra.mul_mem _ (pow_mem (Algebra.subset_adjoin (by simp)) i) h)))
  refine below_le (U := .comap (.mulLeft R (t ^ (w + 1))) ((core (ring R l m 0 t u x ⊔ I) (Algebra.adjoin R {t, u})).restrictScalars R)) (fun b s g h => ?_) h
  obtain ⟨a, c, ha, s', rfl⟩ : ∃ a c, a ≤ w ∧ c ≤ m * 1 ∧ b = m * a + c := by
    obtain h | h := le_or_gt (m * w) b
    · exact ⟨w, b - m * w, by grind⟩
    exact ⟨b / m, b % m, Nat.div_le_of_le_mul h.le, by simpa using (Nat.mod_lt b (y := m) (by nlinarith)).le, (Nat.div_add_mod ..).symm⟩
  change t ^ (w + 1) * _ * g ∈ _
  convert H.mul_mem (monomial_mem 1 (Nat.zero_le _) s') (mem_of_terms H.rel (pow_mem (Algebra.subset_adjoin (by simp)) l)
    (fun i j => terms i (j + 1)) (add_zero w) ha (terms w 0 rfl) g h) using 1
  simp; ring

end IsModulus
end RankTwoForms.Points.Grid
