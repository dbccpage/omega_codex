import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic

namespace RankTwoForms.Points.Grid
open Submodule Polynomial

variable {R A A' : Type} [CommRing R] [CommRing A] [Algebra R A] [CommRing A'] [Algebra R A'] {l m e e' : ℕ} {t u x f g : A}

variable (R l m e t u x) in
def ring : Submodule R A := span R {f | ∃ i a b, a ≤ l * (i + e) ∧ b ≤ m * (i + e) ∧ f = t ^ i * u ^ a * x ^ b}

theorem mem_ring (i) {a b} (h : a ≤ l * (i + e)) (k : b ≤ m * (i + e)) : t ^ i * u ^ a * x ^ b ∈ ring R l m e t u x := subset_span ⟨i, a, b, h, k, rfl⟩

theorem ring_le {U : Submodule R A} (h : ∀ i a b, a ≤ l * (i + e) → b ≤ m * (i + e) → t ^ i * u ^ a * x ^ b ∈ U) : ring R l m e t u x ≤ U :=
  span_le.2 fun _ ⟨i, a, b, p, q, r⟩ => r ▸ h i a b p q

theorem ring_mono (h : e ≤ e') : ring R l m e t u x ≤ ring R l m e' t u x := ring_le fun i _ _ p q => mem_ring i (p.trans (by gcongr)) (q.trans (by gcongr))

theorem mul_mem_ring (h : f ∈ ring R l m e t u x) (k : g ∈ ring R l m e' t u x) : f * g ∈ ring R l m (e + e') t u x := by
  refine ring_le (U := .comap (.mulRight R g) (ring R l m (e + e') t u x)) (fun i a b p q => ?_) h
  refine ring_le (U := .comap (.mulLeft R (t ^ i * u ^ a * x ^ b)) (ring R l m (e + e') t u x)) (fun i' a' b' p' q' => ?_) k
  change _ * _ ∈ ring R l m (e + e') t u x
  convert mem_ring (R := R) (t := t) (u := u) (x := x) (l := l) (m := m) (e := e + e') (i + i') (a := a + a') (b := b + b') (by linarith) (by linarith) using 1; ring

theorem map_ring (φ : A →ₐ[R] A') : (ring R l m e t u x).map φ.toLinearMap = ring R l m e (φ t) (φ u) (φ x) :=
  le_antisymm (map_le_iff_le_comap.2 <| ring_le fun i _ _ p q => by simpa using mem_ring i p q) (ring_le fun i _ _ p q => ⟨_, mem_ring i p q, by simp⟩)

theorem ring_swap : ring R m l e (-t) x u = ring R l m e t u x := by
  have (l m) (t u x : A) : ring R m l e (-t) x u ≤ ring R l m e t u x := ring_le fun i a b p q => by
    convert smul_mem _ ((-1 : R) ^ i) (mem_ring (R := R) (t := t) (u := u) (x := x) i q p) using 1
    rw [neg_pow t]; simp [Algebra.smul_def]; ring
  exact le_antisymm (this ..) (by simpa using this m l (-t) x u)

variable (R l m t u x) in
def functions : Subalgebra R A := (ring R l m 0 t u x).toSubalgebra
  (by simpa using mem_ring (R := R) (t := t) (u := u) (x := x) (e := 0) 0 (Nat.zero_le (l * _)) (Nat.zero_le (m * _))) fun _ _ => mul_mem_ring (e := 0) (e' := 0)

theorem mem_functions : f ∈ functions R l m t u x ↔ f ∈ ring R l m 0 t u x := .rfl

variable (R) in
def below (x : A) (d : ℕ) : Submodule R A := span R ((x ^ ·) '' Set.Iio d)

theorem pow_mem_below {a d} (h : a < d) : x ^ a ∈ below R x d := subset_span ⟨a, h, rfl⟩

theorem below_le {d} {U : Submodule R A} (h : ∀ a < d, x ^ a ∈ U) : below R x d ≤ U := span_le.2 (Set.image_subset_iff.2 h)

@[gcongr] theorem below_mono {d d'} (h : d ≤ d') : below R x d ≤ below R x d' := below_le fun _ l => pow_mem_below (l.trans_le h)

theorem aeval_mem_below {q : R[X]} {d : ℕ} (h : q.degree < d) : aeval x q ∈ below R x d := by
  simp only [aeval_def, eval₂_eq_sum, ← Algebra.smul_def]
  exact sum_mem fun a m => smul_mem _ _ (pow_mem_below (mod_cast (le_degree_of_mem_supp a m).trans_lt h))

theorem mem_below_of_monic [Nontrivial R] {q : R[X]} {d} (o : q.Monic) (z : aeval x q = 0) (l : q.natDegree ≤ d) (h : f ∈ Algebra.adjoin R {x}) :
    f ∈ below R x d := by
  obtain ⟨f, rfl⟩ := Algebra.adjoin_mem_exists_aeval R x h
  rw [← aeval_modByMonic_eq_self_of_root z]; exact aeval_mem_below ((degree_modByMonic_lt _ o).trans_le (degree_le_of_natDegree_le l))

theorem mem_below_of_pow [Nontrivial R] {c : R} {d} (z : (x - algebraMap R A c) ^ d = 0) (h : f ∈ Algebra.adjoin R {x}) : f ∈ below R x d :=
  mem_below_of_monic ((monic_X_sub_C c).pow d) (by simpa) (by simp [(monic_X_sub_C c).natDegree_pow]) h

theorem below_mem_ring (i) (h : f ∈ below R u (l * (i + e) + 1)) (k : g ∈ below R x (m * (i + e) + 1)) : t ^ i * f * g ∈ ring R l m e t u x :=
  below_le (U := .comap (.mulLeft R (t ^ i * f)) (ring R l m e t u x)) (fun b q => below_le (U := .comap (.mulRight R (x ^ b) ∘ₗ .mulLeft R (t ^ i)) (ring R l m e t u x))
    (fun _ p => mem_ring i (Nat.le_of_lt_succ p) (Nat.le_of_lt_succ q)) h) k

theorem mem_of_mul_eq_one [Module.Finite R A] {S : Subalgebra R A} (h : f ∈ S) (e : f * g = 1) : g ∈ S := by
  obtain ⟨q, o, z⟩ := IsIntegral.of_finite R g
  let _ : Invertible g := ⟨f, e, mul_comm f g ▸ e⟩
  have z : aeval f q.reverse = 0 := (eval₂_reverse_eq_zero_iff _ g q).2 z
  rw [← q.reverse.divX_mul_X_add, coeff_zero_reverse, o.leadingCoeff] at z
  have : g = -aeval f q.reverse.divX := by simp only [map_add, map_mul, aeval_X, map_one] at z; linear_combination g * z - aeval f q.reverse.divX * e
  exact this ▸ neg_mem (Algebra.adjoin_singleton_le h (aeval_mem_adjoin_singleton R f))

end RankTwoForms.Points.Grid
