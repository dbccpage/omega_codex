import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

namespace FormsAsCovers.Summit.Products.Steps

open Finset

variable {C M M' : Type*} [CommRing C] [Algebra ℚ C] [AddCommGroup M] [Module C M] [Module ℚ M] [IsScalarTower ℚ C M]
  [AddCommGroup M'] [Module C M'] [Module ℚ M'] [IsScalarTower ℚ C M']

structure Pencil (x y : C) (V : ℕ → Submodule ℚ M) : Prop where
  left {n v} : v ∈ V n → x • v ∈ V (n + 1)
  right {n v} : v ∈ V n → y • v ∈ V (n + 1)
  onto {n v} : v ∈ V (n + 2) → ∃ a ∈ V (n + 1), ∃ b ∈ V (n + 1), x • a + y • b = v
  exact {n a b} : a ∈ V (n + 1) → b ∈ V (n + 1) → x • a = y • b → ∃ c ∈ V n, y • c = a ∧ x • c = b

variable {x y : C} {V : ℕ → Submodule ℚ M} {V' : ℕ → Submodule ℚ M'} {n k : ℕ} {v : M}

def point (x y : C) (j : ℕ) : C := y - j * x

structure Steady (x y : C) (V N : ℕ → Submodule ℚ M) : Prop where
  left {n : ℕ} {v : M} : v ∈ V n → x • v ∈ V (n + 1)
  right {n : ℕ} {v : M} : v ∈ V n → y • v ∈ V (n + 1)
  onto {n : ℕ} {v : M} : v ∈ V (n + 2) → ∃ a ∈ V (n + 1), ∃ b ∈ V (n + 1), x • a + y • b = v
  into {j n : ℕ} {a b : M} : a ∈ V (n + 1) → b ∈ V (n + 1) → x • a - point x y j • b ∈ N (n + 2) → ∃ c ∈ V n, a - point x y j • c ∈ N (n + 1)

omit [Algebra ℚ C] [IsScalarTower ℚ C M] in
theorem point_smul (j : ℕ) (v : M) : point x y j • v = y • v - j • x • v := by
  rw [point, sub_smul, mul_smul, Nat.cast_smul_eq_nsmul]

theorem Pencil.steady (h : Pencil x y V) (h' : Pencil x y V') (f : M' →ₗ[C] M) (m : ∀ {n v}, v ∈ V' n → f v ∈ V n) :
    Steady x y V fun n => (V' n).map (f.restrictScalars ℚ) where
  left := h.left
  right := h.right
  onto := h.onto
  into {j n a b} p q := by
    rintro ⟨u, k, e⟩
    obtain ⟨s, hs, t, ht, rfl⟩ := h'.onto k
    simp only [LinearMap.restrictScalars_apply, map_add, map_smul, point_smul] at e
    obtain ⟨c, hc, e₁, e₂⟩ := h.exact (sub_mem (add_mem p (nsmul_mem q j)) (m hs)) (add_mem q (m ht)) (by linear_combination (norm := module) -e)
    refine ⟨c, hc, s + j • t, add_mem hs (nsmul_mem ht j), ?_⟩
    simp only [LinearMap.restrictScalars_apply, map_add, map_nsmul, point_smul, e₁, e₂]; module

namespace Steady

variable {N : ℕ → Submodule ℚ M} (h : Steady x y V N)
include h

section
omit [Algebra ℚ C] [IsScalarTower ℚ C M]

theorem point_mem (j) (m : v ∈ V n) : point x y j • v ∈ V (n + 1) := by
  rw [point_smul]; exact sub_mem (h.right m) (nsmul_mem (h.left m) j)

theorem pow_mem (k) (m : v ∈ V n) : x ^ k • v ∈ V (n + k) := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ', mul_smul]; exact h.left ih

theorem prod_mem (s : Finset ℕ) (m : v ∈ V n) : (∏ j ∈ s, point x y j) • v ∈ V (n + #s) := by
  induction s using Finset.induction_on with
  | empty => simpa
  | insert j s k ih => rw [prod_insert k, mul_smul, card_insert_of_notMem k]; exact h.point_mem j ih

theorem into_pow {j a b} (p : a ∈ V (n + 1)) (q : b ∈ V (n + k)) (e : x ^ k • a - point x y j • b ∈ N (n + k + 1)) :
    ∃ c ∈ V n, a - point x y j • c ∈ N (n + 1) := by
  induction k generalizing b with
  | zero => exact ⟨b, q, by simpa using e⟩
  | succ k ih =>
    rw [pow_succ', mul_smul] at e
    obtain ⟨c, hc, e⟩ := h.into (n := n + k) (add_right_comm n 1 k ▸ h.pow_mem k p) q e
    exact ih hc e

theorem onto_pow (j) (m : v ∈ V (n + k + 1)) : ∃ a ∈ V (n + 1), ∃ b ∈ V (n + k), x ^ k • a + point x y j • b = v := by
  induction k generalizing v with
  | zero => exact ⟨v, m, 0, zero_mem _, by simp⟩
  | succ k ih =>
    obtain ⟨a, p, b, q, rfl⟩ := h.onto (n := n + k) m
    obtain ⟨s, hs, t, ht, e⟩ := ih (add_mem p (nsmul_mem q j))
    refine ⟨s, hs, x • t + b, add_mem (h.left ht) q, ?_⟩
    unfold point at *; linear_combination (norm := module) x • e

end

theorem exists_sum (s : Finset ℕ) (m : v ∈ V (n + k + #s)) :
    ∃ a : ℕ → M, (∀ j, a j ∈ V (n + 1)) ∧ ∃ b ∈ V (n + k), ∑ j ∈ s, (∏ i ∈ s.erase j, point x y i) • x ^ k • a j + (∏ j ∈ s, point x y j) • b = v := by
  induction s using Finset.induction_on generalizing v with
  | empty => exact ⟨0, by simp, v, m, by simp⟩
  | insert j s js ih =>
    rw [card_insert_of_notMem js] at m
    obtain ⟨u, hu, w, hw, rfl⟩ := h.onto_pow (n := n) (k := k + #s) j (by rwa [← add_assoc])
    have key (t : Finset ℕ) (jt : j ∉ t) : ∃ c : ℚ, ∃ z ∈ V (n + k + #t), x ^ (k + #t) • u = (∏ i ∈ t, point x y i) • x ^ k • c • u + point x y j • z := by
      induction t using Finset.induction_on with
      | empty => exact ⟨1, 0, zero_mem _, by simp⟩
      | insert i t it ih =>
        obtain ⟨c, z, hz, e⟩ := ih fun m => jt (mem_insert_of_mem m)
        have ne : (j - i : ℚ) ≠ 0 := sub_ne_zero.2 (mod_cast fun e => jt (by simp [e]))
        have inv : algebraMap ℚ C (j - i : ℚ)⁻¹ * (j - i) = 1 := by simpa using congrArg (algebraMap ℚ C) (inv_mul_cancel₀ ne)
        rw [card_insert_of_notMem it, prod_insert it]
        refine ⟨(j - i : ℚ)⁻¹ * c, x • z - (j - i : ℚ)⁻¹ • (∏ i ∈ t, point x y i) • x ^ k • c • u, sub_mem (h.left hz) (Submodule.smul_mem _ _ ?_), ?_⟩
        · convert h.prod_mem t (h.pow_mem k (Submodule.smul_mem _ c hu)) using 2; ring
        · rw [← add_assoc, pow_succ', mul_smul x, e]
          simp only [← algebraMap_smul C (M := M) (_ : ℚ), map_mul]
          generalize ∏ i ∈ t, point x y i = p
          unfold point; linear_combination (norm := module) (-inv) • (x * p * x ^ k * algebraMap ℚ C c) • u
    obtain ⟨c, z, hz, e⟩ := key s js
    obtain ⟨a, ha, b, hb, f⟩ := ih (add_mem hz (by rwa [add_assoc] : w ∈ V (n + k + #s)))
    refine ⟨Function.update a j (c • u), fun i => ?_, b, hb, ?_⟩
    · rw [Function.update_apply]; split; exacts [Submodule.smul_mem _ _ hu, ha i]
    have : ∑ i ∈ s, (∏ l ∈ (insert j s).erase i, point x y l) • x ^ k • Function.update a j (c • u) i =
        point x y j • ∑ i ∈ s, (∏ l ∈ s.erase i, point x y l) • x ^ k • a i := by
      rw [smul_sum]; refine sum_congr rfl fun i m => ?_
      have ne := ne_of_mem_of_not_mem m js
      rw [erase_insert_of_ne ne.symm, prod_insert (by simp [js]), Function.update_of_ne ne, mul_smul]
    rw [sum_insert js, erase_insert js, prod_insert js, this, Function.update_self, e]
    linear_combination (norm := module) point x y j • f

theorem of_sum {s : Finset ℕ} {a : ℕ → M} {b j} (ha : ∀ j, a j ∈ V (n + 1)) (hb : b ∈ V (n + k)) (js : j ∈ s)
    (e : ∑ j ∈ s, (∏ i ∈ s.erase j, point x y i) • x ^ k • a j + (∏ j ∈ s, point x y j) • b ∈ N (n + k + #s)) :
    ∃ c ∈ V n, a j - point x y j • c ∈ N (n + 1) := by
  have key (t : Finset ℕ) (jt : j ∉ t) {l u z} (hu : u ∈ V (l + 1)) (hz : z ∈ V (l + #t)) (e : (∏ i ∈ t, point x y i) • u - point x y j • z ∈ N (l + #t + 1)) :
      ∃ c ∈ V l, u - point x y j • c ∈ N (l + 1) := by
    induction t using Finset.induction_on generalizing z with
    | empty => exact ⟨z, hz, by simpa using e⟩
    | insert i t it ih =>
      have ne : (j - i : ℚ) ≠ 0 := sub_ne_zero.2 (mod_cast fun e => jt (by simp [e]))
      have inv : algebraMap ℚ C (j - i : ℚ)⁻¹ * (j - i) = 1 := by simpa using congrArg (algebraMap ℚ C) (inv_mul_cancel₀ ne)
      rw [card_insert_of_notMem it] at hz e
      have p := add_right_comm l 1 #t ▸ h.prod_mem t hu
      obtain ⟨c, hc, e⟩ := h.into (j := j) p (Submodule.smul_mem _ (j - i : ℚ)⁻¹ (sub_mem hz p)) (by
        convert Submodule.smul_mem _ (j - i : ℚ)⁻¹ e using 1
        rw [prod_insert it]; simp only [← algebraMap_smul C (M := M) (_ : ℚ)]
        generalize ∏ i ∈ t, point x y i = p
        unfold point; linear_combination (norm := module) (-inv) • (x * p) • u)
      exact ih (fun m => jt (mem_insert_of_mem m)) hc e
  have card := card_erase_add_one js
  obtain ⟨c, hc, e⟩ := key (s.erase j) (notMem_erase j s) (l := n + k) (u := x ^ k • a j) (add_right_comm n 1 k ▸ h.pow_mem k (ha j))
    (z := -(∑ i ∈ s.erase j, (∏ l ∈ (s.erase j).erase i, point x y l) • x ^ k • a i + (∏ l ∈ s.erase j, point x y l) • b))
    (neg_mem (add_mem (sum_mem fun i m => by
      convert h.prod_mem _ (h.pow_mem k (ha i)) using 2; rw [← card_erase_add_one m]; ring) (h.prod_mem _ hb))) (by
    rw [add_assoc (n + k), card]; convert e using 1
    rw [← add_sum_erase _ _ js, ← mul_prod_erase _ _ js, smul_neg, sub_neg_eq_add, smul_add, smul_sum, mul_smul, add_assoc]
    congr 2; refine sum_congr rfl fun i m => ?_
    rw [← mul_smul (point x y j), erase_right_comm, mul_prod_erase _ _ (mem_erase.2 ⟨(mem_erase.1 m).1.symm, js⟩)])
  exact h.into_pow (ha j) hc e

end Steady

end FormsAsCovers.Summit.Products.Steps
