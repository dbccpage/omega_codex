import Gln.GaussianModel.Foundations.Slopes.TensorSlopes02

noncomputable section
namespace GaussianFoundations.Zeros.Binom
open Finset
variable {L : Lin} [World L] {S : Set Site} {X X' : ℕ → L.Sub Unit} {Y : L.Sub Unit} {N m n p q : ℕ} {l u v e : ℝ}

structure Layers (S : Set Site) (X : ℕ → L.Sub Unit) (N : ℕ) (l u e : ℝ) : Prop where
  zero : X 0 = ⊤
  bdl (i) : Bdl (X i)
  anti : Antitone X
  on (i) : On S (X i)
  rk_le (i) : rk (X i) - rk (X (i + 1)) ≤ u
  h1_le : ∀ i < N, h1 (X (i + 1)) (X i) (-(i * l)) ≤ e * u

def total (X X' : ℕ → L.Sub Unit) (s : ℕ) : L.Sub Unit := (range (s + 1)).sup fun i => X i ⊓ X' (s - i)

theorem h1_finsetSup {A B : ℕ → L.Sub Unit} (h : ∀ i, IsSubbundlePair (A i) (B i)) (w : ℝ) (s : Finset ℕ) :
    IsSubbundlePair (s.sup A) (s.sup B) ∧ h1 (s.sup A) (s.sup B) w ≤ ∑ i ∈ s, h1 (A i) (B i) w := by
  refine ⟨⟨Bdl.finsetSup fun i _ => (h i).1, Bdl.finsetSup fun i _ => (h i).2, sup_mono_fun fun i _ => (h i).3⟩, ?_⟩
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ k =>
    rw [sup_cons, sup_cons, sum_cons]
    grw [h1_sup_sup (h i) ⟨Bdl.finsetSup fun i _ => (h i).1, Bdl.finsetSup fun i _ => (h i).2, sup_mono_fun fun i _ => (h i).3⟩, k]

theorem sum_monomials (m n : ℕ) : 2 * ∑ s ∈ range (m + n), ∑ i ∈ range m, min n (s - i) = (m + n) * (m * n) := by
  rw [two_mul]; nth_rw 1 [← sum_range_reflect]
  rw [← sum_add_distrib, sum_const_nat fun s hs => ?_, card_range]
  nth_rw 1 [← sum_range_reflect]
  rw [← sum_add_distrib, sum_const_nat (m := n) fun i hi => by rw [mem_range] at hs hi; omega, card_range]

namespace Layers
variable (a : Layers S X N l u e) (b : Layers Sᶜ X' N l v e)
include a

theorem isSubbundlePair_succ (i) : IsSubbundlePair (X (i + 1)) (X i) := ⟨a.bdl _, a.bdl _, a.anti i.le_succ⟩
theorem nonneg (i) : 0 ≤ rk (X i) - rk (X (i + 1)) := sub_nonneg.2 (rk_mono (a.isSubbundlePair_succ i).3)

theorem corank_le_mul₂ (i : ℕ) : 1 - rk (X i) ≤ i * u := by
  induction i with
  | zero => simp [a.zero]
  | succ i h => push_cast; linarith [a.rk_le i]

include b

theorem le_total {s i j} (h : s ≤ i + j) : X i ⊓ X' j ≤ total X X' s :=
  le_sup_of_le (b := min i s) (by simp) (inf_le_inf (a.anti (by omega)) (b.anti (by omega)))

theorem bdl_total_filtration (s) : Bdl (total X X' s) := Bdl.finsetSup fun _ _ => Bdl.inf (a.bdl _) (b.bdl _)

theorem subquotient_total_succ_sup (y : Bdl Y) (s) : IsSubbundlePair (total X X' (s + 1) ⊔ Y) (total X X' s ⊔ Y) :=
  ⟨Bdl.sup (a.bdl_total_filtration b _) y, Bdl.sup (a.bdl_total_filtration b _) y, sup_le_sup_right (Finset.sup_le fun _ _ => a.le_total b (by omega)) _⟩

theorem h1_total (y : Bdl Y) {s} (h : s < N) : h1 (total X X' (s + 1) ⊔ Y) (total X X' s ⊔ Y) (-(s * l)) ≤ (s + 1) * (2 * e * u * v) := by
  have p (i j) := adds_inf (a.isSubbundlePair_succ i) (b.isSubbundlePair_succ j) ⟨S, (On _).prod (a.on _) (a.on _), (On _).prod (b.on _) (b.on _)⟩
  obtain ⟨q, k⟩ := h1_finsetSup (fun i => (p i (s - i)).isSubbundlePair_tensor) (-(s * l)) (range (s + 1))
  refine (h1_le_of_sup q (a.subquotient_total_succ_sup b y s) (le_sup_of_le_left (Finset.sup_le fun _ _ => sup_le (a.le_total b (by omega)) (a.le_total b (by omega))))
    ((sup_le le_sup_left (a.subquotient_total_succ_sup b y s).3).antisymm (sup_le_sup_left le_sup_right _)) _).trans
    (k.trans ((sum_le_card_nsmul _ _ (2 * e * u * v) fun i hi => ?_).trans (by simp)))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (mem_range_succ_iff.1 hi)
  rw [Nat.add_sub_cancel_left]
  have k := (p i j).h0_le_add (i * l) (-((i + j : ℕ) * l))
  rw [show i * l + -((i + j : ℕ) * l) = -(j * l) by push_cast; ring] at k
  simp only [fun (A B : L.Sub Unit) w => eq_add_of_sub_eq (h0_sub_h1 A B w), (p i j).ht_eq, (p i j).rk_eq] at k
  have := mul_le_mul_of_nonneg (a.rk_le i) (b.h1_le j (by omega)) (a.nonneg i) ((h1_nonneg (b.isSubbundlePair_succ j) _).trans (b.h1_le j (by omega)))
  have := mul_le_mul_of_nonneg (b.rk_le j) (a.h1_le i (by omega)) (b.nonneg j) ((h1_nonneg (a.isSubbundlePair_succ i) _).trans (a.h1_le i (by omega)))
  push_cast at k ⊢; linarith

theorem le_ht_total (y : Bdl Y) {s} (h : s ≤ N) :
    l * (∑ k ∈ range s, (rk (total X X' k ⊔ Y) - rk (total X X' s ⊔ Y)) - (1 - rk (total X X' s ⊔ Y))) ≤
      ht (total X X' s ⊔ Y) + s * (s + 1) * e * u * v := by
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  induction s with
  | zero => simp [total, a.zero, b.zero]
  | succ s k =>
    rw [sum_range_succ]; push_cast
    linarith [k (by omega), a.h1_total b y h, h0_nonneg (a.subquotient_total_succ_sup b y s) (-(s * l)),
      h0_sub_h1 (total X X' (s + 1) ⊔ Y) (total X X' s ⊔ Y) (-(s * l))]

theorem rank_total_sup_diff_le_mul_sum_min (hm : X m ≤ Y) (hn : ∀ i, exc (X i) (X (i + 1) ⊔ Y) ≤ u * (n * v)) (s) :
    1 - rk (total X X' s ⊔ Y) ≤ u * v * (∑ i ∈ range m, min n (s - i) : ℕ) := by
  have := sum_range_sub' (fun i => rk (X i ⊔ (total X X' s ⊔ Y))) m
  rw [a.zero, top_sup_eq, rk_top, Nat.card_unique, Nat.cast_one, sup_of_le_right (le_sup_of_le_right hm)] at this
  rw [← this, Nat.cast_sum, mul_sum]
  refine sum_le_sum fun i _ => le_trans (b := exc (X i) (X (i + 1) ⊔ (total X X' s ⊔ Y))) ?_ ?_
  · rw [exc, ← sup_assoc (X i) (X _), sup_of_le_left (a.isSubbundlePair_succ i).3]
  rcases min_choice n (s - i) with h | h <;> rw [h]
  · exact (excess_mono₃ le_rfl (by order)).trans ((hn i).trans_eq (by ring))
  have k (j) := (On.indep_compl (a.on j) (b.on (s - i))).rk_inf
  have r := rk_sup_add_inf (X (i + 1)) (X i ⊓ X' (s - i))
  rw [← inf_assoc, inf_of_le_left (a.isSubbundlePair_succ i).3, k, k] at r
  refine (excess_mono₃ le_rfl (sup_le_sup_left (le_sup_of_le_left (a.le_total b (i := i) (j := s - i) (by omega))) _)).trans ?_
  rw [excess_of_ge₂ (sup_le (a.isSubbundlePair_succ i).3 inf_le_left)]
  linarith [mul_le_mul (a.rk_le i) (b.corank_le_mul₂ (s - i)) (sub_nonneg.2 (rk_le_one _)) ((a.nonneg i).trans (a.rk_le i))]

theorem no_room (hl : 0 ≤ l) (y : Bdl Y) (hm : X m ≤ Y) (hp : X' p ≤ Y) (hn : ∀ i, exc (X i) (X (i + 1) ⊔ Y) ≤ u * (n * v)) (h : N = m + n + q + p) :
    l * ((m + n - 1) * (1 - rk Y) + q * exc (X' (m + n + q)) Y - u * v * ((m + n) * (m * n)) / 2) ≤ ht Y + N * (N + 1) * e * u * v := by
  have ends : total X X' N ≤ Y := Finset.sup_le fun i _ => (Nat.le_total m i).elim (fun k => inf_le_of_left_le ((a.anti k).trans hm))
    fun k => inf_le_of_right_le ((b.anti (by omega)).trans hp)
  have k := a.le_ht_total b y le_rfl
  rw [sup_of_le_right ends] at k
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hl) k
  rw [h, sum_range_add, sum_range_add]
  have s₁ := sum_le_sum (s := range (m + n)) fun s _ => a.rank_total_sup_diff_le_mul_sum_min b hm hn s
  have s₂ := card_nsmul_le_sum (range q) _ (exc (X' (m + n + q)) Y) fun s hs => excess_mono₃ (c := total X X' (m + n + s))
    (by simpa [a.zero] using a.le_total b (s := m + n + s) (i := 0) (j := m + n + q) (by rw [mem_range] at hs; omega)) le_rfl
  have s₃ := sum_nonneg (s := range p) fun s _ => exc_nonneg (total X X' (m + n + q + s)) Y
  rw [← mul_sum, ← Nat.cast_sum] at s₁
  rw [show ((m + n) * (m * n) : ℝ) = 2 * (_ : ℕ) by exact_mod_cast (sum_monomials m n).symm]
  simp only [exc, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_add] at s₁ s₂ s₃ ⊢
  linarith

end Layers
end GaussianFoundations.Zeros.Binom
