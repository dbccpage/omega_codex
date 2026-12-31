import Mathlib.Tactic
import Mathlib.Algebra.Order.Archimedean.Basic

noncomputable section
namespace RankTwoForms.Congruence.Count
open Finset

theorem ladder (Q : ℕ → ℝ → ℝ → Prop) (s : ℕ → ℝ) {L N : ℕ} {B δ ε : ℝ} (zero : Q 0 0 0) (mono : Monotone Q) (pos : ∀ j, 0 ≤ s j)
    (bdd : ∀ g D, Q L g D → g ≤ B ∧ 0 ≤ D) (long : N * B < L * δ) (e : 0 < ε) : ∃ l < L, ∃ g D : ℕ → ℝ, (∀ j, Q l (g j) (D j)) ∧
      (∀ j < N, ∀ g' c, Q (l + 1) (g j + g') (D j + c) → g' - s j * c ≤ δ + ε) ∧ ∑ j ∈ range N, (s j - s (j + 1)) * D j ≤ g N + (N + 1) * ε := by
  have ex (l) (h : l ≤ L) (j) : ∃ Φ, IsLUB {x | ∃ g D, Q l g D ∧ g - s j * D = x} Φ :=
    Real.exists_isLUB ⟨_, 0, 0, mono l.zero_le 0 0 zero, rfl⟩ ⟨B, fun _ ⟨g, D, q, e⟩ => by have := bdd g D (mono h g D q); nlinarith [pos j]⟩
  choose! Φ lub using ex
  have up {l g D} (h : l ≤ L) (j) (q : Q l g D) : g - s j * D ≤ Φ l j := (lub l h j).1 ⟨g, D, q, rfl⟩
  have low {l} (h : l ≤ L) (j) : 0 ≤ Φ l j := by simpa using up h j (mono l.zero_le 0 0 zero)
  obtain ⟨l, m, h⟩ := exists_lt_of_sum_lt (s := range L) (f := fun l => ∑ j ∈ range N, (Φ (l + 1) j - Φ l j)) (g := fun _ => δ) (by
    rw [sum_comm]
    refine (sum_le_sum (g := fun _ => B) fun j _ => ?_).trans_lt (by simpa)
    have : Φ L j ≤ B := (lub L le_rfl j).2 fun _ ⟨g, D, q, e⟩ => by have := bdd g D q; nlinarith [pos j]
    rw [sum_range_sub (Φ · j)]; linarith [low L.zero_le j])
  rw [mem_range] at m
  have ex (j) : ∃ g D, Q l g D ∧ Φ l j - ε < g - s j * D := by
    obtain ⟨_, ⟨g, D, q, rfl⟩, h, -⟩ := (lub l m.le j).exists_between (sub_lt_self _ e)
    exact ⟨g, D, q, h⟩
  choose g D q near using ex
  refine ⟨l, m, g, D, q, fun j n g' c k => ?_, ?_⟩
  · have := single_le_sum (f := fun j => Φ (l + 1) j - Φ l j)
      (fun j _ => sub_nonneg.2 ((lub l m.le j).2 fun _ ⟨g, D, q, e⟩ => e ▸ up m j (mono l.le_succ g D q))) (mem_range.2 n)
    linarith [up m j k, near j]
  · refine (sum_le_sum (g := fun j => Φ l (j + 1) - Φ l j + ε) fun j _ => by linarith [near j, up m.le (j + 1) (q j)]).trans ?_
    rw [sum_add_distrib, sum_range_sub (Φ l), sum_const, card_range, nsmul_eq_mul]; linarith [near N, low m.le 0, mul_nonneg (pos N) (bdd _ _ (mono m.le _ _ (q N))).2]

def yield (N : ℕ) (x t : ℕ → ℝ) (h h' : ℝ → ℝ) : ℝ :=
  ∑ j ∈ range N, ((x (j + 1))⁻¹ - (x (j + 1 + 1))⁻¹) * (h (t j) - t j * ((h' (x (j + 1)) - h' (x j)) / (x (j + 1) - x j)))

variable (k : ℕ)

def first (j : ℕ) : ℝ := j / k
def second (j : ℕ) : ℝ := j * (j + 1) / k ^ 2
def third (j : ℕ) : ℝ := (j + 1) * (j + 2) * (j + 3) / k ^ 3 * (1 - (j + 1) / (k ^ 2 + 1))

def root (h : ℝ → ℝ) : ℝ := ∑ j ∈ range (k ^ 2), k / ((j + 1) * (j + 2)) * h (second k (j + 1))

def cube (h : ℝ → ℝ) : ℝ := ∑ j ∈ range (k ^ 2), 2 * k ^ 2 / ((j + 1) * (j + 2) * (j + 3)) * h (third k j)

variable {k} {h h' : ℝ → ℝ} {c : ℝ} (p : 0 < k)
include p

theorem strictMono_first : StrictMono (first k) := fun _ _ _ => by unfold first; gcongr
theorem strictMono_second : StrictMono (second k) := fun _ _ _ => by unfold second; gcongr

theorem yield_first (h h' : ℝ → ℝ) : yield (k ^ 2) (first k) (fun j => second k (j + 1)) h h' = root k h - (h' k - h' 0) := by
  have := sum_range_sub (fun j => h' (first k j)) (k ^ 2)
  rw [show first k (k ^ 2) = k by unfold first; push_cast; field_simp, show first k 0 = 0 by simp [first]] at this
  rw [← this, root, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  generalize h _ = a, h' _ - h' _ = b
  simp only [first, second, ← sub_div]; push_cast; rw [add_sub_cancel_left]; field_simp; ring

theorem yield_second (h h' : ℝ → ℝ) (z : 0 ≤ h' 0) : cube k h ≤ yield (k ^ 2) (second k) (third k) h h' + root k h' := by
  let F (j : ℕ) := h' (second k j) * (k / (j + 1) - k / (k ^ 2 + 1))
  have : ∑ j ∈ range (k ^ 2), (F (j + 1) - F j) ≤ 0 := by
    rw [sum_range_sub, show F (k ^ 2) = 0 by simp [F], sub_nonpos]
    exact mul_nonneg (by simpa [second]) (sub_nonneg.2 (by gcongr; simp))
  refine le_of_sub_nonpos (le_of_eq_of_le ?_ this)
  rw [cube, yield, root, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [F, show second k (j + 1) - second k j = 2 * (j + 1) / k ^ 2 by unfold second; push_cast; ring]
  generalize h _ = a, h' (second k (j + 1)) = b, h' (second k j) = c
  simp only [third, second]; push_cast; field_simp; ring

omit p in
theorem two_phases (F G : ℝ → ℝ) {f : ℕ → ℝ} (a : ∀ j : ℕ, (j + 1 : ℝ) ≤ k → F (j + 1) - F j ≤ f j)
    (b : ∀ j : ℕ, (k : ℝ) ≤ j → (j + 1 : ℝ) ≤ k ^ 2 → G j - G (j + 1) ≤ f j) : F k - F 0 + (G k - G (k ^ 2)) ≤ ∑ j ∈ range (k ^ 2), f j := by
  have l : k ≤ k ^ 2 := by nlinarith
  rw [← sum_range_add_sum_Ico _ l]
  refine add_le_add (le_of_eq_of_le ?_ (sum_le_sum fun j m => a j (mod_cast mem_range.1 m)))
    (le_of_eq_of_le ?_ (sum_le_sum fun j m => b j (mod_cast (mem_Ico.1 m).1) (mod_cast (mem_Ico.1 m).2)))
  · simpa using (sum_range_sub (fun j : ℕ => F j) k).symm
  · have := sum_Ico_sub (fun j : ℕ => -G j) l
    simp only [neg_sub_neg] at this; exact_mod_cast this.symm

variable (l : ∀ t, 0 ≤ t → min t 1 * c ≤ h t) (z : 0 ≤ c)
include l z

omit p in
theorem mul_le_mul_hull {a t u : ℝ} (t0 : 0 ≤ t) (h₁ : u ≤ a * t) (h₂ : u ≤ a) (a0 : 0 ≤ a := by positivity) : u * c ≤ a * h t := by
  grw [← l t t0, ← mul_assoc, mul_min_of_nonneg _ _ a0, mul_one, ← le_min h₁ h₂]

theorem le_root : (2 - 3 / k) * c ≤ root k h := by
  have k1 : (1 : ℝ) ≤ k := mod_cast p
  refine le_trans ?_ (two_phases (fun j => j / (k + 1) * c) (fun j => k / (j + 1) * c) (fun j a => ?_) fun j a _ => ?_)
  · have : 2 - 3 / k ≤ (k / (k + 1) + (k / (k + 1) - k / (k ^ 2 + 1)) : ℝ) := by field_simp; nlinarith
    linear_combination c * this
  all_goals
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    rw [← sub_mul, second]; push_cast
    rw [show (j + 1 + 1 : ℝ) = j + 2 by ring]
    refine mul_le_mul_hull l z (by positivity) ?_ ?_ <;> field_simp <;> nlinarith

omit p l z in
theorem third_nonneg {j : ℕ} (h : (j + 1 : ℝ) ≤ k ^ 2) : 0 ≤ third k j :=
  mul_nonneg (by positivity) (sub_nonneg.2 (div_le_one_of_le₀ (by linarith) (by positivity)))

theorem le_yield_add_root (h' : ℝ → ℝ) (o : 0 ≤ h' 0) : (3 - 11 / k) * c ≤ yield (k ^ 2) (second k) (third k) h h' + root k h' := by
  have k1 : (1 : ℝ) ≤ k := mod_cast p
  have main : 1 - 3 / k ≤ (k ^ 2 / ((k + 1) * (k + 2)) : ℝ) := by field_simp; nlinarith
  refine le_trans ?_ ((two_phases (fun j => j * (2 / k * (1 - 3 / k)) * c)
    (fun j => (k ^ 2 / ((j + 1) * (j + 2)) - 2 * k ^ 2 / ((k ^ 2 + 1) * (j + 2))) * c) (fun j a => ?_) fun j a b => ?_).trans (yield_second p h h' o))
  · have a : 2 * k ^ 2 / ((k ^ 2 + 1) * (k + 2)) ≤ (2 / k : ℝ) := by field_simp; nlinarith
    have b : 0 ≤ (k ^ 2 / ((k ^ 2 + 1) * (k ^ 2 + 2)) : ℝ) := by positivity
    rw [show (k * (2 / k * (1 - 3 / k)) : ℝ) = 2 - 6 / k by field_simp; ring]
    linear_combination c * (main + a + b)
  · rw [← sub_mul, ← sub_mul, add_sub_cancel_left, one_mul]
    refine mul_le_mul_hull l z (third_nonneg (by nlinarith)) (by unfold third; field_simp; nlinarith) ?_
    calc _ ≤ (2 * k ^ 2 / (k * (k + 1) * (k + 2)) : ℝ) := by grw [main]; apply le_of_eq; field_simp
      _ ≤ _ := by gcongr _ / (?_ * ?_ * ?_) <;> linarith
  · rw [← sub_mul, show (k ^ 2 / ((j + 1) * (j + 2)) - 2 * k ^ 2 / ((k ^ 2 + 1) * (j + 2)) - (k ^ 2 / ((j + 1 + 1) * (j + 1 + 2)) -
      2 * k ^ 2 / ((k ^ 2 + 1) * (j + 1 + 2))) : ℝ) = 2 * k ^ 2 / ((j + 1) * (j + 2) * (j + 3)) * (1 - (j + 1) / (k ^ 2 + 1)) by field_simp; ring]
    refine mul_le_mul_hull l z (third_nonneg b) ?_ (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))
    gcongr _ * ?_
    refine le_mul_of_one_le_left (sub_nonneg.2 (div_le_one_of_le₀ (by linarith) (by positivity))) ((one_le_div (by positivity)).2 ?_)
    rw [pow_three']; gcongr ?_ * ?_ * ?_ <;> linarith

end RankTwoForms.Congruence.Count
