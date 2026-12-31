import Mathlib

namespace Maass.Varieties.Order
open Finset

variable {α : Type} [Fintype α] [DecidableEq α] {p q : α → ℝ} {g h : (α → ℕ) → ℝ}

def IsLaw (p : α → ℝ) : Prop := (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

def draw (p : α → ℝ) (g : (α → ℕ) → ℝ) (v : α → ℕ) : ℝ := ∑ b, p b * g (v + Pi.single b 1)

theorem draw_comm (p q : α → ℝ) : Function.Commute (draw p) (draw q) := fun g => by
  ext v
  simp only [draw, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [add_right_comm]; ring

theorem draw_neg (p : α → ℝ) (r : ℕ) (g : (α → ℕ) → ℝ) : (draw p)^[r] (-g) = -(draw p)^[r] g :=
  Function.Commute.iterate_left (f := draw p) (g := Neg.neg) (fun g => by ext; simp [draw]) r g

theorem draw_le (hp : IsLaw p) {η : ℝ} (l : ∀ v, g v ≤ h v + η) (r : ℕ) (v) : (draw p)^[r] g v ≤ (draw p)^[r] h v + η := by
  induction r generalizing v with
  | zero => exact l v
  | succ r e =>
    simp only [Function.iterate_succ_apply', draw]
    exact (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (e _) (hp.1 b)).trans (by simp [mul_add, sum_add_distrib, ← sum_mul, hp.2])

theorem draw_compare (hp : IsLaw p) (hq : IsLaw q) {η : ℝ} (l : ∀ v, draw q g v ≤ draw p g v + η) (r : ℕ) (v) :
    (draw q)^[r] g v ≤ (draw p)^[r] g v + r * η := by
  induction r generalizing v with
  | zero => simp
  | succ r e =>
    have a := draw_le hq e 1 v
    have b := draw_le hp l r v
    rw [(draw_comm p q).iterate_left r g] at b
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
    simp only [Function.iterate_one] at a
    push_cast; linarith

theorem draw_sq (hp : IsLaw p) {A B : ℝ} {c : α → ℝ} (b0 : 0 ≤ B) (l : ∀ v, g v ≤ A + B * ∑ a, (v a - c a) ^ 2) (r : ℕ) (v) :
    (draw p)^[r] g v ≤ A + B * ∑ a, ((v a + r * p a - c a) ^ 2 + r) := by
  induction r generalizing v with
  | zero => simpa using l v
  | succ r e =>
    rw [Function.iterate_succ_apply']
    refine (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (e _) (hp.1 b)).trans ?_
    simp only [mul_add (p _) A, sum_add_distrib (f := fun b => p b * A), ← sum_mul, hp.2, one_mul, mul_left_comm _ B, ← mul_sum]
    gcongr _ + _ * ?_
    simp only [mul_sum]
    rw [sum_comm]
    gcongr with a
    have (b : α) : p b * ((((v + Pi.single b 1 : α → ℕ) a : ℝ) + r * p a - c a) ^ 2 + r) =
        p b * ((v a + r * p a - c a) ^ 2 + r) + if a = b then p a * (2 * (v a + r * p a - c a) + 1) else 0 := by
      by_cases h : a = b
      · subst h; simp; ring
      · simp [h]
    simp only [this, sum_add_distrib, ← sum_mul, hp.2, sum_ite_eq, mem_univ, if_true]
    push_cast; nlinarith [sq_nonneg (p a)]

theorem large_numbers (hp : IsLaw p) (hq : IsLaw q) {η Λ γ : ℝ} (mono : Monotone g) (bd : ∀ v, g v ∈ Set.Icc 0 Λ)
    (l : ∀ v, draw q g v ≤ draw p g v + η) (r : ℕ) {e e' : α → ℕ} (g0 : 0 < γ) (hi : ∀ a, r * p a + γ ≤ e a)
    (lo : ∀ a, e' a = 0 ∨ e' a + γ ≤ r * q a) : g e' ≤ g e + r * η + 2 * (Λ / γ ^ 2 * (Fintype.card α * r)) := by
  have b0 : 0 ≤ Λ / γ ^ 2 := div_nonneg ((bd 0).1.trans (bd 0).2) (sq_nonneg _)
  have far {x : α → ℝ} (a) (h : γ ≤ |x a|) : Λ ≤ Λ / γ ^ 2 * ∑ a, x a ^ 2 := calc
    _ = Λ / γ ^ 2 * γ ^ 2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ((sq_le_sq.2 (by rwa [abs_of_pos g0])).trans (single_le_sum (fun a _ => sq_nonneg (x a)) (mem_univ a))) b0
  have a := draw_sq hp (g := g) (A := g e) (c := fun a => r * p a) b0 (fun v => by
    by_cases h : v ≤ e
    · exact le_add_of_le_of_nonneg (mono h) (by positivity)
    obtain ⟨a, h⟩ := not_forall.1 h
    have := Nat.cast_lt (α := ℝ).2 (not_le.1 h)
    linarith [(bd v).2, (bd e).1, far (x := fun a => v a - r * p a) a (le_abs.2 (.inl (by linarith [hi a])))]) r 0
  have b := draw_sq hq (g := -g) (A := -g e') (c := fun a => r * q a) b0 (fun v => by
    by_cases h : e' ≤ v
    · exact le_add_of_le_of_nonneg (neg_le_neg (mono h)) (by positivity)
    obtain ⟨a, h⟩ := not_forall.1 h
    have := Nat.cast_lt (α := ℝ).2 (not_le.1 h)
    rw [Pi.neg_apply]
    linarith [(bd v).1, (bd e').2, far (x := fun a => v a - r * q a) a (le_abs.2 (.inr (by linarith [(lo a).resolve_left (Nat.ne_zero_of_lt (not_le.1 h))])))]) r 0
  simp [draw_neg] at a b
  linarith [draw_compare hp hq l r 0]

end Maass.Varieties.Order
