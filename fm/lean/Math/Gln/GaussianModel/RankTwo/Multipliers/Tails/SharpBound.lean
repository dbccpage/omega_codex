import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

namespace RankTwoForms.Tails
open Finset

theorem concave_le {f : ℕ → ℝ} {B g : ℝ} {n : ℕ} (n0 : 0 < n) (b : ∀ r, f r ∈ Set.Icc 0 B)
    (h : ∀ r < 2 * n ^ 2, g ≤ f (r + 1) - (n * f r + f (r + n)) / (n + 1)) : g ≤ 3 * B / n ^ 3 := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast n0
  have l0 : 0 < n ^ 2 := by positivity
  obtain ⟨κ, k0, rfl⟩ : ∃ κ : ℝ, 0 ≤ κ ∧ B = κ * (n ^ 2) ^ 2 := ⟨B / (n ^ 2) ^ 2, div_nonneg ((b 0).1.trans (b 0).2) (by positivity), by field_simp⟩
  obtain ⟨r, m, least⟩ := exists_min_image (range (2 * n ^ 2)) (fun r => f (r + 1) + κ * ((r + 1 : ℕ) - n ^ 2) ^ 2) ⟨0, by simp; omega⟩
  have inside (s : ℕ) (p : 0 < s) (l : s ≤ 2 * n ^ 2) : f (r + 1) + κ * (r + 1 - n ^ 2) ^ 2 ≤ f s + κ * (s - n ^ 2) ^ 2 := by
    simpa only [Nat.sub_add_cancel p, Nat.cast_succ] using least (s - 1) (by simp; omega)
  have all (s : ℕ) : f (r + 1) + κ * (r + 1 - n ^ 2) ^ 2 ≤ f s + κ * (s - n ^ 2) ^ 2 := by
    by_cases c : 0 < s ∧ s ≤ 2 * n ^ 2
    · exact inside s c.1 c.2
    have far : ((n : ℝ) ^ 2) ^ 2 ≤ (s - n ^ 2) ^ 2 := by
      obtain rfl | l : s = 0 ∨ 2 * n ^ 2 ≤ s := by omega
      · simp
      · rify at l; gcongr; linarith
    have := inside _ l0 (by omega)
    push_cast at this
    nlinarith [(b s).1, (b (n ^ 2)).2]
  have g1 := h r (mem_range.1 m)
  rw [le_sub_comm, div_le_iff₀ (by positivity)] at g1
  have a := mul_le_mul_of_nonneg_left (all r) n.cast_nonneg
  have c := all (r + n)
  push_cast at c
  rw [show 3 * (κ * ((n : ℝ) ^ 2) ^ 2) / n ^ 3 = 3 * κ * n by field_simp]
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < n + 1 by positivity)
  linarith [show 0 ≤ κ * (2 * r + 4 * n + 1) by positivity]

theorem concave_le' {f : ℕ → ℕ → ℝ} {B g : ℝ} {n : ℕ} (n0 : 0 < n) (b : ∀ d r, f d r ∈ Set.Icc 0 B)
    (h : ∀ d < n ^ 3, ∀ r < 2 * n ^ 2, g ≤ f (d + 1) (r + 1) - (n * f d r + f d (r + n)) / (n + 1)) : g ≤ 4 * B / n ^ 3 := by
  have := concave_le (f := fun r => ∑ d ∈ range (n ^ 3), f d r) (B := n ^ 3 * B) (g := n ^ 3 * g - B) n0
    (fun r => ⟨sum_nonneg fun _ _ => (b ..).1, (sum_le_sum fun d _ => (b d r).2).trans (by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow])⟩) fun r l => by
      have s := sum_le_sum (s := range (n ^ 3)) fun d m => h d (mem_range.1 m) r l
      have t := sum_range_sub (f · (r + 1)) (n ^ 3)
      simp only [sum_sub_distrib, ← sum_div, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow] at s t
      linarith [(b 0 (r + 1)).1, (b (n ^ 3) (r + 1)).2]
  rw [show 3 * ((n : ℝ) ^ 3 * B) / n ^ 3 = 3 * B by field_simp] at this
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem walk_le {a j : ℕ → ℕ → ℕ → ℝ} {B ε x y : ℝ} {n m N : ℕ} (n0 : 0 < n) (e : ε ∈ Set.Icc 0 1) (mN : m < N) (small : 2 * ε * N ≤ N - m) (x0 : 0 ≤ x)
    (b : ∀ d r s, j d r s ∈ Set.Icc 0 B)
    (step : ∀ d < n ^ 3, ∀ r < 2 * n ^ 2 + N, ∀ s < N,
      (1 - ε) * a d (r + 1) s + ε * a d r s ≤ a d r (s + 1) + (j (d + 1) (r + 1) s - (n * j d r s + j d (r + n) s) / (n + 1)))
    (a0 : ∀ d r, 0 ≤ a d r 0) (lo : ∀ d r, m ≤ r → x ≤ a d r 0) (hi : ∀ d < n ^ 3, ∀ r < 2 * n ^ 2, a d r N ≤ y) :
    x ≤ 2 * y + 8 * (N * B) / n ^ 3 := by
  have gap : (0 : ℝ) < N - m := by simpa
  obtain ⟨c, c0, rfl⟩ : ∃ c : ℝ, 0 ≤ c ∧ x = c * (N - m) := ⟨x / (N - m), by positivity, by field_simp⟩
  have e1 := sub_nonneg.2 e.2
  have key (s t : ℕ) (l : s + t ≤ N) : ∃ f : ℕ → ℕ → ℝ, (∀ d r, f d r ∈ Set.Icc 0 (s * B)) ∧ ∀ d < n ^ 3, ∀ r < 2 * n ^ 2,
      c * (t + (1 - ε) * s - m) ≤ a d (r + t) s + (f (d + 1) (r + 1) - (n * f d r + f d (r + n)) / (n + 1)) := by
    induction s generalizing t with
    | zero =>
      refine ⟨0, by simp, fun d _ r _ => ?_⟩
      simp only [Nat.cast_zero, mul_zero, add_zero, Pi.zero_apply, zero_div, sub_zero]
      obtain h | h := le_total m t
      · exact le_trans (by gcongr; omega) (lo _ _ (by omega))
      · exact (mul_nonpos_of_nonneg_of_nonpos c0 (by simpa)).trans (a0 ..)
    | succ s ih =>
      obtain ⟨f, p, hf⟩ := ih (t + 1) (by omega)
      obtain ⟨g, q, hg⟩ := ih t (by omega)
      refine ⟨fun d r => j d (r + t) s + (1 - ε) * f d r + ε * g d r, fun d r => ?_, fun d u r v => ?_⟩
      · obtain ⟨_, _⟩ := b d (r + t) s
        obtain ⟨_, _⟩ := p d r
        obtain ⟨_, _⟩ := q d r
        push_cast
        constructor <;> nlinarith [e.1]
      · have z := step d u (r + t) (by omega) s (by omega)
        have f' := mul_le_mul_of_nonneg_left (hf d u r v) e1
        have g' := mul_le_mul_of_nonneg_left (hg d u r v) e.1
        simp only [add_right_comm r _ t]
        rw [← add_assoc] at f'
        push_cast at f' ⊢
        linear_combination z + f' + g'
  obtain ⟨f, p, h⟩ := key N 0 le_rfl
  have := concave_le' (g := c * ((1 - ε) * N - m) - y) n0 p fun d u r v => by
    have := h d u r v
    simp only [Nat.cast_zero, zero_add, add_zero] at this
    linarith [hi d u r v]
  linear_combination 2 * this + c * small

structure JetDegreeRecursion (C : ℝ) (D W : ℝ → ℝ → Prop) : Prop where
  large : 64 ≤ C
  tail {x y y'} : D x y → 1 ≤ x → y ≤ y' → W x y'
  deg {x y y'} : W x y → 1 ≤ x → 16 * x + y ≤ y' → D x y'
  step {x B z y} : C ≤ x → D (9 * x) B → W (x / 64) z → 4 * z + 3 * C * (√x + B / √x) ≤ y → W x y

namespace JetDegreeRecursion
variable {C K x : ℝ} {D W : ℝ → ℝ → Prop} (h : JetDegreeRecursion C D W)
include h

theorem round {m : ℕ} (m2 : m ≤ 2) (k : 1 ≤ K) (b : ∀ x, 1 ≤ x → D x (K * √x ^ (m + 2))) (x1 : 1 ≤ x) : W x (500 * C * K * √x ^ (m + 1)) := by
  have c := h.large
  obtain ⟨N, l⟩ := exists_nat_ge x
  induction N generalizing x with
  | zero => simp at l; linarith
  | succ N ih =>
    have r1 : 1 ≤ √x := Real.one_le_sqrt.2 x1
    have c0 : 0 < C := by linarith
    obtain small | big := le_total x C
    · refine h.tail (b x x1) x1 ?_
      calc _ = √x * K * √x ^ (m + 1) := by ring
        _ ≤ _ := by gcongr; nlinarith [Real.mul_self_sqrt (zero_le_one.trans x1)]
    refine h.step big (b _ (by linarith)) (ih (by linarith) (by push_cast at l; linarith)) ?_
    rw [show √(x / 64) = √x / 8 by rw [Real.sqrt_div' _ (by norm_num)]; norm_num, show √(9 * x) = 3 * √x by rw [Real.sqrt_mul (by norm_num)]; norm_num]
    calc _ = 4 * (500 * C * K * (√x ^ (m + 1) / 8 ^ (m + 1))) + 3 * C * (1 * √x ^ 1 + K * 3 ^ (m + 2) * √x ^ (m + 1)) := by
          rw [div_pow, mul_pow]; field_simp; ring
      _ ≤ 4 * (500 * C * K * (√x ^ (m + 1) / 8 ^ 1)) + 3 * C * (K * √x ^ (m + 1) + K * 3 ^ (2 + 2) * √x ^ (m + 1)) := by gcongr <;> first | assumption | simp
      _ ≤ _ := by nlinarith [show 0 ≤ C * K * √x ^ (m + 1) by positivity]

theorem round_deg {m : ℕ} (m1 : m ≤ 1) (k : 1 ≤ K) (b : ∀ x, 1 ≤ x → D x (K * √x ^ (m + 3))) (x) (x1 : 1 ≤ x) : D x (501 * C * K * √x ^ (m + 2)) := by
  have c := h.large
  refine h.deg (h.round (m := m + 1) (by omega) k b x1) x1 ?_
  have : 16 * 1 * √x ^ 2 ≤ C * K * √x ^ (m + 2) := by gcongr; exacts [by linarith, Real.one_le_sqrt.2 x1, by simp]
  rw [Real.sq_sqrt (by linarith)] at this
  linarith

theorem linear (k : 1 ≤ K) (b : ∀ x, 1 ≤ x → D x (K * x ^ 2)) (x1 : 1 ≤ x) :
    D x (501 * C * (501 * C * K) * x) ∧ W x (500 * C * (501 * C * (501 * C * K)) * √x) := by
  have c := h.large
  have k₁ : 1 ≤ 501 * C * K := by nlinarith
  have lin := h.round_deg zero_le_one k₁ <| h.round_deg le_rfl k fun x l => by
    rw [show 1 + 3 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by linarith)]; exact b x l
  simpa only [zero_add, pow_one, Real.sq_sqrt (zero_le_one.trans x1)] using And.intro (lin x x1) (h.round zero_le_two (by nlinarith) lin x1)

end JetDegreeRecursion

structure Rules (i : Fin 2) (δ C : ℝ) (P : (Fin 2 → ℝ) → ℝ → ℝ → Prop) : Prop where
  mono {q q' u u' y y'} : P q u y → 0 ≤ u → (∀ k, q' k ≤ q k) → u ≤ u' → y ≤ y' → P q' u' y'
  deg {q u y} : P q u y → 0 ≤ u → P q 0 (u + y)
  phase (a : Fin 2) {x y u B z q} : C ≤ x → (∀ k, q k ∈ Set.Icc 0 (2 * x)) → y ∈ Set.Icc 0 x → 0 ≤ u → P (fun _ => 9 * x) 0 B →
    P (fun k => q k + δ * x) u z → P (q + Pi.single a y) (u + (Pi.single a y : Fin 2 → ℝ) i + δ * x) (2 * z + C * (√x + B / √x))

namespace Rules
variable {i : Fin 2} {δ C K x u B z : ℝ} {P : (Fin 2 → ℝ) → ℝ → ℝ → Prop} {q : Fin 2 → ℝ} (h : Rules i δ C P) (d : δ ∈ Set.Icc 0 (1 / 128)) (c : 64 ≤ C)
include h d c

theorem both (l : C ≤ x) (m : ∀ k, q k ∈ Set.Icc 0 x) (u0 : 0 ≤ u) (b : P (fun _ => 9 * x) 0 B) (p : P (fun _ => 2 * δ * x) u z) :
    P q (u + q i + 2 * δ * x) (4 * z + 3 * C * (√x + B / √x)) := by
  have d0 : 0 ≤ δ * x := by nlinarith [d.1]
  have d1 : δ * x ≤ x := by nlinarith [d.2]
  have s (a k) : (Pi.single a (q a) : Fin 2 → ℝ) k ∈ Set.Icc 0 x := by
    rw [Pi.single_apply]; split_ifs; exacts [m _, ⟨le_rfl, by linarith⟩]
  have e (k) : (Pi.single 0 (q 0) : Fin 2 → ℝ) k + (Pi.single 1 (q 1) : Fin 2 → ℝ) k = q k := by fin_cases k <;> simp
  have p₁ := h.phase 0 (q := fun _ => δ * x) l (fun _ => ⟨d0, by linarith⟩) (m 0) u0 b (h.mono p u0 (fun _ => by linarith) le_rfl le_rfl)
  have u₁ : 0 ≤ u + (Pi.single 0 (q 0) : Fin 2 → ℝ) i + δ * x := by linarith [(s 0 i).1]
  have p₂ := h.phase 1 (q := Pi.single 0 (q 0)) l (fun k => ⟨(s ..).1, by linarith [(s 0 k).2]⟩) (m 1) u₁ b
    (h.mono p₁ u₁ (fun _ => (add_comm ..).le) le_rfl le_rfl)
  exact h.mono p₂ (by linarith [(s 1 i).1]) (fun k => (e k).ge) (by linarith [e i]) (by linarith)

theorem sharp (large : 1 ≤ δ * C) (k : 1 ≤ K) (b : ∀ x, 1 ≤ x → P (fun _ => x) 0 (K * x ^ 2)) (x1 : 1 ≤ x) (m : ∀ k, q k ∈ Set.Icc 0 x) :
    P q (q i + 6 * δ * x) ((1000 * C) ^ 3 * K * √x) := by
  have c0 : 0 < C := by linarith
  have r1 : 1 ≤ √x := Real.one_le_sqrt.2 x1
  have d0 : 0 ≤ δ * x := by nlinarith [d.1]
  obtain small | big := le_total x C
  · refine h.mono (b x x1) le_rfl (fun k => (m k).2) (by linarith [(m i).1]) ?_
    calc _ = x ^ 2 * K * 1 := by ring
      _ ≤ x ^ 3 * K * √x := by gcongr; simp
      _ ≤ _ := by gcongr; linarith
  have k₁ : 1 ≤ 501 * C * K := by nlinarith
  have k₂ : 1 ≤ 501 * C * (501 * C * K) := by nlinarith
  have exp_decay_of_contraction : JetDegreeRecursion C (fun x => P (fun _ => x) 0) fun x => P (fun _ => x) (2 * x) :=
    ⟨c, fun p _ l => h.mono p le_rfl (fun _ => le_rfl) (by linarith) l, fun p _ _ => h.mono (h.deg p (by linarith)) le_rfl (fun _ => le_rfl) le_rfl (by linarith),
      fun {x _ _ _} l b p le => h.mono (h.both d c (q := fun _ => x) (u := 2 * (x / 64)) l (fun _ => ⟨by linarith, le_rfl⟩) (by linarith) b
        (h.mono p (by linarith) (fun _ => by nlinarith [d.2]) le_rfl le_rfl)) (by nlinarith [d.1]) (fun _ => le_rfl) (by nlinarith [d.2]) le⟩
  refine h.mono (h.both d c big m (by linarith) (exp_decay_of_contraction.linear k b (by linarith)).1 (exp_decay_of_contraction.linear (x := 2 * δ * x) k b (by nlinarith [d.1])).2)
    (by linarith [(m i).1]) (fun _ => le_rfl) (by linarith) ?_
  rw [mul_div_assoc, mul_div_assoc, Real.div_sqrt]
  have s : √(2 * δ * x) ≤ √x := Real.sqrt_le_sqrt (by nlinarith [d.2])
  have := mul_le_mul_of_nonneg_left k₂ (show 0 ≤ C * √x by positivity)
  grw [s]
  nlinarith [show 0 ≤ C ^ 3 * K * √x by positivity]

end Rules
end RankTwoForms.Tails
