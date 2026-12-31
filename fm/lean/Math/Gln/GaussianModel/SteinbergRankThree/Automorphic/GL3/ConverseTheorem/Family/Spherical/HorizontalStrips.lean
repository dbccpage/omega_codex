import Mathlib

noncomputable section
namespace AutomorphicGLn.Family.Spherical
open Finset Classical

theorem sum_bij_of {α β : Type*} {s : Finset α} {t : Finset β} {f : α → ℂ} {g : β → ℂ} (P : α → Prop) (Q : β → Prop)
    (i : α → β) (j : β → α) (hf : ∀ a, f a ≠ 0 → P a) (hg : ∀ b, g b ≠ 0 → Q b)
    (hi : ∀ a ∈ s, P a → i a ∈ t ∧ Q (i a) ∧ j (i a) = a ∧ f a = g (i a))
    (hj : ∀ b ∈ t, Q b → j b ∈ s ∧ P (j b) ∧ i (j b) = b) : ∑ a ∈ s, f a = ∑ b ∈ t, g b := by
  rw [← sum_filter_of_ne (fun a _ => hf a), ← sum_filter_of_ne (fun b _ => hg b)]
  refine sum_nbij' i j ?_ ?_ ?_ ?_ ?_ <;> grind

variable (N : ℕ)

def Short (l : ℕ → ℕ) : Prop := ∀ i, N < i → l i = 0

def wt (l : ℕ → ℕ) : ℕ := ∑ i ∈ range (N + 1), l i

def Strip (a b : ℕ → ℕ) : Prop := ∀ i, a i ≤ b i ∧ b (i + 1) ≤ a i

theorem finite_wt_le (m : ℕ) : {l | Short N l ∧ wt N l ≤ m}.Finite := by
  refine Set.Finite.of_finite_image (f := fun l (i : Fin (N + 1)) => l i) ((Set.finite_Iic fun _ => m).subset ?_) ?_
  · rintro _ ⟨l, hl, rfl⟩ i
    exact (single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (mem_range.2 i.2)).trans hl.2
  · intro a ha b hb h
    funext i
    by_cases hi : N < i
    · rw [ha.1 i hi, hb.1 i hi]
    · exact congrFun h ⟨i, by omega⟩

def parts (m : ℕ) : Finset (ℕ → ℕ) := (finite_wt_le N m).toFinset.filter (wt N · = m)

def smaller (l : ℕ → ℕ) : Finset (ℕ → ℕ) := (finite_wt_le N (wt N l)).toFinset.filter (Strip · l)

def larger (j : ℕ) (l : ℕ → ℕ) : Finset (ℕ → ℕ) := (parts N (wt N l + j)).filter (Strip l)

def up (j : ℕ) (w : (ℕ → ℕ) → ℂ) (l : ℕ → ℕ) : ℂ := ∑ μ ∈ larger N j l, w μ

def down (a : ℂ) (w : (ℕ → ℕ) → ℂ) (l : ℕ → ℕ) : ℂ := ∑ κ ∈ smaller N l, a ^ (wt N l - wt N κ) * w κ

def evenSum (w : (ℕ → ℕ) → ℂ) (m : ℕ) : ℂ := ∑ l ∈ parts N m, w fun i => 2 * l i

variable {N} {l μ : ℕ → ℕ} {m j : ℕ} {w : (ℕ → ℕ) → ℂ}

theorem Strip.wt_le (h : Strip l μ) : wt N l ≤ wt N μ := sum_le_sum fun i _ => (h i).1

theorem mem_parts : l ∈ parts N m ↔ Short N l ∧ wt N l = m := by
  simp only [parts, mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩⟩

theorem mem_smaller : l ∈ smaller N μ ↔ Short N l ∧ Strip l μ := by
  simp only [smaller, mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.wt_le⟩, h.2⟩⟩

theorem mem_larger : μ ∈ larger N j l ↔ Short N μ ∧ wt N μ = wt N l + j ∧ Strip l μ := by
  simp only [larger, mem_filter, mem_parts, and_assoc]

theorem wt_add (a b : ℕ → ℕ) : wt N (fun i => a i + b i) = wt N a + wt N b := sum_add_distrib

theorem wt_two_mul (a : ℕ → ℕ) : wt N (fun i => 2 * a i) = 2 * wt N a := (mul_sum ..).symm

theorem wt_reflect (a b x y z : ℕ → ℕ) (h : ∀ i, a i + b (i + 1) = x (i + 1) + y i) (hz : ∀ i, x i + y i = z i)
    (h' : b (N + 1) = x (N + 1)) : wt N a + wt N b + x 0 = wt N z + b 0 := by
  have h1 := sum_congr rfl fun i (_ : i ∈ range (N + 1)) => h i
  have h2 : _ = ∑ i ∈ range (N + 1), z i := sum_congr rfl fun i _ => hz i
  have h3 := (sum_range_succ b (N + 1)).symm.trans (sum_range_succ' b (N + 1))
  have h4 := (sum_range_succ x (N + 1)).symm.trans (sum_range_succ' x (N + 1))
  simp only [sum_add_distrib] at h1 h2
  unfold wt
  omega

theorem up_down (hl : Short N l) (hw : ∀ ν, w ν ≠ 0 → ν N = 0) (a : ℂ) (j : ℕ) :
    up N j (down N a w) l = ∑ t ∈ range (j + 1), a ^ t * down N a (up N (j - t) w) l := by
  simp only [up, down, mul_sum]
  simp only [sum_sigma']
  have size (κ μ ν : ℕ → ℕ) (hμ : Short N μ) (hν : Short N ν)
      (h : ∀ i, κ i + μ (i + 1) = max (l (i + 1)) (ν (i + 1)) + min (l i) (ν i)) :
      wt N κ + wt N μ + max (l 0) (ν 0) = wt N l + wt N ν + μ 0 := by
    rw [← wt_add l ν]
    exact wt_reflect κ μ (fun i => max (l i) (ν i)) _ _ h (fun i => by omega)
      (by simp [hμ _ N.lt_succ_self, hν _ N.lt_succ_self, hl _ N.lt_succ_self])
  refine sum_bij_of (fun x => x.2 N = 0) (fun x => x.2.2 N = 0)
    (fun x => ⟨x.1 0 - max (l 0) (x.2 0), fun i => max (l (i + 1)) (x.2 (i + 1)) + min (l i) (x.2 i) - x.1 (i + 1), x.2⟩)
    (fun x => ⟨fun i => max (l i) (x.2.2 i) + if i = 0 then x.1 else min (l (i - 1)) (x.2.2 (i - 1)) - x.2.1 (i - 1), x.2.2⟩)
    (fun x h => hw _ (right_ne_zero_of_mul h)) (fun x h => hw _ (right_ne_zero_of_mul (right_ne_zero_of_mul h))) ?_ ?_
  · rintro ⟨μ, ν⟩
    simp only [mem_sigma, mem_larger, mem_smaller, mem_range]
    rintro ⟨⟨hμ, e, s1⟩, hν, s2⟩ hN
    set κ := fun i => max (l (i + 1)) (ν (i + 1)) + min (l i) (ν i) - μ (i + 1) with hκ
    have s (i) := And.intro (s1 i) (And.intro (s2 i) (And.intro (s1 (i + 1)) (s2 (i + 1))))
    have s3 : Strip κ l := fun i => by have := s i; simp only [hκ]; omega
    have s4 : Strip κ ν := fun i => by have := s i; simp only [hκ]; omega
    have h1 := size κ μ ν hμ hν fun i => by have := s i; simp only [hκ]; omega
    have h2 := s3.wt_le (N := N)
    have h3 := s4.wt_le (N := N)
    have h0 := And.intro (s1 0).1 (s2 0).1
    refine ⟨⟨by omega, ⟨fun i hi => by have := hl i hi; have := s3 i; omega, s3⟩, hν, by omega, s4⟩, hN, ?_, ?_⟩
    · congr 1
      funext i
      rcases i with _ | i
      · simp only [ite_true]; omega
      · have := s i; simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]; omega
    · rw [← mul_assoc, ← pow_add]; congr 2; omega
  · rintro ⟨t, κ, ν⟩
    simp only [mem_sigma, mem_larger, mem_smaller, mem_range]
    rintro ⟨ht, ⟨hκ, s3⟩, hν, e, s4⟩ hN
    set μ := fun i => max (l i) (ν i) + if i = 0 then t else min (l (i - 1)) (ν (i - 1)) - κ (i - 1) with hμ
    have s (i) := And.intro (s3 i) (s4 i)
    have m0 : μ 0 = max (l 0) (ν 0) + t := rfl
    have m1 (i) : μ (i + 1) = max (l (i + 1)) (ν (i + 1)) + (min (l i) (ν i) - κ i) := rfl
    have m2 (i) : max (l i) (ν i) ≤ μ i := Nat.le_add_right _ _
    have sh : Short N μ := by
      rintro (_ | i) hi
      · omega
      · have := hl _ hi; have := hν _ hi
        have : ν i = 0 := by rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | h; exacts [hN, hν _ h]
        rw [m1]; omega
    have h1 := size κ μ ν sh hν fun i => by have := s i; rw [m1]; omega
    refine ⟨⟨⟨sh, by omega, fun i => ?_⟩, hν, fun i => ?_⟩, hN, ?_⟩
    · have := s i; have := m2 i; rw [m1]; omega
    · have := s i; have := m2 i; rw [m1]; omega
    · simp only [ite_true, Nat.add_sub_cancel_left, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]
      congr 2
      funext i
      have := s i; omega

theorem evenSum_down (hw : ∀ ν, w ν ≠ 0 → ν N = 0) (a : ℂ) (m : ℕ) : evenSum N (down N a w) m =
    ∑ t ∈ range (m + 1), (a ^ 2) ^ t * ∑ j ∈ range (m - t + 1), a ^ j * evenSum N (up N j w) (m - t - j) := by
  simp only [evenSum, up, down, mul_sum]
  simp only [sum_sigma']
  have size (ν l μ : ℕ → ℕ) (hμ : Short N μ) (hl : Short N l) (h : ∀ i, ν i + l (i + 1) = (μ (i + 1) + 1) / 2 + μ i / 2) :
      wt N ν + wt N l + (μ 0 + 1) / 2 = wt N μ + l 0 :=
    wt_reflect ν l (fun i => (μ i + 1) / 2) _ _ h (fun i => by omega) (by simp [hμ _ N.lt_succ_self, hl _ N.lt_succ_self])
  refine sum_bij_of (fun x => x.2 N = 0) (fun x => x.2.2.2 N = 0)
    (fun x => ⟨x.1 0 - (x.2 0 + 1) / 2, wt N x.2 - 2 * wt N fun i => (x.2 (i + 1) + 1) / 2 + x.2 i / 2 - x.1 (i + 1),
      fun i => (x.2 (i + 1) + 1) / 2 + x.2 i / 2 - x.1 (i + 1), x.2⟩)
    (fun x => ⟨fun i => (x.2.2.2 i + 1) / 2 + if i = 0 then x.1 else x.2.2.2 (i - 1) / 2 - x.2.2.1 (i - 1), x.2.2.2⟩)
    (fun x h => hw _ (right_ne_zero_of_mul h)) (fun x h => hw _ (right_ne_zero_of_mul (right_ne_zero_of_mul h))) ?_ ?_
  · rintro ⟨l, μ⟩
    simp only [mem_sigma, mem_larger, mem_smaller, mem_range, mem_parts, wt_two_mul]
    rintro ⟨⟨hl, e⟩, hμ, s1⟩ hN
    set ν := fun i => (μ (i + 1) + 1) / 2 + μ i / 2 - l (i + 1) with hν
    have s (i) : μ (i + 1) ≤ 2 * l (i + 1) ∧ 2 * l (i + 1) ≤ μ i := ⟨(s1 _).1, (s1 i).2⟩
    have s2 : Strip (fun i => 2 * ν i) μ := fun i => by have := s i; simp only [hν]; omega
    have h1 := size ν l μ hμ hl fun i => by have := s i; simp only [hν]; omega
    have h2 := s2.wt_le (N := N)
    rw [wt_two_mul] at h2
    have h0 : μ 0 ≤ 2 * l 0 := (s1 0).1
    refine ⟨⟨by omega, by omega, ⟨fun i hi => ?_, by omega⟩, hμ, by omega, s2⟩, hN, ?_, ?_⟩
    · have := hμ i hi; have : 2 * ν i ≤ μ i := (s2 i).1; omega
    · congr 1
      funext i
      rcases i with _ | i
      · simp only [ite_true]; omega
      · have := s i; simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]; omega
    · rw [← mul_assoc, ← pow_mul, ← pow_add]; congr 2; omega
  · rintro ⟨t, j, ν, μ⟩
    simp only [mem_sigma, mem_larger, mem_smaller, mem_range, mem_parts, wt_two_mul]
    rintro ⟨ht, hj, ⟨hν, e⟩, hμ, e', s2⟩ hN
    set l := fun i => (μ i + 1) / 2 + if i = 0 then t else μ (i - 1) / 2 - ν (i - 1) with hl
    have s (i) : 2 * ν i ≤ μ i ∧ μ (i + 1) ≤ 2 * ν i := s2 i
    have m0 : l 0 = (μ 0 + 1) / 2 + t := rfl
    have m1 (i) : l (i + 1) = (μ (i + 1) + 1) / 2 + (μ i / 2 - ν i) := rfl
    have m2 (i) : (μ i + 1) / 2 ≤ l i := Nat.le_add_right _ _
    have sh : Short N l := by
      rintro (_ | i) hi
      · omega
      · have := hμ _ hi
        have : μ i = 0 := by rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | h; exacts [hN, hμ _ h]
        rw [m1]; omega
    have h1 := size ν l μ hμ sh fun i => by have := s i; rw [m1]; omega
    refine ⟨⟨⟨sh, by omega⟩, hμ, fun i => ?_⟩, hN, ?_⟩
    · change μ i ≤ 2 * l i ∧ 2 * l (i + 1) ≤ μ i
      have := s i; have := m2 i; rw [m1]; omega
    · simp only [ite_true, Nat.add_sub_cancel_left, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]
      have : (fun i => (μ (i + 1) + 1) / 2 + μ i / 2 - ((μ (i + 1) + 1) / 2 + (μ i / 2 - ν i))) = ν :=
        funext fun i => by have := s i; omega
      rw [this, e', Nat.add_sub_cancel_left]

end AutomorphicGLn.Family.Spherical
