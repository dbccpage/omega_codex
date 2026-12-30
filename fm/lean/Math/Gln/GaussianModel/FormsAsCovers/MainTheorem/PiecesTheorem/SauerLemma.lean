import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Combinatorics.Pigeonhole

namespace FormsAsCovers.Summit.Prime
open Finset Filter Topology

variable {P : Type*} {F s : P → ℝ} {τ τ' w κ α : ℝ} {p q : P}

def Peaks (F : P → ℝ) (τ : ℝ) (p : P) : Prop := ∀ q, F q ≤ F p + τ

theorem Peaks.mono (h : Peaks F τ p) (l : τ ≤ τ') : Peaks F τ' p := fun q => by linarith [h q]

theorem exists_peaks [Nonempty P] {C} (h : ∀ p, F p ≤ C) (pos : 0 < τ) : ∃ p, Peaks F τ p :=
  (exists_lt_of_lt_ciSup (sub_lt_self (⨆ p, F p) pos)).imp fun _ l q => by linarith [le_ciSup ⟨C, Set.forall_mem_range.2 h⟩ q]

theorem Peaks.of_add (h : Peaks (F + w • s) τ' p) (b : ∀ p, |s p| ≤ 1) (pos : 0 < w) (k : Peaks F τ q) (l : τ + τ' ≤ w * α) :
    Peaks F (τ' + 2 * w) p ∧ s q - α ≤ s p := by
  simp only [Peaks, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  exact ⟨fun r => by nlinarith [h r, abs_le.1 (b p), abs_le.1 (b r)], by nlinarith [h q, k p]⟩

theorem exists_threshold {ρ : ℝ} (pos : 0 < ρ) : ∃ α > (0 : ℝ), ∀ {A : Type} [Fintype A] (x y : A → ℝ), (∀ a, |x a| ≤ 1 ∧ |y a| ≤ 1) →
    ρ * Fintype.card A ≤ ∑ a, |x a - y a| → ∃ (θ : ℝ) (S : Finset A), α * Fintype.card A ≤ #S ∧ ∀ a ∈ S, min (x a) (y a) ≤ θ - ρ / 6 ∧ θ + ρ / 6 ≤ max (x a) (y a) := by
  classical
  let N := ⌊2 / (ρ / 6)⌋₊
  obtain ⟨α, p, w⟩ := exists_between (show 0 < ρ / 4 / (N + 1) by positivity)
  refine ⟨α, p, fun {A} _ x y b h => ?_⟩
  have low a : 0 ≤ min (x a) (y a) + 1 ∧ min (x a) (y a) + 1 ≤ 2 ∧ |x a - y a| ≤ 2 := by have := b a; clear * - this; grind
  have many : ρ / 4 * Fintype.card A ≤ #{a | ρ / 2 ≤ |x a - y a|} := by
    have := h.trans (sum_le_sum (g := fun a => ρ / 2 + 2 * if ρ / 2 ≤ |x a - y a| then 1 else 0) fun a _ => by split <;> linarith [(low a).2.2])
    rw [sum_add_distrib, ← mul_sum, sum_boole, sum_const, card_univ, nsmul_eq_mul] at this; linarith
  obtain ⟨k, -, big⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to (f := fun a => ⌊(min (x a) (y a) + 1) / (ρ / 6)⌋₊) (t := range (N + 1)) (b := α * Fintype.card A)
    (fun a _ => mem_range_succ_iff.2 (Nat.floor_mono (by grw [(low a).2.1]))) nonempty_range_add_one
    (le_trans (by rw [lt_div_iff₀' (by positivity)] at w; grw [← w]; simp [mul_assoc]) many)
  refine ⟨(k + 2) * (ρ / 6) - 1, _, big, fun a m => ?_⟩
  simp only [mem_filter, mem_univ, true_and] at m
  rw [Nat.floor_eq_iff (div_nonneg (low a).1 (by positivity)), le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity), ← max_sub_min_eq_abs'] at m
  constructor <;> linarith [m.1, m.2.1, m.2.2]

variable (W : ℕ → Set (P → ℝ))

def IsNode : ℕ → (P → ℝ) → Prop
  | 0, F => F = 0
  | n + 1, F => ∃ F' w, ∃ s ∈ W n, IsNode n F' ∧ |(w : ℝ)| ≤ 1 ∧ F = F' + w • s

def HasGaps (φ : P → ℝ) (κ α τ : ℝ) (n : ℕ) (Good : P → Prop) : Prop := ∀ (A : Type) [Fintype A] [Nonempty A] (F : A → P → ℝ), Fintype.card A ≤ 2 ^ n →
  (∀ a, IsNode W n (F a) ∧ ∀ p, Peaks (φ + F a) τ p → Good p) →
  ∃ s ∈ W n, ∃ (θ : ℝ) (S : Finset A), κ * Fintype.card A ≤ #S ∧ ∀ a ∈ S, ∀ σ : ℤˣ, ∃ p, Peaks (φ + F a) τ p ∧ 2 * α ≤ (σ : ℤ) * (s p - θ)

def Shatters (Good : P → Prop) (s : ℕ → P → ℝ) (θ : ℕ → ℝ) (α : ℝ) (S : Finset ℕ) : Prop :=
  ∀ σ : ℕ → ℤˣ, ∃ p, Good p ∧ ∀ n ∈ S, α ≤ (σ n : ℤ) * (s n p - θ n)

variable {W} (bound : ∀ n, ∀ s ∈ W n, ∀ p, |s p| ≤ 1)
include bound

theorem IsNode.le : ∀ {n F}, IsNode W n F → ∀ p, F p ≤ n
  | 0, F, h, _ => by simp [show F = 0 from h]
  | n + 1, _, ⟨F, w, s, m, h, l, e⟩, p => by
    simpa [e] using add_le_add (h.le p) ((le_abs_self _).trans ((abs_mul ..).trans_le ((mul_le_of_le_one_left (abs_nonneg _) l).trans (bound n s m p))))

open Classical in
theorem exists_shattered [Nonempty P] {φ : P → ℝ} {Good} {M : ℕ} {δ : ℕ → ℝ} {C} (top : ∀ p, φ p ≤ C) (gaps : ∀ n < M, HasGaps W φ κ α τ n Good) (kp : 0 < κ) (a : α ∈ Set.Ioc 0 1)
    (pos : 0 < τ) (mem : ∀ n ≤ M, δ n ∈ Set.Icc τ 1) (step : ∀ n, 6 * δ (n + 1) ≤ α * δ n) (k : ℕ) : ∀ n, n + k = M → ∀ (A : Type) [Fintype A] [Nonempty A] (F : A → P → ℝ),
    Fintype.card A ≤ 2 ^ n → (∀ a, IsNode W n (F a) ∧ ∀ p, Peaks (φ + F a) (δ n) p → Good p) → ∃ s θ, (∀ l ∈ Ico n M, s l ∈ W l) ∧
      (1 + κ) ^ k * Fintype.card A ≤ ∑ a, #{S ∈ (Ico n M).powerset | Shatters (Peaks (φ + F a) (δ n)) s θ α S} := by
  induction k with
  | zero =>
    refine fun n e A _ _ F _ h => ⟨0, 0, by simp [← e], ?_⟩
    rw [pow_zero, one_mul, Nat.cast_le, Fintype.card_eq_sum_ones]
    refine sum_le_sum fun a _ => card_pos.2 ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, fun _ => ?_⟩⟩
    simpa using exists_peaks (F := φ + F a) (fun p => add_le_add (top p) ((h a).1.le bound p)) (pos.trans_le (mem n e.le).1)
  | succ k ih =>
    intro n e A _ _ F few h
    obtain ⟨lo, hi⟩ := mem n (by omega); have lo' := (mem (n + 1) (by omega)).1; have st := step n
    obtain ⟨s₀, m, θ₀, S, many, split⟩ := gaps n (by omega) A F few fun a => ⟨(h a).1, fun p l => (h a).2 p (l.mono lo)⟩
    let sign : A ⊕ S → ℤˣ := Sum.elim 1 (-1)
    let up : A ⊕ S → A := Sum.elim id (↑)
    let F' x := F (up x) + (if up x ∈ S then δ n / 3 * (sign x : ℤ) else 0) • s₀
    have one (σ : ℤˣ) : |((σ : ℤ) : ℝ)| = 1 := by obtain rfl | rfl := Int.units_eq_one_or σ <;> simp
    have child x p (l : Peaks (φ + F' x) (δ (n + 1)) p) : Peaks (φ + F (up x)) (δ n) p ∧ (up x ∈ S → α ≤ (sign x : ℤ) * (s₀ p - θ₀)) := by
      by_cases c : up x ∈ S
      · obtain ⟨q, u, v⟩ := split _ c (sign x)
        simp only [F', ite_eq_left c, ← add_assoc, mul_smul] at l
        obtain ⟨y, z⟩ := l.of_add (α := α) (fun p => by simpa [one] using bound n _ m p) (by linarith) u (by linarith)
        exact ⟨y.mono (by nlinarith [a.2]), fun _ => by simp only [Pi.smul_apply, smul_eq_mul] at z; linarith⟩
      · simp only [F', ite_eq_right c, zero_smul, add_zero] at l
        exact ⟨l.mono (by nlinarith [a.2]), c.elim⟩
    obtain ⟨s, θ, w, count⟩ := ih (n + 1) (by omega) _ F' (by have := card_le_univ S; simp; omega) fun x => ⟨⟨_, _, _, m, (h _).1, by
      split; exacts [by rw [abs_mul, one, abs_of_pos] <;> linarith, by simp], rfl⟩, fun p l => (h _).2 p (child x p l).1⟩
    refine ⟨Function.update s n s₀, Function.update θ n θ₀, fun l i => by by_cases c : l = n; exacts [by simpa [c], by simpa [c] using w l (by grind)], ?_⟩
    let old x := {S ∈ (Ico (n + 1) M).powerset | Shatters (Peaks (φ + F' x) (δ (n + 1))) s θ α S}
    let new a := {S ∈ (Ico n M).powerset | Shatters (Peaks (φ + F a) (δ n)) (Function.update s n s₀) (Function.update θ n θ₀) α S}
    have late {x T} (m : T ∈ old x) : T ⊆ Ico n M ∧ n ∉ T := by have := mem_powerset.1 (mem_filter.1 m).1; clear * - this; grind
    have point {x T} (m : T ∈ old x) (σ : ℕ → ℤˣ) : ∃ p, Peaks (φ + F' x) (δ (n + 1)) p ∧ ∀ l ∈ T, α ≤ (σ l : ℤ) * (Function.update s n s₀ l p - Function.update θ n θ₀ l) :=
      ((mem_filter.1 m).2 σ).imp fun p c => ⟨c.1, fun l i => by simpa [ne_of_mem_of_not_mem i (late m).2] using c.2 l i⟩
    have keep x : old x ⊆ new (up x) := fun T m => mem_filter.2 ⟨mem_powerset.2 (late m).1, fun σ => (point m σ).imp fun p c => ⟨(child x p c.1).1, c.2⟩⟩
    have both (a : S) : #(old (.inl a)) + #(old (.inr a)) ≤ #(new a) := by
      rw [← card_union_add_card_inter, ← card_image_of_injOn (s := _ ∩ _) (f := insert n) fun T x T' y e => by
        rw [← erase_insert (late (mem_inter.1 x).1).2, e, erase_insert (late (mem_inter.1 y).1).2], ← card_union_of_disjoint (disjoint_right.2 <|
        forall_mem_image.2 fun T _ i => by obtain i | i := mem_union.1 i <;> exact (late i).2 (mem_insert_self ..))]
      refine card_le_card (union_subset (union_subset (keep (.inl a)) (keep (.inr a))) (image_subset_iff.2 fun T i => ?_))
      rw [mem_inter] at i
      refine mem_filter.2 ⟨mem_powerset.2 (insert_subset (by simp; omega) (late i.1).1), fun σ => ?_⟩
      obtain ⟨x, i, u, v⟩ : ∃ x, T ∈ old x ∧ up x = a ∧ σ n = sign x := (Int.units_eq_one_or (σ n)).elim (⟨_, i.1, rfl, ·⟩) (⟨_, i.2, rfl, ·⟩)
      exact (point i σ).imp fun p c => ⟨u ▸ (child x p c.1).1, (forall_mem_insert ..).2 ⟨by simpa [v] using (child x p c.1).2 (u ▸ a.2), c.2⟩⟩
    refine le_trans ?_ (count.trans (Nat.cast_le.2 ?_))
    · rw [pow_succ, mul_assoc]; gcongr; simp; linarith
    · change ∑ x, #(old x) ≤ ∑ a, #(new a)
      rw [Fintype.sum_sum_type, ← sum_compl_add_sum S, ← sum_compl_add_sum S fun a => #(new a), ← sum_coe_sort S, ← sum_coe_sort S, add_assoc, ← sum_add_distrib]
      exact add_le_add (sum_le_sum fun a _ => card_le_card (keep (.inl a))) (sum_le_sum fun a _ => both a)

omit bound in
theorem exists_depth (kp : 0 < κ) (a : α ∈ Set.Ioc 0 1) (R : ℕ) : ∃ M, ∃ τ > 0, ∀ {P : Type*} [Nonempty P] {W : ℕ → Set (P → ℝ)} {φ : P → ℝ} {C}, (∀ n, ∀ s ∈ W n, ∀ p, |s p| ≤ 1) →
    (∀ p, φ p ≤ C) → (∀ n < M, HasGaps W φ κ α τ n (Peaks φ α)) → ∃ s θ, ∃ S ⊆ range M, (∀ n ∈ S, s n ∈ W n) ∧ #S = R ∧ Shatters (fun _ => True) s θ α S := by
  classical
  have ⟨p, l⟩ := a
  obtain ⟨M, few, big⟩ := ((((tendsto_pow_const_div_const_pow_of_one_lt R (lt_add_of_pos_right 1 kp)).const_mul (R : ℝ)).eventually_lt_const (u := 1) (by simp)).and
    (eventually_ge_atTop 1)).exists
  refine ⟨M, α * (α / 6) ^ M, by positivity, fun {P} _ W φ C bound top gaps => ?_⟩
  obtain ⟨s, θ, w, count⟩ := exists_shattered bound (δ := fun n => α * (α / 6) ^ n) top gaps kp a (by positivity)
    (fun n i => ⟨mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (by linarith) i) p.le, (mul_le_of_le_one_left (by positivity) l).trans (pow_le_one₀ (by positivity) (by linarith))⟩)
    (fun n => le_of_eq (by ring)) M 0 (zero_add _) Unit 0 le_rfl fun _ => ⟨rfl, by simp⟩
  rw [Fintype.sum_unique, Fintype.card_unit, Nat.cast_one, mul_one] at count
  generalize e : @Finset.filter (Finset ℕ) _ (_) _ = 𝒮 at count
  obtain ⟨S, m, large⟩ : ∃ S ∈ 𝒮, R ≤ #S := by
    by_contra! h
    have : #𝒮 ≤ #(range R) * M ^ R := (card_le_card (t := (range R).biUnion (Ico 0 M).powersetCard) fun S m =>
      mem_biUnion.2 ⟨_, mem_range.2 (h S m), mem_powersetCard.2 ⟨mem_powerset.1 (mem_filter.1 (e ▸ m)).1, rfl⟩⟩).trans <|
      card_biUnion_le_card_mul _ _ _ fun k i => by simpa using (M.choose_le_pow k).trans (Nat.pow_le_pow_right big (mem_range.1 i).le)
    rw [← mul_div_assoc, div_lt_one (by positivity)] at few
    exact (few.trans_le count).not_ge (by rw [card_range] at this; exact mod_cast this)
  obtain ⟨T, sub, card⟩ := exists_subset_card_eq large
  obtain ⟨i, h⟩ := mem_filter.1 (e ▸ m)
  replace i := sub.trans (mem_powerset.1 i)
  exact ⟨s, θ, T, range_eq_Ico _ ▸ i, fun n m => w n (i m), card, fun σ => (h σ).imp fun p c => ⟨trivial, fun n m => c.2 n (sub m)⟩⟩

end FormsAsCovers.Summit.Prime
