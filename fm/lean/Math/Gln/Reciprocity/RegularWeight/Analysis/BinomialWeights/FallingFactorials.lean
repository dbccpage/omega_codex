import Mathlib

noncomputable section

namespace ChangeOfWeight.BinomialWeightLine
open Polynomial Finset

variable {O : Type*} [CommRing O]

def fall (q : O) : ℕ → O[X]
  | 0 => 1
  | k + 1 => fall q k * (X - C ((k : O) * q))

@[simp] lemma fall_zero (q : O) : fall q 0 = 1 := rfl

lemma fall_succ (q : O) (k : ℕ) : fall q (k + 1) = fall q k * (X - C ((k : O) * q)) := rfl

def prodCoef (a b i : ℕ) : ℕ := a.choose i * b.choose i * i.factorial

lemma prodCoef_succ (a b i : ℕ) :
    prodCoef a (b + 1) (i + 1) = prodCoef a b (i + 1) + (a - i) * prodCoef a b i := by
  unfold prodCoef
  have h1 : a.choose (i + 1) * (i + 1) = a.choose i * (a - i) := Nat.choose_succ_right_eq a i
  rw [Nat.choose_succ_succ', Nat.factorial_succ]
  have : a.choose (i + 1) * (b.choose i + b.choose (i + 1)) * ((i + 1) * i.factorial)
      = (a.choose (i + 1) * (i + 1)) * b.choose i * i.factorial
        + a.choose (i + 1) * b.choose (i + 1) * ((i + 1) * i.factorial) := by ring
  rw [this, h1]; ring

lemma prodCoef_zero_right (a b : ℕ) : prodCoef a b 0 = 1 := by simp [prodCoef]

lemma prodCoef_zero_b (a i : ℕ) (hi : 0 < i) : prodCoef a 0 i = 0 := by
  simp [prodCoef, Nat.choose_eq_zero_of_lt hi]

lemma fall_mul_shift (q : O) (n b : ℕ) (hb : b ≤ n) :
    fall q n * (X - C ((b : O) * q)) = fall q (n + 1) + C (((n - b : ℕ) : O) * q) * fall q n := by
  rw [fall_succ]
  have : (X - C ((b : O) * q)) = (X - C ((n : O) * q)) + C (((n - b : ℕ) : O) * q) := by
    rw [Nat.cast_sub hb]; simp only [map_sub, map_mul]; ring
  rw [this]; ring

theorem fall_mul_fall (q : O) (a b : ℕ) :
    fall q a * fall q b
      = ∑ i ∈ range (a + 1), C ((prodCoef a b i : O) * q ^ i) * fall q (a + b - i) := by
  induction b with
  | zero =>
    rw [sum_range_succ', sum_eq_zero]
    · simp [prodCoef_zero_right]
    · intro i _; rw [prodCoef_zero_b a (i + 1) (Nat.succ_pos i)]; simp
  | succ b ih =>
    rw [fall_succ, ← mul_assoc, ih, sum_mul]
    have e1 : ∀ i ∈ range (a + 1), C ((prodCoef a b i : O) * q ^ i) * fall q (a + b - i)
        * (X - C ((b : O) * q))
        = C ((prodCoef a b i : O) * q ^ i) * fall q (a + b - i + 1)
          + C ((prodCoef a b i : O) * q ^ i) * C (((a - i : ℕ) : O) * q) * fall q (a + b - i) := by
      intro i hi
      have hi' : i ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rw [mul_assoc, fall_mul_shift q (a + b - i) b (by omega)]
      have : a + b - i - b = a - i := by omega
      rw [this]; ring
    rw [sum_congr rfl e1, sum_add_distrib, sum_range_succ' (fun i => C ((prodCoef a b i : O) * q ^ i)
      * fall q (a + b - i + 1)), sum_range_succ (fun i => C ((prodCoef a b i : O) * q ^ i)
      * C (((a - i : ℕ) : O) * q) * fall q (a + b - i))]
    rw [sum_range_succ' (fun i => C ((prodCoef a (b + 1) i : O) * q ^ i) * fall q (a + (b + 1) - i))]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, C_0, mul_zero, zero_mul, add_zero,
      prodCoef_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero]
    have e2 : ∀ i ∈ range a, C ((prodCoef a (b + 1) (i + 1) : O) * q ^ (i + 1)) * fall q (a + (b + 1) - (i + 1))
        = C ((prodCoef a b (i + 1) : O) * q ^ (i + 1)) * fall q (a + b - (i + 1) + 1)
          + C ((prodCoef a b i : O) * q ^ i) * C (((a - i : ℕ) : O) * q) * fall q (a + b - i) := by
      intro i hi
      have hi' : i < a := mem_range.mp hi
      have h3 : a + (b + 1) - (i + 1) = a + b - i := by omega
      have h4 : a + b - (i + 1) + 1 = a + b - i := by omega
      rw [h3, h4, prodCoef_succ]; simp only [Nat.cast_add, Nat.cast_mul, map_mul, map_add, pow_succ]; ring
    rw [sum_congr rfl e2, sum_add_distrib]
    have h5 : a + (b + 1) = a + b + 1 := by omega
    rw [h5]; ring

end ChangeOfWeight.BinomialWeightLine

namespace ChangeOfWeight.BinomialWeightLine
open Finset

variable {O : Type*} [CommRing O]

def prodSeq (q : O) (bz bz' : ℕ → O) (m : ℕ) : O :=
  ∑ a ∈ range (m + 1), ∑ i ∈ range (a + 1),
    bz a * bz' (m + i - a) * (prodCoef a (m + i - a) i : O) * q ^ i

lemma nat_identity (m a i : ℕ) (ha : a ≤ m) (_hi : i ≤ a) :
    m.choose a * a.choose i * (a.factorial * (m + i - a).factorial)
      = m.factorial * prodCoef a (m + i - a) i := by
  unfold prodCoef
  have h1 := Nat.choose_mul_factorial_mul_factorial ha
  have h2 := Nat.choose_mul_factorial_mul_factorial (show i ≤ m + i - a by omega)
  have h3 : m + i - a - i = m - a := by omega
  rw [h3] at h2
  rw [← h1, ← h2]; ring

lemma term_identity (q z z' : O) (bz bz' : ℕ → O)
    (hz : ∀ k, (k.factorial : O) * q ^ k * bz k = z ^ k)
    (hz' : ∀ k, (k.factorial : O) * q ^ k * bz' k = z' ^ k)
    (m a i : ℕ) (ha : a ≤ m) (hi : i ≤ a) :
    (m.factorial : O) * q ^ m * (bz a * bz' (m + i - a) * (prodCoef a (m + i - a) i : O) * q ^ i)
      = (m.choose a : O) * (a.choose i : O) * (z ^ a * z' ^ (m + i - a)) := by
  have hn : ((m.choose a * a.choose i * (a.factorial * (m + i - a).factorial) : ℕ) : O)
      = ((m.factorial * prodCoef a (m + i - a) i : ℕ) : O) := by rw [nat_identity m a i ha hi]
  push_cast at hn
  rw [← hz a, ← hz' (m + i - a)]
  have hq : q ^ m * q ^ i = q ^ a * q ^ (m + i - a) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  calc (m.factorial : O) * q ^ m * (bz a * bz' (m + i - a) * (prodCoef a (m + i - a) i : O) * q ^ i)
      = ((m.factorial : O) * (prodCoef a (m + i - a) i : O)) * (q ^ m * q ^ i) * (bz a * bz' (m + i - a)) := by ring
    _ = ((m.choose a : O) * (a.choose i : O) * ((a.factorial : O) * ((m + i - a).factorial : O)))
          * (q ^ a * q ^ (m + i - a)) * (bz a * bz' (m + i - a)) := by rw [hn, hq]
    _ = _ := by ring

lemma trinomial (z z' : O) (m : ℕ) :
    (z + z' + z * z') ^ m = ∑ a ∈ range (m + 1), ∑ i ∈ range (a + 1),
      (m.choose a : O) * (a.choose i : O) * (z ^ a * z' ^ (m + i - a)) := by
  have e : z + z' + z * z' = (z * z' + z) + z' := by ring
  rw [e, add_pow]
  refine sum_congr rfl (fun a ha => ?_)
  have ha' : a ≤ m := Nat.lt_succ_iff.mp (mem_range.mp ha)
  rw [add_pow, sum_mul, sum_mul]
  refine sum_congr rfl (fun i hi => ?_)
  have hi' : i ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have h1 : z ^ a = z ^ i * z ^ (a - i) := by rw [← pow_add]; congr 1; omega
  have h2 : z' ^ (m + i - a) = z' ^ i * z' ^ (m - a) := by rw [← pow_add]; congr 1; omega
  rw [h1, h2, mul_pow]; ring

theorem prodSeq_spec (q z z' : O) (bz bz' : ℕ → O)
    (hz : ∀ k, (k.factorial : O) * q ^ k * bz k = z ^ k)
    (hz' : ∀ k, (k.factorial : O) * q ^ k * bz' k = z' ^ k) (m : ℕ) :
    (m.factorial : O) * q ^ m * prodSeq q bz bz' m = (z + z' + z * z') ^ m := by
  rw [trinomial, prodSeq, mul_sum]
  refine sum_congr rfl (fun a ha => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun i hi => ?_)
  exact term_identity q z z' bz bz' hz hz' m a i (Nat.lt_succ_iff.mp (mem_range.mp ha))
    (Nat.lt_succ_iff.mp (mem_range.mp hi))

theorem prodSeq_eq [IsDomain O] [CharZero O] (q z z' : O) (hq : q ≠ 0) (bz bz' bw : ℕ → O)
    (hz : ∀ k, (k.factorial : O) * q ^ k * bz k = z ^ k)
    (hz' : ∀ k, (k.factorial : O) * q ^ k * bz' k = z' ^ k)
    (hw : ∀ k, (k.factorial : O) * q ^ k * bw k = (z + z' + z * z') ^ k) (m : ℕ) :
    bw m = prodSeq q bz bz' m := by
  have hne : (m.factorial : O) * q ^ m ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) (pow_ne_zero m hq)
  exact mul_left_cancel₀ hne ((hw m).trans (prodSeq_spec q z z' bz bz' hz hz' m).symm)

end ChangeOfWeight.BinomialWeightLine

namespace ChangeOfWeight.BinomialWeightLine
open Polynomial Finset

variable {O : Type*} [CommRing O]

def trunc (q : O) (b : ℕ → O) (N : ℕ) : O[X] := ∑ k ∈ range N, C (b k) * fall q k

lemma sum_range_le {M : Type*} [AddCommMonoid M] (N a : ℕ) (ha : a < N) (f : ℕ → M) :
    ∑ i ∈ range N, (if i ≤ a then f i else 0) = ∑ i ∈ range (a + 1), f i := by
  rw [← sum_filter]; congr 1; ext i; simp only [mem_filter, mem_range]; omega

def triTerm (q : O) (bz bz' : ℕ → O) (a b i : ℕ) : O[X] :=
  C (bz a * bz' b * (prodCoef a b i : O) * q ^ i) * fall q (a + b - i)

lemma trunc_mul_eq (q : O) (bz bz' : ℕ → O) (N : ℕ) :
    trunc q bz N * trunc q bz' N = ∑ x ∈ (range N ×ˢ range N ×ˢ range N).filter
      (fun x : ℕ × ℕ × ℕ => x.2.2 ≤ x.1), triTerm q bz bz' x.1 x.2.1 x.2.2 := by
  rw [sum_filter, sum_product, trunc, trunc, sum_mul]
  refine sum_congr rfl (fun a ha => ?_)
  rw [sum_product, mul_sum]
  refine sum_congr rfl (fun b _ => ?_)
  rw [sum_range_le N a (mem_range.mp ha)]
  have : C (bz a) * fall q a * (C (bz' b) * fall q b) = C (bz a * bz' b) * (fall q a * fall q b) := by
    rw [C_mul]; ring
  rw [this, fall_mul_fall, mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [triTerm, ← mul_assoc, ← C_mul]; ring_nf

lemma trunc_prodSeq_eq (q : O) (bz bz' : ℕ → O) (N : ℕ) :
    trunc q (prodSeq q bz bz') N = ∑ x ∈ (range N ×ˢ range N ×ˢ range N).filter
      (fun x : ℕ × ℕ × ℕ => x.2.1 ≤ x.1 ∧ x.2.2 ≤ x.2.1),
        triTerm q bz bz' x.2.1 (x.1 + x.2.2 - x.2.1) x.2.2 := by
  rw [sum_filter, sum_product, trunc]
  refine sum_congr rfl (fun m hm => ?_)
  have hm' := mem_range.mp hm
  rw [sum_product, prodSeq, map_sum, sum_mul]
  dsimp only
  have e : ∀ a ∈ range N, (∑ i ∈ range N, if a ≤ m ∧ i ≤ a then
      triTerm q bz bz' a (m + i - a) i else 0)
      = if a ≤ m then ∑ i ∈ range (a + 1), C (bz a * bz' (m + i - a) *
          (prodCoef a (m + i - a) i : O) * q ^ i) * fall q m else 0 := by
    intro a ha
    by_cases h : a ≤ m
    · rw [if_pos h, ← sum_range_le N a (by omega)]
      refine sum_congr rfl (fun i _ => ?_)
      by_cases hi : i ≤ a
      · rw [if_pos ⟨h, hi⟩, if_pos hi, triTerm]
        have : a + (m + i - a) - i = m := by omega
        rw [this]
      · rw [if_neg (fun hh => hi hh.2), if_neg hi]
    · rw [if_neg h]; exact sum_eq_zero (fun i _ => if_neg (fun hh => h hh.1))
  rw [sum_congr rfl e, sum_range_le N m hm']
  refine sum_congr rfl (fun a _ => ?_)
  rw [map_sum, sum_mul]

end ChangeOfWeight.BinomialWeightLine

namespace ChangeOfWeight.BinomialWeightLine
open Polynomial Finset

variable {O : Type*} [CommRing O]

theorem trunc_mul_congr (ϖ q : O) (bz bz' : ℕ → O) (hbz : ∀ k, ϖ ^ k ∣ bz k)
    (hbz' : ∀ k, ϖ ^ k ∣ bz' k) (N : ℕ) :
    C (ϖ ^ N) ∣ trunc q bz N * trunc q bz' N - trunc q (prodSeq q bz bz') N := by
  rw [trunc_mul_eq, trunc_prodSeq_eq,
    ← sum_filter_add_sum_filter_not _ (fun x : ℕ × ℕ × ℕ => x.2.2 ≤ x.2.1 ∧ x.1 + x.2.1 - x.2.2 < N), filter_filter,
    filter_filter]
  have hbij : ∑ x ∈ (range N ×ˢ range N ×ˢ range N).filter
        (fun x : ℕ × ℕ × ℕ => x.2.2 ≤ x.1 ∧ (x.2.2 ≤ x.2.1 ∧ x.1 + x.2.1 - x.2.2 < N)),
        triTerm q bz bz' x.1 x.2.1 x.2.2
      = ∑ x ∈ (range N ×ˢ range N ×ˢ range N).filter
        (fun x : ℕ × ℕ × ℕ => x.2.1 ≤ x.1 ∧ x.2.2 ≤ x.2.1),
        triTerm q bz bz' x.2.1 (x.1 + x.2.2 - x.2.1) x.2.2 := by
    refine sum_nbij' (fun x => (x.1 + x.2.1 - x.2.2, x.1, x.2.2))
      (fun x => (x.2.1, x.1 + x.2.2 - x.2.1, x.2.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b, i⟩ h
      simp only [mem_filter, mem_product, mem_range] at h ⊢; omega
    · rintro ⟨m, a, i⟩ h
      simp only [mem_filter, mem_product, mem_range] at h ⊢; omega
    · rintro ⟨a, b, i⟩ h
      simp only [mem_filter, mem_product, mem_range, Prod.mk.injEq, true_and, and_true] at h ⊢; omega
    · rintro ⟨m, a, i⟩ h
      simp only [mem_filter, mem_product, mem_range, Prod.mk.injEq, and_true] at h ⊢; omega
    · rintro ⟨a, b, i⟩ h
      simp only [mem_filter, mem_product, mem_range] at h
      have : a + b - i + i - a = b := by omega
      simp only [this]
  rw [hbij, add_sub_cancel_left]
  refine dvd_sum (fun x hx => ?_)
  obtain ⟨a, b, i⟩ := x
  have hx' : (a < N ∧ b < N ∧ i < N) ∧ i ≤ a ∧ ¬ (i ≤ b ∧ a + b - i < N) := by simpa using hx
  show C (ϖ ^ N) ∣ triTerm q bz bz' a b i
  rw [triTerm]
  refine dvd_mul_of_dvd_left (_root_.map_dvd C ?_) _
  by_cases hib : i ≤ b
  swap
  · rw [prodCoef, Nat.choose_eq_zero_of_lt (n := b) (k := i) (by omega)]; simp
  have h1 : ϖ ^ N ∣ ϖ ^ (a + b) := pow_dvd_pow ϖ (by omega)
  have h2 : ϖ ^ (a + b) ∣ bz a * bz' b := by rw [pow_add]; exact mul_dvd_mul (hbz a) (hbz' b)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (h1.trans h2) _) _

end ChangeOfWeight.BinomialWeightLine

end
