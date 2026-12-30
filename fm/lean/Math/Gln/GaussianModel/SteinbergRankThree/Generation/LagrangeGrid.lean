import Mathlib.Algebra.Algebra.Operations
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

namespace SteinbergRankThree.CoordinateGeneration
open Finset Submodule

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] {ι : Type*} {𝔫 : Submodule R B} {x y : B}

variable (R B) in
def mult (n : ℕ) : Submodule R B := R ∙ (n : B)

theorem mem_mult_mul {n} : x ∈ mult R B n * 𝔫 ↔ ∃ y ∈ 𝔫, n * y = x := mem_span_singleton_mul

theorem mult_mul (m n) : mult R B (m * n) = mult R B m * mult R B n := by simp [mult, span_mul_span]

@[simp] theorem mult_one : mult R B 1 = 1 := by simp [mult, one_eq_span]

theorem mult_pow (m n) : mult R B (m ^ n) = mult R B m ^ n := by induction n <;> simp [pow_succ, mult_mul, *]

theorem mult_prod (s : Finset ι) (f : ι → ℕ) : mult R B (∏ i ∈ s, f i) = ∏ i ∈ s, mult R B (f i) := by
  induction s using cons_induction <;> simp [mult_mul, *]

theorem mult_le_one (n) : mult R B n ≤ 1 := (span_singleton_le_iff_mem ..).2 (by simpa using algebraMap_mem (A := B) (n : R))

theorem mult_mul_le {n} : mult R B n * 𝔫 ≤ 𝔫 := mul_le_of_le_one_left' (mult_le_one n)

theorem mult_le {m n} (h : m ∣ n) : mult R B n ≤ mult R B m := by
  obtain ⟨k, rfl⟩ := h
  rw [mul_comm, mult_mul]; exact mult_mul_le

theorem prod_mem_prod {s : Finset ι} {f : ι → B} {M : ι → Submodule R B} (h : ∀ i ∈ s, f i ∈ M i) : ∏ i ∈ s, f i ∈ ∏ i ∈ s, M i := by
  induction s using cons_induction with
  | empty => exact one_le.1 le_rfl
  | cons a s _ k => rw [prod_cons, prod_cons]; exact mul_mem_mul (h a (by simp)) (k fun i m => h i (by simp [m]))

theorem prod_sub_pow_mem {s : Finset ι} {f : ι → B} {n} (v : x ∈ 𝔫) (h : ∀ i ∈ s, f i - x ∈ mult R B n * 𝔫) :
    ∏ i ∈ s, f i - x ^ #s ∈ mult R B n * 𝔫 ^ #s := by
  induction s using cons_induction with
  | empty => simp
  | cons a s _ k =>
    have m := h a (by simp)
    have b := mul_mem_mul (k fun i m => h i (by simp [m])) (by simpa using add_mem (mult_mul_le m) v : f a ∈ 𝔫)
    have c := mul_mem_mul m (pow_mem_pow _ v #s)
    rw [mul_right_comm] at c
    rw [prod_cons, card_cons, pow_succ 𝔫, ← mul_assoc]
    convert add_mem b c using 1; ring

theorem intCast_mul_mem (n : ℤ) (h : x ∈ 𝔫) : n * x ∈ 𝔫 := by simpa using zsmul_mem h n

theorem natCast_mul_mem (n : ℕ) (h : x ∈ 𝔫) : n * x ∈ 𝔫 := by simpa using nsmul_mem h n

private theorem prod_gcd (q : ℕ) (h : q ≠ 0) (t : ℤ) : ∏ m ∈ range q, Int.gcd (m + t) q = ∏ m ∈ range q, Int.gcd m q := by
  have k (t : ℤ) : ∏ m ∈ range q, Int.gcd (m + (t + 1)) q = ∏ m ∈ range q, Int.gcd (m + t) q := by
    have := (prod_range_succ' (fun m : ℕ => Int.gcd (m + t) q) q).symm.trans (prod_range_succ _ q)
    simpa [h, add_assoc, add_comm t] using this
  induction t with
  | zero => simp
  | succ t e => rw [k, e]
  | pred t e => rw [← k, sub_add_cancel, e]

variable {p : ℕ} [hp : Fact p.Prime] (unit : ∀ n : ℕ, ¬p ∣ n → IsUnit (n : R)) (inv : IsUnit (p : B))
include unit inv

private theorem lagrange_line {j d : ℕ} (e : p ^ j = d + 1) (V P : B) : ∃ L : B,
    (∀ 𝔫 : Submodule R B, V ∈ 𝔫 → P ∈ 𝔫 → p ^ d * L ∈ 𝔫 ^ d) ∧ ∀ (𝔫 : Submodule R B) (g : ℤ), V ∈ 𝔫 → P - g * V ∈ mult R B (p ^ j) * 𝔫 →
      ((p : ℤ) ^ j ∣ g → L - V ^ d ∈ mult R B p * 𝔫 ^ d) ∧ L ∈ mult R B (p ^ j / Int.gcd g (p ^ j : ℕ)) * 𝔫 ^ d := by
  have p0 := hp.out.ne_zero
  have a (m : Fin d) : ∃ (i u : ℕ) (r : R), i < j ∧ m + 1 = p ^ i * u ∧ r * u = 1 ∧ (m + 1 : ℕ).gcd (p ^ j) = p ^ i := by
    obtain ⟨i, u, n, k⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.succ_ne_zero m) p hp.out.ne_one
    obtain ⟨r, h⟩ := (unit u n).exists_left_inv
    have l : i < j := (Nat.pow_lt_pow_iff_right hp.out.one_lt).1 ((Nat.le_of_dvd m.1.succ_pos ⟨u, k⟩).trans_lt (by omega))
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le l.le
    refine ⟨i, u, r, l, k, h, ?_⟩
    rw [← Nat.succ_eq_add_one, k, pow_add, Nat.gcd_mul_left, (hp.out.coprime_iff_not_dvd.2 n).symm.pow_right c, mul_one]
  choose i u r lt eq ru gc using a
  obtain ⟨q, pq⟩ := inv.exists_right_inv
  have pq' (n : ℕ) : (p : B) ^ n * q ^ n = 1 := by rw [← mul_pow, pq, one_pow]
  let f (m : Fin d) := r m • (P + (m + 1 : ℕ) * V)
  refine ⟨q ^ (∑ m, i m) * ∏ m, f m, fun 𝔫 v h => ?_, fun 𝔫 g v h => ?_⟩
  · have l : ∑ m, i m ≤ d := by
      refine le_trans ((padicValNat_dvd_iff_le d.factorial_ne_zero).1 ?_) (padicValNat_factorial_le p d)
      rw [← prod_pow_eq_pow_sum, ← prod_range_add_one_eq_factorial, prod_range]
      exact prod_dvd_prod_of_dvd _ _ fun m _ => ⟨_, eq m⟩
    have k := prod_mem_prod (s := univ) (f := f) (M := fun _ => 𝔫) fun m _ => smul_mem _ _ (add_mem h (natCast_mul_mem _ v))
    rw [← pow_sub_mul_pow (p : B) l, mul_assoc, ← mul_assoc _ (q ^ _), pq']
    simpa using natCast_mul_mem (p ^ (d - ∑ m, i m)) k
  obtain ⟨x, hx, ex⟩ := mem_mult_mul.1 h
  obtain rfl : P = p ^ j * x + g * V := by push_cast at ex; rw [ex]; ring
  constructor
  · rintro ⟨g, rfl⟩
    rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    convert prod_sub_pow_mem (s := univ) (f := fun m => q ^ i m * f m) (n := p) v fun m _ => ?_ using 3 <;> try simp
    obtain ⟨c, k⟩ := Nat.exists_eq_add_of_lt (lt m)
    refine mem_mult_mul.2 ⟨_, smul_mem _ (r m) (natCast_mul_mem (p ^ c) (add_mem hx (intCast_mul_mem g v))), ?_⟩
    have ru := congrArg (algebraMap R B) (ru m)
    simp only [f, eq m, k, Algebra.smul_def, map_mul, map_natCast, map_one] at ru ⊢; push_cast
    linear_combination (-V) * ru - (algebraMap R B (r m) * (p ^ (c + 1) * (x + g * V) + u m * V)) * pq' (i m)
  · have k := prod_mem_prod (s := univ) (f := f) (M := fun m => mult R B (Int.gcd ((m + 1 : ℕ) + g) (p ^ j : ℕ)) * 𝔫) fun m _ => by
      obtain ⟨a, ha⟩ := Int.gcd_dvd_left ((m + 1 : ℕ) + g) (p ^ j : ℕ)
      obtain ⟨b, hb⟩ := Int.gcd_dvd_right ((m + 1 : ℕ) + g) (p ^ j : ℕ)
      generalize Int.gcd _ _ = w at *
      refine smul_mem _ _ (mem_mult_mul.2 ⟨_, add_mem (intCast_mul_mem a v) (intCast_mul_mem b hx), ?_⟩)
      apply_fun (Int.cast : ℤ → B) at ha hb; push_cast at ha hb ⊢
      linear_combination (-V) * ha - x * hb
    have w : ∏ m : Fin d, Int.gcd ((m + 1 : ℕ) + g) (p ^ j : ℕ) = p ^ (∑ m, i m) * (p ^ j / Int.gcd g (p ^ j : ℕ)) := by
      have c := prod_gcd (p ^ j) (by positivity) g
      rw [show range (p ^ j) = range (d + 1) by rw [e], prod_range_succ', prod_range_succ', prod_range, prod_range] at c
      simp only [Int.gcd_natCast_natCast, gc, prod_pow_eq_pow_sum, Nat.gcd_zero_left] at c
      rw [← Nat.mul_div_assoc _ (Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right ..)), ← c, Nat.cast_zero, zero_add,
        Nat.mul_div_cancel _ (Int.gcd_pos_of_ne_zero_right _ (by positivity))]
    rw [prod_mul_distrib, ← mult_prod, w, mult_mul, mul_assoc, mem_mult_mul] at k
    obtain ⟨y, m, k⟩ := k
    rw [← k, ← mul_assoc, Nat.cast_pow (α := B), mul_comm (q ^ _), pq']; simpa using m

omit unit inv hp in
theorem exists_split (x y : B) (n : ℕ) : ∃ χ : B, (∀ (c : B) (M : Submodule R B), c * x ∈ M → c * y ∈ M → c ^ (2 * n) * χ ∈ M ^ (2 * n)) ∧
    ∀ (k : ℕ) (M : Submodule R B), (x ∈ mult R B k * M → y ∈ M → χ ∈ mult R B (k ^ n) * M ^ (2 * n)) ∧
      (x ∈ M → y ∈ mult R B k * M → χ - (x + y) ^ (2 * n) ∈ mult R B (k ^ n) * M ^ (2 * n)) := by
  have t {x y : B} {k M a b} (h : x ∈ mult R B k * M) (h' : y ∈ M) (e : a + b = 2 * n) (l : n ≤ a) :
      x ^ a * y ^ b ∈ mult R B (k ^ n) * M ^ (2 * n) := by
    have := mul_mem_mul (pow_mem_pow _ h a) (pow_mem_pow _ h' b)
    rw [mul_pow, mul_assoc, ← pow_add, e, ← mult_pow] at this
    exact mul_le_mul' (mult_le (pow_dvd_pow k l)) le_rfl this
  refine ⟨∑ m ∈ antidiagonal (2 * n) with n ≤ m.1, (2 * n).choose m.1 • (x ^ m.1 * y ^ m.2), fun c M a b => ?_, fun k M => ⟨fun a b => ?_, fun a b => ?_⟩⟩
  · rw [mul_sum]; refine sum_mem fun m h => ?_
    rw [mul_smul_comm]; refine nsmul_mem ?_ _
    rw [← mem_antidiagonal.1 (mem_filter.1 h).1, pow_add M]
    convert mul_mem_mul (pow_mem_pow _ a m.1) (pow_mem_pow _ b m.2) using 1; ring
  · exact sum_mem fun m h => nsmul_mem (t a b (mem_antidiagonal.1 (mem_filter.1 h).1) (mem_filter.1 h).2) _
  · rw [(Commute.all x y).add_pow', ← sum_filter_add_sum_filter_not (antidiagonal _) (n ≤ ·.1), sub_add_cancel_left]
    refine neg_mem (sum_mem fun m h => nsmul_mem ?_ _)
    rw [mem_filter, mem_antidiagonal] at h
    rw [mul_comm (x ^ _)]; exact t b a (by omega) (by omega)

variable {σ : Type*} [Fintype σ]

def gridDegree (p m j n : ℕ) : ℕ := (p ^ j - 1) * m * (4 * n)

theorem exists_lagrange (j n : ℕ) (V : B) (P : σ → B) : let e := gridDegree p (Fintype.card σ) j n
    ∃ χ : B, (∀ 𝔫 : Submodule R B, V ∈ 𝔫 → (∀ i, P i ∈ 𝔫) → p ^ e * χ ∈ 𝔫 ^ e) ∧
      ∀ (𝔫 : Submodule R B) (g : σ → ℤ), V ∈ 𝔫 → (∀ i, P i - g i * V ∈ mult R B (p ^ j) * 𝔫) → ∃ k ≤ j, (∀ i, (p : ℤ) ^ (j - k) ∣ g i) ∧
        χ - (if ∀ i, (p : ℤ) ^ j ∣ g i then V ^ e else 0) ∈ mult R B (p ^ ((k + 1) * n)) * 𝔫 ^ e := by
  classical
  intro e
  have p0 := hp.out.pos
  choose L bd hL using fun i => lagrange_line unit inv (Nat.sub_add_cancel (Nat.one_le_pow j p p0)).symm V (P i)
  set D := (p ^ j - 1) * Fintype.card σ with hD
  have he : e = D * (2 * (2 * n)) := by simp only [e, gridDegree, D]; ring
  obtain ⟨χ, b, h⟩ := exists_split (R := R) (∏ i, L i) (V ^ D - ∏ i, L i) (2 * n)
  rw [he]; simp only [pow_mul _ D]
  refine ⟨χ, fun 𝔫 v m => ?_, fun 𝔫 g v m => ?_⟩
  · have a : p ^ D * ∏ i, L i ∈ 𝔫 ^ D := by
      simpa [prod_mul_distrib, D, pow_mul] using prod_mem_prod (s := univ) fun i _ => bd i 𝔫 v (m i)
    exact b _ _ a (mul_sub (α := B) .. ▸ sub_mem (by simpa using natCast_mul_mem (p ^ D) (pow_mem_pow _ v D)) a)
  replace hL i := hL i 𝔫 (g i) v (m i)
  split_ifs with c
  · have a : ∏ i, L i - V ^ D ∈ mult R B p * 𝔫 ^ D := by
      simpa [D, pow_mul] using prod_sub_pow_mem (s := univ) (pow_mem_pow _ v _) fun i _ => (hL i).1 (c i)
    have := (h p _).2 (by simpa using add_mem (mult_mul_le a) (pow_mem_pow _ v D)) (by simpa using neg_mem a)
    rw [add_sub_cancel] at this
    exact ⟨0, by simp, c, mul_le_mul' (mult_le (pow_dvd_pow p (by omega))) le_rfl this⟩
  obtain ⟨a, l, d, i, nd⟩ : ∃ a < j, (∀ i, (p : ℤ) ^ a ∣ g i) ∧ ∃ i, ¬(p : ℤ) ^ (a + 1) ∣ g i := by
    by_contra! k
    suffices ∀ a ≤ j, ∀ i, (p : ℤ) ^ a ∣ g i from c (this j le_rfl)
    intro a l; induction a with
    | zero => simp
    | succ a ih => exact k a l (ih (by omega))
  have a' : ∏ i, L i ∈ mult R B (p ^ (j - a)) * 𝔫 ^ D := by
    have := prod_mem_prod (s := univ) fun i _ => (hL i).2
    rw [prod_mul_distrib, ← mult_prod, prod_const, ← pow_mul] at this
    refine mul_le_mul' (mult_le (dvd_trans ?_ (dvd_prod_of_mem _ (mem_univ i)))) le_rfl this
    obtain ⟨b, lb, eb⟩ := (Nat.dvd_prime_pow hp.out).1 (Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right (g i) (p ^ j : ℕ)))
    have : b ≤ a := not_lt.1 fun l => nd ((pow_dvd_pow _ l).trans (by simpa only [eb, Nat.cast_pow p b] using Int.gcd_dvd_left (g i) (p ^ j : ℕ)))
    rw [eb, Nat.pow_div lb p0]; exact pow_dvd_pow p (by omega)
  have := (h _ _).1 a' (sub_mem (pow_mem_pow _ v D) (mult_mul_le a'))
  rw [← pow_mul p] at this; rw [sub_zero]
  have k : (j - a + 1) * n ≤ (j - a) * (2 * n) := by rw [← mul_assoc]; gcongr; omega
  exact ⟨j - a, by omega, by rwa [Nat.sub_sub_self l.le], mul_le_mul' (mult_le (pow_dvd_pow p k)) le_rfl this⟩

end SteinbergRankThree.CoordinateGeneration
