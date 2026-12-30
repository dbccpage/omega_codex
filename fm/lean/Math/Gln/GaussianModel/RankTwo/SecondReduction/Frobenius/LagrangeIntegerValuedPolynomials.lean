import Mathlib.RingTheory.Binomial
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

noncomputable section
namespace RankTwoForms.Integers.Frobenius
open Polynomial Finset

def IsDeg (c : ℕ) (φ : ℤ → ℤ) : Prop := ∃ f : ℚ[X], f.degree < c ∧ ∀ n : ℤ, f.eval (n : ℚ) = φ n

variable {c c' d : ℕ} {φ ψ : ℤ → ℤ}

namespace IsDeg

theorem mono : IsDeg c φ → c ≤ c' → IsDeg c' φ | ⟨f, d, e⟩, l => ⟨f, d.trans_le (mod_cast l), e⟩

theorem zero : IsDeg c fun _ => 0 := ⟨0, WithBot.bot_lt_coe _, by simp⟩

theorem const (a : ℤ) : IsDeg 1 fun _ => a := ⟨C a, degree_C_lt, by simp⟩

theorem add : IsDeg c φ → IsDeg c ψ → IsDeg c fun n => φ n + ψ n
  | ⟨f, d, e⟩, ⟨g, d', e'⟩ => ⟨f + g, (degree_add_le ..).trans_lt (max_lt d d'), by simp [e, e']⟩

theorem sub : IsDeg c φ → IsDeg c ψ → IsDeg c fun n => φ n - ψ n
  | ⟨f, d, e⟩, ⟨g, d', e'⟩ => ⟨f - g, (degree_sub_le ..).trans_lt (max_lt d d'), by simp [e, e']⟩

theorem const_mul (a : ℤ) : IsDeg c φ → IsDeg c fun n => a * φ n
  | ⟨f, d, e⟩ => ⟨(a : ℚ) • f, (degree_smul_le ..).trans_lt d, by simp [e]⟩

theorem sum {α : Type} {s : Finset α} {φ : α → ℤ → ℤ} (h : ∀ a ∈ s, IsDeg c (φ a)) : IsDeg c fun n => ∑ a ∈ s, φ a n := by
  rw [← sum_fn]; exact sum_induction _ _ (fun _ _ => add) zero h

theorem mul : IsDeg c φ → IsDeg c' ψ → IsDeg (c + c') fun n => φ n * ψ n := by
  rintro ⟨f, d, e⟩ ⟨g, d', e'⟩
  refine ⟨f * g, (degree_lt_iff_coeff_zero ..).2 fun k l => (coeff_mul ..).trans (sum_eq_zero fun p m => ?_), by simp [e, e']⟩
  rw [degree_lt_iff_coeff_zero] at d d'
  have := mem_antidiagonal.1 m
  exact mul_eq_zero.2 ((show c ≤ p.1 ∨ c' ≤ p.2 by omega).imp (d _) (d' _))

theorem comp (h : IsDeg c φ) (g : ℤ → ℤ) (a : ∀ n, g n = (g 1 - g 0) * n + g 0 := by intro; ring) : IsDeg c fun n => φ (g n) := by
  obtain ⟨f, d, e⟩ := h
  refine ⟨f.comp (C ((g 1 - g 0 : ℤ) : ℚ) * X + C (g 0 : ℚ)), ?_, fun n => by simp [← e, a n]⟩
  obtain rfl | z := eq_or_ne f 0; · simpa using d
  refine (degree_le_of_natDegree_le (natDegree_comp_le.trans (mul_le_of_le_one_right' natDegree_linear_le))).trans_lt ?_
  rwa [← degree_eq_natDegree z]

theorem choose (k : ℕ) : IsDeg (k + 1) (Ring.choose · k) := by
  refine ⟨(k.factorial : ℚ)⁻¹ • descPochhammer ℚ k, (degree_smul_le ..).trans_lt (degree_le_natDegree.trans_lt ?_), fun n => ?_⟩
  · rw [descPochhammer_natDegree]; exact_mod_cast k.lt_succ_self
  · rw [eval_smul, ← descPochhammer_eval_cast, eval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose]
    simp [Nat.factorial_ne_zero]

theorem eq_zero (h : IsDeg c φ) (z : ∀ d < c, φ d = 0) (n) : φ n = 0 := by
  obtain ⟨f, d, e⟩ := h
  obtain rfl := eq_zero_of_degree_lt_of_eval_index_eq_zero (v := Nat.cast) (f := f) (range c) Nat.cast_injective.injOn (by simpa)
    fun d m => by simpa [z d (mem_range.1 m)] using e d
  simpa using (e n).symm

end IsDeg

def lag (c d : ℕ) (n : ℤ) : ℤ := ∑ k ∈ range c, ((X - 1 : ℤ[X]) ^ k).coeff d * Ring.choose n k

theorem isDeg_lagrangeBasis (c d) : IsDeg c (lag c d) := .sum fun k m => ((IsDeg.choose k).mono (mem_range.1 m)).const_mul _

theorem lagrangeBasis_natCast {n : ℕ} (l : n < c) : lag c d n = if d = n then 1 else 0 := by
  rw [← coeff_X_pow, ← sub_add_cancel X 1, add_pow, sum_subset (range_mono l) fun k _ h => by simp [Nat.choose_eq_zero_of_lt (by simpa using h : n < k)]]
  simp [lag, Ring.choose_natCast]

theorem lagrangeBasis_of_nonneg_of_lt {n : ℤ} (p : 0 ≤ n) (l : n < c) : lag c d n = if d = n then 1 else 0 := by
  lift n to ℕ using p; simpa using lagrangeBasis_natCast (mod_cast l)

theorem coeff_sub_one_pow (k d : ℕ) : ((X - 1 : ℤ[X]) ^ k).coeff d = (-1) ^ (k - d) * k.choose d := by
  simpa [sub_eq_add_neg] using coeff_X_add_C_pow (-1 : ℤ) k d

theorem lagrangeBasis_eq_zero_of_le (l : c ≤ d) (n) : lag c d n = 0 :=
  sum_eq_zero fun k m => by simp [coeff_sub_one_pow, Nat.choose_eq_zero_of_lt ((mem_range.1 m).trans_le l)]

theorem abs_lagrangeBasis_le (c d n) : |lag c d n| ≤ 2 ^ (n.natAbs + 3 * c) := by
  have b (k) : |Ring.choose n k| ≤ 2 ^ (n.natAbs + k) := by
    obtain n | n := n
    · simpa [Ring.choose_natCast] using mod_cast (n.choose_le_two_pow k).trans (Nat.pow_le_pow_right two_pos (n.le_add_right k))
    · rw [Int.natAbs_negSucc, Int.negSucc_eq, Ring.choose_neg, show (n + 1 + k - 1 : ℤ) = (n + k : ℕ) by omega, Ring.choose_natCast, Units.smul_def,
        smul_eq_mul, abs_mul, Int.abs_negOnePow, one_mul]
      exact_mod_cast ((n + k).choose_le_two_pow k).trans (Nat.pow_le_pow_right two_pos (by omega))
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (2 ^ c * 2 ^ (n.natAbs + c)) fun k m => ?_).trans ?_)
  · have l := (mem_range.1 m).le
    rw [abs_mul]; gcongr
    · simpa [coeff_sub_one_pow] using mod_cast (k.choose_le_two_pow d).trans (Nat.pow_le_pow_right two_pos l)
    · exact (b k).trans (by gcongr; simp)
  · have : (c : ℤ) ≤ 2 ^ c := mod_cast Nat.lt_two_pow_self.le
    grw [card_range, nsmul_eq_mul, this]; exact le_of_eq (by ring)

theorem IsDeg.sum_mul_truncatedBinomialCoeff_lagrange (h : IsDeg c φ) (n) : ∑ d ∈ range c, φ d * lag c d n = φ n :=
  sub_eq_zero.1 (((IsDeg.sum fun d _ => (isDeg_lagrangeBasis c d).const_mul (φ d)).sub h).eq_zero (fun d l => by simp [lagrangeBasis_natCast l, l]) n)

def pair (φ : ℤ → ℤ) : ℤ[X] →ₗ[ℤ] ℤ := lsum fun n => LinearMap.mulLeft ℤ (φ n)

@[simp] theorem pair_monomial (n a) : pair φ (monomial n a) = φ n * a := by simp [pair]

variable {P : ℤ[X]}

theorem dvd_iff_pair : (X - 1) ^ c ∣ P ↔ ∀ φ, IsDeg c φ → pair φ P = 0 := by
  have t (k) : (taylor 1 P).coeff k = pair (Ring.choose · k) P := by
    induction P using Polynomial.induction_on' with
    | add _ _ a b => simp [a, b]
    | monomial n a => simp [coeff_X_add_one_pow, Ring.choose_natCast, mul_comm]
  rw [← C_1, X_sub_C_pow_dvd_iff, ← taylor_apply, X_pow_dvd_iff]; simp only [t]
  refine ⟨fun h φ d => ?_, fun h k l => h _ ((IsDeg.choose k).mono l)⟩
  have : pair φ P = ∑ d ∈ range c, φ d * ∑ k ∈ range c, ((X - 1 : ℤ[X]) ^ k).coeff d * pair (Ring.choose · k) P := by
    clear h t
    induction P using Polynomial.induction_on' with
    | add _ _ a b => simp [a, b, mul_add, sum_add_distrib]
    | monomial n a => rw [pair_monomial, ← d.sum_mul_truncatedBinomialCoeff_lagrange n]; simp [lag, sum_mul, mul_assoc]
  exact this.trans (sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (sum_eq_zero fun k m => by simp [h k (mem_range.1 m)]))

theorem exists_add_pow {A : Type} [CommRing A] (x y : A) (m n : ℕ) : ∃ u v, (x + y) ^ (m + n) = u * x ^ m + v * y ^ n := by
  simpa only [Ideal.mem_span_pair, eq_comm] using Ideal.add_pow_mem_of_pow_mem_of_le (.span {x ^ m, y ^ n}) (a := x) (b := y)
    (Ideal.subset_span (.inl rfl)) (Ideal.subset_span (.inr rfl)) (Nat.le_succ _)

theorem exists_sub_pow {A : Type} [CommRing A] {q : ℕ} (p : q.Prime) (x y : A) : ∃ u, x ^ q - y ^ q = q * u + (x - y) ^ q := by
  obtain ⟨u, e⟩ := exists_add_pow_prime_eq p (x - y) y
  rw [sub_add_cancel] at e
  exact ⟨(x - y) * y * u, by linear_combination e⟩

theorem pow_dvd_sub_sum_lagrangeBasis {q θ L : ℕ} (p : q.Prime) (h : IsDeg c ψ) (h' : IsDeg (q * c') φ) (l : θ + c' + c ≤ L) (n : ℕ) :
    (q : ℤ) ^ θ ∣ ψ n * φ (q * n) - ∑ d ∈ range L, ψ d * φ (q * d) * lag L d n := by
  let P := monomial n (ψ n) - ∑ d ∈ range L, monomial d (ψ d * lag L d n)
  obtain ⟨G, e⟩ : (X - 1) ^ (θ + c') ∣ P := dvd_iff_pair.2 fun χ k => by simpa [P, sub_eq_zero, mul_assoc] using (((k.mul h).mono l).sum_mul_truncatedBinomialCoeff_lagrange n).symm
  obtain ⟨w, a⟩ := exists_sub_pow p (X : ℤ[X]) 1
  obtain ⟨u, v, b⟩ := exists_add_pow (q * w) ((X - 1) ^ q) θ c'
  have : expand ℤ q P = (q : ℤ) ^ θ • (u * w ^ θ * expand ℤ q G) + (X - 1) ^ (q * c') * (v * expand ℤ q G) := by
    rw [one_pow] at a
    rw [e, map_mul, map_pow, map_sub, expand_X, map_one, a, b, pow_mul]; simp; ring
  replace := congrArg (pair φ) this
  rw [map_add, dvd_iff_pair.1 (dvd_mul_right ..) φ h', map_smul, add_zero] at this
  refine ⟨_, .trans ?_ this⟩
  simp [P, mul_comm, mul_left_comm, mul_assoc]

end RankTwoForms.Integers.Frobenius
