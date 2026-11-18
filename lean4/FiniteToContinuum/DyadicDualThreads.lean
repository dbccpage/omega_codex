import WitnessedDifference.DyadicPresentation

/-!
# Dyadic dual threads

Core-only Lean 4.33, no Mathlib, no `Classical.choice`. New statements for stage 2 of
`atlas/030_finite_to_continuum/code/pontryagin_duality.py` (the "unbounded period declaration",
which the legacy code records as a modelling choice) and for the first point of section 4 of
`atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/01_substantiated/
cs_q_presentation_completion.md` (no finite prefix separates integer threads from the others;
written there, not mechanized). Section 3 there (the topology argument) and the excluded family
`sum_{2r<n} 4^r` of section 4, which is `-1/3`, are not carried; the thread used here is `+1/3`.

Along the dyadic tower Z/2^n -> Z/2^(n+1), `m ↦ 2m` (DER-67), restricting the character of
index `k` at level `n+1` gives the character of index `k mod 2^n` at level `n`
(`restriction_is_reduction`, from `tower_pairing` and `pairing_restriction`). A compatible
choice of one index per level is a `Thread`. Every integer, negative ones included, gives a
thread (`intThread`). The inverse-of-three thread (`3 * t n ≡ 1 mod 2^n` at every level) is a
thread, and it is the thread of no integer (`third_not_integer`, `third_thread_not_integer`);
yet each finite prefix of every thread agrees with the thread of a natural number. So the finite
tower does not single out the integers among its dual threads: reading the dual as Z, and hence
its own dual as the circle U(1), is a further choice (OWED: integer selection). The 2-adic
integers, the topology on Z[1/2]/Z and the circle are not constructed; `fiber` and
`two_pow_succ` are helpers for `third_spec`.
-/

namespace FiniteToContinuum.DyadicDualThreads

open WitnessedDifference.DyadicPresentation

/-- Restriction along `m ↦ 2m` is reduction of the index mod `2^n`. -/
theorem restriction_is_reduction (n k m : Nat) :
    (k * (2 * m)) % order (n + 1) = 2 * (((k % order n) * m) % order n) := by
  rw [tower_pairing, pairing_restriction]

theorem order_eq_pow (n : Nat) : order n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [order, ih, Nat.pow_succ, Nat.mul_comm]


/-- A compatible thread of dual indices along the dyadic tower. -/
structure Thread where
  t : Nat → Nat
  lt : ∀ n, t n < 2 ^ n
  compat : ∀ n, t (n + 1) % 2 ^ n = t n

/-- Fiber of reduction from modulus `2P` to `P`. -/
theorem fiber (P b : Nat) (hb : b < 2 * P) : b = b % P ∨ b = b % P + P := by
  rcases Nat.lt_or_ge b P with h | h
  · left; rw [Nat.mod_eq_of_lt h]
  · right
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega

/-- The recursive inverse-of-three thread. -/
def third : Nat → Nat
  | 0 => 0
  | n + 1 => if (3 * third n) % 2 ^ (n + 1) = 1 % 2 ^ (n + 1) then third n
             else third n + 2 ^ n

theorem two_pow_succ (n : Nat) : 2 ^ (n + 1) = 2 * 2 ^ n := by
  rw [Nat.pow_succ, Nat.mul_comm]

theorem third_spec (n : Nat) : third n < 2 ^ n ∧ (3 * third n) % 2 ^ n = 1 % 2 ^ n := by
  induction n with
  | zero => simp [third]
  | succ n ih =>
    obtain ⟨hlt, hmod⟩ := ih
    have hP : 0 < 2 ^ n := Nat.two_pow_pos n
    simp only [third]
    rw [two_pow_succ]
    generalize 2 ^ n = P at hlt hmod hP
    generalize third n = t at hlt hmod
    by_cases h : (3 * t) % (2 * P) = 1 % (2 * P)
    · rw [if_pos h]; exact ⟨by omega, h⟩
    · rw [if_neg h]
      refine ⟨by omega, ?_⟩
      have hdvd : P ∣ 2 * P := ⟨2, Nat.mul_comm 2 P⟩
      have h2P : 0 < 2 * P := by omega
      have hb := fiber P ((3 * t) % (2 * P)) (Nat.mod_lt _ h2P)
      have hc := fiber P (1 % (2 * P)) (Nat.mod_lt _ h2P)
      rw [Nat.mod_mod_of_dvd _ hdvd] at hb hc
      rw [hmod] at hb
      have key : (3 * t) % (2 * P) + 3 * P = 1 % (2 * P) + 2 * P ∨
          (3 * t) % (2 * P) + 3 * P = 1 % (2 * P) + 2 * P + 2 * P := by omega
      have e : 3 * (t + P) % (2 * P) = ((3 * t) % (2 * P) + 3 * P) % (2 * P) := by
        rw [Nat.mul_add, Nat.add_mod, Nat.add_mod_mod]
      rw [e]
      rcases key with k | k
      · rw [k, Nat.add_mod_right, Nat.mod_mod]
      · rw [k, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_mod]

/-- The inverse-of-three thread as a compatible dual thread. -/
def thirdThread : Thread where
  t := third
  lt n := (third_spec n).1
  compat n := by
    simp only [third]
    split
    · exact Nat.mod_eq_of_lt (third_spec n).1
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt (third_spec n).1]

/-- An integer divisible by every power of two is zero. -/
theorem eq_zero_of_all_pow_dvd (a : Int) (h : ∀ n : Nat, ((2 : Int) ^ n) ∣ a) : a = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h a.natAbs)
  rw [Int.natAbs_pow]
  exact Nat.lt_two_pow_self

/-- The inverse-of-three thread is the thread of no integer. -/
theorem third_not_integer :
    ¬ ∃ m : Int, ∀ n : Nat, m % ((2 : Int) ^ n) = ((third n : Nat) : Int) := by
  intro ⟨m, hm⟩
  have hall : ∀ n : Nat, ((2 : Int) ^ n) ∣ 3 * m - 1 := by
    intro n
    have hs := (third_spec n).2
    have hcast : ((3 * third n % 2 ^ n : Nat) : Int) = ((1 % 2 ^ n : Nat) : Int) := by rw [hs]
    simp only [Int.natCast_emod, Int.natCast_mul, Int.natCast_pow] at hcast
    rw [← hm n] at hcast
    have h3 : (3 * m) % ((2 : Int) ^ n) = 1 % ((2 : Int) ^ n) := by
      have e : (3 * m) % ((2 : Int) ^ n) = (3 * (m % ((2 : Int) ^ n))) % ((2 : Int) ^ n) := by
        rw [Int.mul_emod, Int.mul_emod 3 (m % _), Int.emod_emod]
      rw [e]; exact hcast
    apply Int.dvd_of_emod_eq_zero
    rw [Int.sub_emod, h3, Int.sub_self, Int.zero_emod]
  have := eq_zero_of_all_pow_dvd _ hall
  omega

/-- Every integer, negative ones included, gives a compatible residue thread. -/
theorem integer_thread_compat (m : Int) (n : Nat) :
    (m % ((2 : Int) ^ (n + 1))) % ((2 : Int) ^ n) = m % ((2 : Int) ^ n) := by
  apply Int.emod_emod_of_dvd
  exact ⟨2, by rw [Int.pow_succ]⟩

theorem integer_thread_bounds (m : Int) (n : Nat) :
    0 ≤ m % ((2 : Int) ^ n) ∧ m % ((2 : Int) ^ n) < (2 : Int) ^ n := by
  have hp : (0 : Int) < (2 : Int) ^ n := Int.pow_pos (by decide)
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hp⟩

/-- The thread of an integer: level `n` index `m mod 2^n`. -/
def intThread (m : Int) : Thread where
  t n := (m % ((2 : Int) ^ n)).toNat
  lt n := by
    have b := integer_thread_bounds m n
    have hp : (((2 ^ n : Nat)) : Int) = (2 : Int) ^ n := by simp
    omega
  compat n := by
    apply Int.ofNat.inj
    have h := integer_thread_compat m n
    have b1 := integer_thread_bounds m (n + 1)
    have b0 := integer_thread_bounds m n
    simp only [Int.ofNat_eq_natCast, Int.natCast_emod, Int.natCast_pow,
      Int.toNat_of_nonneg b1.1, Int.toNat_of_nonneg b0.1]
    simpa using h

/-- The inverse-of-three thread is the thread of no integer, stated with `Thread`. -/
theorem third_thread_not_integer (m : Int) : (intThread m).t ≠ thirdThread.t := by
  intro h
  apply third_not_integer
  refine ⟨m, fun n => ?_⟩
  have e := congrFun h n
  have b := integer_thread_bounds m n
  show m % ((2 : Int) ^ n) = ((third n : Nat) : Int)
  rw [← Int.toNat_of_nonneg b.1]
  exact congrArg _ e

/-- Any thread agrees with a natural number on every finite prefix. -/
theorem prefix_agrees_with_natural (T : Thread) (n : Nat) :
    ∀ j, j ≤ n → T.t n % 2 ^ j = T.t j := by
  induction n with
  | zero => intro j hj; have : j = 0 := by omega
            subst this; have := T.lt 0; simp at this ⊢; omega
  | succ n ih =>
    intro j hj
    rcases Nat.lt_or_ge j (n + 1) with h | h
    · have hdvd : 2 ^ j ∣ 2 ^ n := Nat.pow_dvd_pow 2 (by omega)
      rw [← Nat.mod_mod_of_dvd _ hdvd, T.compat n]
      exact ih j (by omega)
    · have : j = n + 1 := by omega
      subst this; exact Nat.mod_eq_of_lt (T.lt _)

/-- So no finite prefix separates the inverse-of-three thread from an integer thread. -/
theorem third_prefix_is_natural (n : Nat) :
    ∀ j, j ≤ n → ((third n : Nat) : Int) % ((2 : Int) ^ j) = ((third j : Nat) : Int) := by
  intro j hj
  have h := prefix_agrees_with_natural thirdThread n j hj
  have hc : (((third n % 2 ^ j) : Nat) : Int) = ((third j : Nat) : Int) := by
    rw [show third n % 2 ^ j = third j from h]
  exact_mod_cast hc

end FiniteToContinuum.DyadicDualThreads
