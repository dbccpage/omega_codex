import FiniteToContinuum.CharacterOrthogonality

/-!
# Dyadic character stabilization

Core-only Lean 4.33, no Mathlib, no `Classical.choice`. A port, with new statements, of the
finite part of `atlas/030_finite_to_continuum/lean4/circle_haar.lean` (`circleCharacter_trivial_iff`,
`finiteCircleAverage_eq`, `finiteCircleAverage_eq_haar`, `dyadic_character_haar_limit`,
`polynomial_haar_limit`) and of sections 1 and 2 of `code/continuous_haar_limit.py`, whose
`discrete_sum_at_level` returns the indicator by definition and evaluates no character.

Here a character sum is computed. Given exact scalars `S` without zero divisors and an element
`ζ` with `ζ^N = 1` and `ζ^j ≠ 1` for `0 < j < N` (a primitive `N`-th root), the character of an
integer frequency `k` is `x ↦ ζ^(e*x)` with `e = (k mod N)`; it is trivial exactly when `N`
divides `k`, and its sum over Z/N is zero when `k` is not a multiple of `N` and `N` copies of
`1` when it is. If `|k| < N` the sum is therefore `N` ones for `k = 0` and zero otherwise (no
aliasing). Normalized by an inverse of `N` ones (when the scalars have one) the sum is `[k = 0]`,
the same value at every such `N`: along primitive `2^n`-th roots the normalized level-`n` sum is
constant, equal to `[k = 0]`, from the first level with `2^n > |k|` on. The unnormalized `k = 0`
sum is `2^n` ones and grows with `n`. Every finite Laurent polynomial with coefficients in `S`
sums at such a level to its constant coefficient times `2^n` ones.

Not carried: the existence of such a family for every `n` in one scalar ring, and its
compatibility `ζ(n+1)^2 = ζ(n)` (OWED: primitive root tower); the identification of the
normalized value with the Haar integral on the circle (OWED: circle dual and Haar). Over the
integers there is no primitive `2^n`-th root for `n >= 2` (fixture below), so no scalar ring of
this repository instantiates the family beyond `n = 1`.
-/

namespace FiniteToContinuum.DyadicCharacterStabilization

open FiniteToContinuum.CharacterOrthogonality

variable {R : Type} (S : Scalars R)

def pow (z : R) : Nat → R
  | 0 => S.one
  | n + 1 => S.mul (pow z n) z

theorem one_mul (a : R) : S.mul S.one a = a := by rw [S.mul_comm, S.mul_one]

theorem pow_add (z : R) (m n : Nat) : pow S z (m + n) = S.mul (pow S z m) (pow S z n) := by
  induction n with
  | zero => simp only [Nat.add_zero, pow, S.mul_one]
  | succ n ih => rw [← Nat.add_assoc]; simp only [pow]; rw [ih, S.mul_assoc]

theorem one_pow (n : Nat) : pow S S.one n = S.one := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pow, ih, S.mul_one]

theorem pow_mul (z : R) (m n : Nat) : pow S z (m * n) = pow S (pow S z m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, pow_add, ih]; rfl

/-- `ζ` is a primitive `N`-th root of one. -/
structure PrimitiveRoot (N : Nat) (ζ : R) : Prop where
  pos : 0 < N
  period : pow S ζ N = S.one
  primitive : ∀ j, 0 < j → j < N → pow S ζ j ≠ S.one

theorem pow_mod {N : Nat} {ζ : R} (h : PrimitiveRoot S N ζ) (m : Nat) :
    pow S ζ m = pow S ζ (m % N) := by
  conv => lhs; rw [← Nat.mod_add_div m N]
  rw [pow_add, pow_mul, h.period, one_pow, S.mul_one]

/-- The character of exponent `e` of Z/N. -/
def charOf {N : Nat} {ζ : R} (h : PrimitiveRoot S N ζ) (e : Nat) : Character S N where
  χ x := pow S ζ (e * x)
  map_zero := by simp only [Nat.mul_zero]; rfl
  map_add x y := by rw [Nat.mul_add, pow_add]
  period := by rw [Nat.mul_comm, pow_mul, h.period, one_pow]

/-- Exponent of an integer frequency at modulus `N`. -/
def expo (N : Nat) (k : Int) : Nat := (k % (N : Int)).toNat

theorem expo_lt (N : Nat) (k : Int) (hN : 0 < N) : expo N k < N := by
  unfold expo
  have h0 : 0 ≤ k % (N : Int) := Int.emod_nonneg _ (by omega)
  have h1 : k % (N : Int) < (N : Int) := Int.emod_lt_of_pos _ (by omega)
  omega

theorem expo_zero_iff (N : Nat) (k : Int) (hN : 0 < N) :
    expo N k = 0 ↔ (N : Int) ∣ k := by
  unfold expo
  have h0 : 0 ≤ k % (N : Int) := Int.emod_nonneg _ (by omega)
  constructor
  · intro h; apply Int.dvd_of_emod_eq_zero; omega
  · intro h; rw [Int.emod_eq_zero_of_dvd h]; rfl

/-- Character of an integer frequency. -/
def freqChar {N : Nat} {ζ : R} (h : PrimitiveRoot S N ζ) (k : Int) : Character S N :=
  charOf S h (expo N k)

/-- A frequency character is trivial exactly on the multiples of `N` (legacy
`circleCharacter_trivial_iff`). -/
theorem freq_trivial_iff {N : Nat} {ζ : R} (h : PrimitiveRoot S N ζ) (k : Int) :
    (∀ x, (freqChar S h k).χ x = S.one) ↔ (N : Int) ∣ k := by
  constructor
  · intro ht
    apply (expo_zero_iff N k h.pos).mp
    rcases Nat.eq_zero_or_pos (expo N k) with h0 | h0
    · exact h0
    · have h1 := ht 1
      exact absurd (by simpa [freqChar, charOf] using h1) (h.primitive _ h0 (expo_lt N k h.pos))
  · intro hk x
    show pow S ζ (expo N k * x) = S.one
    rw [(expo_zero_iff N k h.pos).mpr hk, Nat.zero_mul]; rfl

/-- Level sum: zero off the multiples of `N`. -/
theorem freq_sum_nonmultiple (hz : NoZeroDivisors S) {N : Nat} {ζ : R}
    (h : PrimitiveRoot S N ζ) (k : Int) (hk : ¬ (N : Int) ∣ k) :
    sumTo S (freqChar S h k).χ N = S.zero := by
  apply nontrivial_sum_zero S hz N (freqChar S h k) 1
  show pow S ζ (expo N k * 1) ≠ S.one
  rw [Nat.mul_one]
  apply h.primitive _ _ (expo_lt N k h.pos)
  rcases Nat.eq_zero_or_pos (expo N k) with h0 | h0
  · exact absurd ((expo_zero_iff N k h.pos).mp h0) hk
  · exact h0

/-- Level sum: `N` ones on the multiples of `N`. -/
theorem freq_sum_multiple {N : Nat} {ζ : R} (h : PrimitiveRoot S N ζ) (k : Int)
    (hk : (N : Int) ∣ k) :
    sumTo S (freqChar S h k).χ N = sumTo S (fun _ => S.one) N := by
  apply trivial_sum
  intro x
  show pow S ζ (expo N k * x) = S.one
  rw [(expo_zero_iff N k h.pos).mpr hk, Nat.zero_mul]; rfl

/-- No aliasing below the modulus: for `|k| < N` the sum is `N` ones at `k = 0`, else zero. -/
theorem alias_free (hz : NoZeroDivisors S) {N : Nat} {ζ : R} (h : PrimitiveRoot S N ζ)
    (k : Int) (hb : k.natAbs < N) :
    sumTo S (freqChar S h k).χ N = (if k = 0 then sumTo S (fun _ => S.one) N else S.zero) := by
  by_cases hk : k = 0
  · rw [if_pos hk]; apply freq_sum_multiple; rw [hk]; exact Int.dvd_zero _
  · rw [if_neg hk]
    apply freq_sum_nonmultiple S hz h
    intro hd
    exact hk (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hb))

/-- Normalized level sum: with an inverse `inv` of `N` ones, the normalized sum of the
frequency-`k` character is `1` at `k = 0` and `0` for `0 < |k| < N`. The value does not depend on
`N`; this is the finite form of the legacy `finiteCircleAverage_eq`. -/
theorem normalized_alias_free (hz : NoZeroDivisors S) {N : Nat} {ζ : R} (h : PrimitiveRoot S N ζ)
    (k : Int) (hb : k.natAbs < N) (inv : R) (hinv : S.mul inv (sumTo S (fun _ => S.one) N) = S.one) :
    S.mul inv (sumTo S (freqChar S h k).χ N) = (if k = 0 then S.one else S.zero) := by
  rw [alias_free S hz h k hb]
  by_cases hk : k = 0
  · rw [if_pos hk, if_pos hk, hinv]
  · rw [if_neg hk, if_neg hk, mul_zero]

/-- A family of primitive `2^n`-th roots, one per level. No compatibility `ζ (n+1)^2 = ζ n` is
assumed (the statements below use one level at a time); the tower is owed (OWED: primitive root
tower). -/
structure DyadicRoots (ζ : Nat → R) : Prop where
  root : ∀ n, PrimitiveRoot S (2 ^ n) (ζ n)

theorem level_bound (k : Int) (n : Nat) (hn : k.natAbs ≤ n) : k.natAbs < 2 ^ n :=
  Nat.lt_of_le_of_lt hn Nat.lt_two_pow_self

/-- At every level `n` with `|k| < 2^n` the unnormalized level sum is zero for `k ≠ 0` and `2^n`
ones for `k = 0` (the `k = 0` value grows with `n`; see `dyadic_normalized_stabilization` for the
constant normalized form). -/
theorem dyadic_stabilization (hz : NoZeroDivisors S) {ζ : Nat → R} (hr : DyadicRoots S ζ)
    (k : Int) (n : Nat) (hb : k.natAbs < 2 ^ n) :
    sumTo S (freqChar S (hr.root n) k).χ (2 ^ n) =
      (if k = 0 then sumTo S (fun _ => S.one) (2 ^ n) else S.zero) :=
  alias_free S hz (hr.root n) k hb

/-- Eventual constancy of the normalized dyadic sums: at every level `n` with `2^n > |k|` that
has a primitive `2^n`-th root and an inverse of `2^n` ones, the normalized sum is `[k = 0]`. -/
theorem dyadic_normalized_stabilization (hz : NoZeroDivisors S) {ζ : Nat → R}
    (hr : DyadicRoots S ζ) (k : Int) (n : Nat) (hb : k.natAbs < 2 ^ n) (inv : R)
    (hinv : S.mul inv (sumTo S (fun _ => S.one) (2 ^ n)) = S.one) :
    S.mul inv (sumTo S (freqChar S (hr.root n) k).χ (2 ^ n)) =
      (if k = 0 then S.one else S.zero) :=
  normalized_alias_free S hz (hr.root n) k hb inv hinv

theorem dyadic_stabilization_from_abs (hz : NoZeroDivisors S) {ζ : Nat → R}
    (hr : DyadicRoots S ζ) (k : Int) (n : Nat) (hn : k.natAbs ≤ n) :
    sumTo S (freqChar S (hr.root n) k).χ (2 ^ n) =
      (if k = 0 then sumTo S (fun _ => S.one) (2 ^ n) else S.zero) :=
  dyadic_stabilization S hz hr k n (level_bound k n hn)

/-! Finite Laurent polynomials. -/

theorem add_four (a b c d : R) :
    S.add (S.add a b) (S.add c d) = S.add (S.add a c) (S.add b d) := by
  rw [S.add_assoc, ← S.add_assoc b, S.add_comm b c, S.add_assoc c, ← S.add_assoc]

theorem sum_add (f g : Nat → R) (N : Nat) :
    sumTo S (fun x => S.add (f x) (g x)) N = S.add (sumTo S f N) (sumTo S g N) := by
  induction N with
  | zero => simp only [sumTo, S.add_zero]
  | succ n ih => simp only [sumTo]; rw [ih, add_four]

theorem sum_zero (N : Nat) : sumTo S (fun _ => S.zero) N = S.zero := by
  induction N with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih, S.add_zero]

/-- Evaluation of a Laurent polynomial given as a list of (frequency, coefficient). -/
def polyAt {N : Nat} {ζ : R} (h : PrimitiveRoot S N ζ) : List (Int × R) → Nat → R
  | [] => fun _ => S.zero
  | t :: ts => fun x => S.add (S.mul t.2 ((freqChar S h t.1).χ x)) (polyAt h ts x)

/-- Constant coefficient: the sum of the coefficients of frequency zero. -/
def constCoeff : List (Int × R) → R
  | [] => S.zero
  | t :: ts => if t.1 = 0 then S.add t.2 (constCoeff ts) else constCoeff ts

theorem poly_sum (hz : NoZeroDivisors S) {N : Nat} {ζ : R} (h : PrimitiveRoot S N ζ)
    (ts : List (Int × R)) (hb : ∀ t ∈ ts, t.1.natAbs < N) :
    sumTo S (polyAt S h ts) N = S.mul (constCoeff S ts) (sumTo S (fun _ => S.one) N) := by
  induction ts with
  | nil =>
    show sumTo S (fun _ => S.zero) N = S.mul S.zero (sumTo S (fun _ => S.one) N)
    rw [sum_zero, S.mul_comm, mul_zero]
  | cons t ts ih =>
    have ih' := ih (fun u hu => hb u (List.mem_cons_of_mem t hu))
    show sumTo S (fun x => S.add (S.mul t.2 ((freqChar S h t.1).χ x)) (polyAt S h ts x)) N = _
    rw [sum_add, ← mul_sum, ih', alias_free S hz h t.1 (hb t (List.mem_cons_self))]
    show _ = S.mul (if t.1 = 0 then S.add t.2 (constCoeff S ts) else constCoeff S ts) _
    by_cases h0 : t.1 = 0
    · rw [if_pos h0, if_pos h0, S.mul_comm (S.add _ _), S.mul_add, S.mul_comm _ (constCoeff S ts), S.mul_comm t.2]
    · rw [if_neg h0, if_neg h0, mul_zero, zero_add]

/-- Dyadic form: from every level above all frequencies the polynomial sums to its constant term. -/
theorem dyadic_polynomial_stabilization (hz : NoZeroDivisors S) {ζ : Nat → R}
    (hr : DyadicRoots S ζ) (ts : List (Int × R)) (n : Nat)
    (hb : ∀ t ∈ ts, t.1.natAbs < 2 ^ n) :
    sumTo S (polyAt S (hr.root n) ts) (2 ^ n) =
      S.mul (constCoeff S ts) (sumTo S (fun _ => S.one) (2 ^ n)) :=
  poly_sum S hz (hr.root n) ts hb

/-- Normalized polynomial form (legacy `polynomial_haar_limit`): with an inverse of `2^n` ones,
the normalized level-`n` sum of a Laurent polynomial is its constant coefficient. -/
theorem dyadic_polynomial_normalized (hz : NoZeroDivisors S) {ζ : Nat → R}
    (hr : DyadicRoots S ζ) (ts : List (Int × R)) (n : Nat)
    (hb : ∀ t ∈ ts, t.1.natAbs < 2 ^ n) (inv : R)
    (hinv : S.mul inv (sumTo S (fun _ => S.one) (2 ^ n)) = S.one) :
    S.mul inv (sumTo S (polyAt S (hr.root n) ts) (2 ^ n)) = constCoeff S ts := by
  rw [dyadic_polynomial_stabilization S hz hr ts n hb, S.mul_comm (constCoeff S ts),
    ← S.mul_assoc, hinv, one_mul]

/-! Fixture over the integers: `-1` is a primitive square root of one, and no integer is a
primitive `2^n`-th root for any `n >= 2`, so the integers carry no dyadic family beyond `n = 1`
(levels `0` and `1` have the roots `1` and `-1`). -/

theorem neg_one_primitive : PrimitiveRoot intScalars 2 (-1) where
  pos := by decide
  period := by decide
  primitive j h0 h1 := by
    have : j = 1 := by omega
    subst this; decide

theorem no_integer_fourth_root (z : Int) : ¬ PrimitiveRoot intScalars 4 z := by
  intro h
  have h4 := h.period
  have h2 := h.primitive 2 (by decide) (by decide)
  simp only [pow, intScalars, Int.one_mul] at h4 h2
  have ha : z.natAbs * z.natAbs * z.natAbs * z.natAbs = 1 := by
    have := congrArg Int.natAbs h4
    simpa only [Int.natAbs_mul, Int.natAbs_one] using this
  have h1 : z.natAbs = 1 :=
    Nat.eq_one_of_mul_eq_one_right (Nat.eq_one_of_mul_eq_one_right
      (Nat.eq_one_of_mul_eq_one_right ha))
  apply h2
  rcases Int.natAbs_eq z with e | e <;> rw [e, h1] <;> decide

/-- A primitive `2^(m+2)`-th root gives a primitive fourth root, `ζ^(2^m)`. -/
theorem fourth_root_of_dyadic {ζ : R} (m : Nat) (h : PrimitiveRoot S (2 ^ (m + 2)) ζ) :
    PrimitiveRoot S 4 (pow S ζ (2 ^ m)) where
  pos := by decide
  period := by
    rw [← pow_mul]
    have : 2 ^ m * 4 = 2 ^ (m + 2) := by rw [Nat.pow_add]
    rw [this]; exact h.period
  primitive j h0 h1 := by
    rw [← pow_mul]
    have hp : 0 < 2 ^ m := Nat.two_pow_pos m
    have e : 2 ^ (m + 2) = 2 ^ m * 4 := by rw [Nat.pow_add]
    apply h.primitive
    · exact Nat.mul_pos hp h0
    · rw [e]; exact Nat.mul_lt_mul_of_pos_left h1 hp

/-- Over the integers no level `n >= 2` has a primitive `2^n`-th root. -/
theorem no_integer_dyadic_root (m : Nat) (z : Int) : ¬ PrimitiveRoot intScalars (2 ^ (m + 2)) z :=
  fun h => no_integer_fourth_root _ (fourth_root_of_dyadic intScalars m h)

theorem int_level_one_sums :
    sumTo intScalars (freqChar intScalars neg_one_primitive 1).χ 2 = 0 ∧
    sumTo intScalars (freqChar intScalars neg_one_primitive 0).χ 2 = 2 := by
  refine ⟨?_, by decide⟩
  exact alias_free intScalars int_no_zero_divisors neg_one_primitive 1 (by decide)

end FiniteToContinuum.DyadicCharacterStabilization
