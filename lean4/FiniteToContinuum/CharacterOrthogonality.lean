/-!
# Exact character orthogonality

Core-only Lean 4.33, no Mathlib, no `Classical.choice`. A port of the three lemmas of
`atlas/030_finite_to_continuum/lean4/CharacterOrthogonality.lean` (which uses Mathlib and
`Classical.propDecidable`). The field there is replaced by `Scalars`, a structure whose
fields are the commutative ring laws, with no zero divisors kept as the separate premise
`NoZeroDivisors`; nothing here is an axiom. A character of Z/N is a map `χ : Nat -> R`
with `χ 0 = 1`, `χ (x+y) = χ x * χ y` and `χ N = 1`; sums are `sumTo f N = f 0 + ... + f (N-1)`.

Results: translation invariance of the character sum; a character with one value
different from `1` sums to zero (this is the step that uses `NoZeroDivisors`); the
trivial character sums to `N` copies of `1`; the two normalized forms (the legacy single
statement with an `if` is split in two: with an inverse of `N` ones the trivial sum normalizes
to `1`, and a nontrivial sum stays zero after any scaling). Fixtures: the integers form
`Scalars` without zero divisors, and the sign character of Z/2 sums to zero there, an
application of `nontrivial_sum_zero`; over the Gaussian integers the four characters of Z/4,
`x ↦ i^(k*x)`, sum to `4, 0, 0, 0` (a direct computation on Gaussian-integer pairs, not an
instance of `Scalars`). Negative control: the group ring Z[C2] satisfies every `Scalars` law, its
character `x ↦ g^x` has `χ 1 ≠ 1`, and its sum `1 + g` is not zero, because `(1 - g)(1 + g) = 0`:
the cancellation needs the no-zero-divisor premise.

Not carried: finite abelian groups other than Z/N (the legacy lemmas range over any `Fintype`
additive group); the pairwise form `sum χ_k conj(χ_m) = N [k = m]`, which follows from the
single-character statement for the product character but is not stated.
-/

namespace FiniteToContinuum.CharacterOrthogonality

/-- Exact scalars: commutative ring laws, recorded as fields (no axioms). -/
structure Scalars (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_one : ∀ a, mul a one = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

variable {R : Type} (S : Scalars R)

/-- No zero divisors, kept as a separate, named premise. -/
def NoZeroDivisors : Prop := ∀ a b, S.mul a b = S.zero → a = S.zero ∨ b = S.zero

/-- `sumTo f N = f 0 + ... + f (N-1)`. -/
def sumTo (f : Nat → R) : Nat → R
  | 0 => S.zero
  | n + 1 => S.add (sumTo f n) (f n)

theorem zero_add (a : R) : S.add S.zero a = a := by rw [S.add_comm, S.add_zero]

theorem add_right_cancel {a b c : R} (h : S.add a c = S.add b c) : a = b := by
  have h' := congrArg (fun z => S.add z (S.neg c)) h
  simp only [S.add_assoc, S.add_neg, S.add_zero] at h'
  exact h'

theorem mul_zero (a : R) : S.mul a S.zero = S.zero := by
  have h : S.add (S.mul a S.zero) (S.mul a S.zero) = S.add S.zero (S.mul a S.zero) := by
    rw [← S.mul_add, S.add_zero, zero_add]
  exact add_right_cancel S h

theorem neg_unique {x a : R} (h : S.add x a = S.zero) : x = S.neg a := by
  have h' : S.add x a = S.add (S.neg a) a := by
    rw [h, S.add_comm, S.add_neg]
  exact add_right_cancel S h'

theorem mul_neg_one (a : R) : S.mul a (S.neg S.one) = S.neg a := by
  apply neg_unique S
  have h : S.add (S.mul a (S.neg S.one)) (S.mul a S.one) = S.zero := by
    rw [← S.mul_add, S.add_comm, S.add_neg, mul_zero]
  rw [S.mul_one] at h
  exact h

/-- Shift law: `sum f(x+1) + f 0 = sum f(x) + f N`. -/
theorem shift_sum (f : Nat → R) (N : Nat) :
    S.add (sumTo S (fun x => f (x + 1)) N) (f 0) = S.add (sumTo S f N) (f N) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo]
    rw [S.add_assoc, S.add_comm (f (n + 1)) (f 0), ← S.add_assoc, ih, S.add_assoc,
      S.add_comm (f n), ← S.add_assoc]

theorem periodic_shift (f : Nat → R) (N : Nat) (hp : f N = f 0) :
    sumTo S (fun x => f (x + 1)) N = sumTo S f N := by
  have h := shift_sum S f N
  rw [hp] at h
  exact add_right_cancel S h

theorem mul_sum (c : R) (f : Nat → R) (N : Nat) :
    S.mul c (sumTo S f N) = sumTo S (fun x => S.mul c (f x)) N := by
  induction N with
  | zero => simp only [sumTo]; exact mul_zero S c
  | succ n ih => simp only [sumTo]; rw [S.mul_add, ih]

/-- An additive character of Z/N with values in the scalars. -/
structure Character (N : Nat) where
  χ : Nat → R
  map_zero : χ 0 = S.one
  map_add : ∀ x y, χ (x + y) = S.mul (χ x) (χ y)
  period : χ N = S.one

/-- Translation invariance of the character sum. -/
theorem translate (N : Nat) (c : Character S N) (y : Nat) :
    sumTo S (fun x => c.χ (x + y)) N = sumTo S c.χ N := by
  induction y with
  | zero => rfl
  | succ y ih =>
    have hp : c.χ (N + y) = c.χ (0 + y) := by
      rw [c.map_add, c.period, Nat.zero_add, S.mul_comm, S.mul_one]
    have h := periodic_shift S (fun x => c.χ (x + y)) N hp
    simp only [Nat.add_assoc, Nat.add_comm 1 y] at h
    rw [h, ih]

/-- Cancellation: a character with a value different from `1` sums to zero. -/
theorem nontrivial_sum_zero (hz : NoZeroDivisors S) (N : Nat) (c : Character S N)
    (y : Nat) (hy : c.χ y ≠ S.one) : sumTo S c.χ N = S.zero := by
  have h1 : sumTo S (fun x => c.χ (x + y)) N = S.mul (c.χ y) (sumTo S c.χ N) := by
    rw [mul_sum]
    congr; funext x; rw [c.map_add, S.mul_comm]
  rw [translate] at h1
  -- (χ y - 1) * sum = 0
  have h2 : S.mul (S.add (c.χ y) (S.neg S.one)) (sumTo S c.χ N) = S.zero := by
    rw [S.mul_comm, S.mul_add, mul_neg_one, S.mul_comm, ← h1, S.add_neg]
  rcases hz _ _ h2 with h | h
  · exfalso; apply hy
    have := congrArg (fun z => S.add z S.one) h
    simp only [S.add_assoc] at this
    rw [S.add_comm (S.neg S.one), S.add_neg, S.add_zero, zero_add] at this
    exact this
  · exact h

/-- The trivial character sums to `N` copies of `1`. -/
theorem trivial_sum (N : Nat) (c : Character S N) (h : ∀ x, c.χ x = S.one) :
    sumTo S c.χ N = sumTo S (fun _ => S.one) N := by
  have : c.χ = fun _ => S.one := funext h
  rw [this]

/-- Normalized sums, given an inverse of `N` in the scalars. -/
theorem normalized_trivial (N : Nat) (c : Character S N) (h : ∀ x, c.χ x = S.one)
    (inv : R) (hinv : S.mul inv (sumTo S (fun _ => S.one) N) = S.one) :
    S.mul inv (sumTo S c.χ N) = S.one := by
  rw [trivial_sum S N c h]; exact hinv

theorem normalized_nontrivial (hz : NoZeroDivisors S) (N : Nat) (c : Character S N)
    (y : Nat) (hy : c.χ y ≠ S.one) (inv : R) :
    S.mul inv (sumTo S c.χ N) = S.zero := by
  rw [nontrivial_sum_zero S hz N c y hy, mul_zero]

/-! Fixtures. -/

/-- The integers as exact scalars. -/
def intScalars : Scalars Int where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  add_zero := Int.add_zero
  add_neg := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  mul_one := Int.mul_one
  mul_add := Int.mul_add

theorem int_no_zero_divisors : NoZeroDivisors intScalars :=
  fun _ _ h => Int.mul_eq_zero.mp h

/-- `(-1)^x`, computed by parity. -/
def signChar : Character intScalars 2 where
  χ x := if x % 2 = 0 then 1 else -1
  map_zero := rfl
  map_add x y := by
    show (if (x + y) % 2 = 0 then (1 : Int) else -1) =
      (if x % 2 = 0 then (1 : Int) else -1) * (if y % 2 = 0 then (1 : Int) else -1)
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
    simp [Nat.add_mod, hx, hy]
  period := rfl

theorem sign_character_sum_zero : sumTo intScalars signChar.χ 2 = 0 :=
  nontrivial_sum_zero intScalars int_no_zero_divisors 2 signChar 1 (by decide)

/-- Gaussian integers as pairs, with `i = (0, 1)`. -/
def gmul (p q : Int × Int) : Int × Int := (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)

def gpow (z : Int × Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => gmul (gpow z n) z

def gsum (f : Nat → Int × Int) : Nat → Int × Int
  | 0 => (0, 0)
  | n + 1 => (gsum f n).1 + (f n).1 |> fun a => (a, (gsum f n).2 + (f n).2)

/-- The character sums of Z/4 over the Gaussian integers are `4, 0, 0, 0`. -/
theorem gaussian_z4_sums :
    gsum (fun x => gpow (0, 1) (0 * x)) 4 = (4, 0) ∧
    gsum (fun x => gpow (0, 1) (1 * x)) 4 = (0, 0) ∧
    gsum (fun x => gpow (0, 1) (2 * x)) 4 = (0, 0) ∧
    gsum (fun x => gpow (0, 1) (3 * x)) 4 = (0, 0) := by decide

/-- The group ring Z[C2]: pairs `a + b g` with `g * g = 1`. -/
def grmul (p q : Int × Int) : Int × Int := (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1)

def groupRing : Scalars (Int × Int) where
  zero := (0, 0)
  one := (1, 0)
  add p q := (p.1 + q.1, p.2 + q.2)
  mul := grmul
  neg p := (-p.1, -p.2)
  add_assoc a b c := by simp only [Prod.mk.injEq]; constructor <;> omega
  add_comm a b := by simp only [Prod.mk.injEq]; constructor <;> omega
  add_zero a := by obtain ⟨a1, a2⟩ := a; simp
  add_neg a := by simp only [Prod.mk.injEq]; constructor <;> omega
  mul_assoc a b c := by
    obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨c1, c2⟩ := c
    simp only [grmul, Prod.mk.injEq, Int.add_mul, Int.mul_add, Int.mul_assoc]
    constructor <;> omega
  mul_comm a b := by
    obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
    simp only [grmul, Prod.mk.injEq]
    exact ⟨by rw [Int.mul_comm a1 b1, Int.mul_comm a2 b2],
      by rw [Int.mul_comm a1 b2, Int.mul_comm a2 b1, Int.add_comm]⟩
  mul_one a := by
    obtain ⟨a1, a2⟩ := a
    simp only [grmul, Prod.mk.injEq, Int.mul_one, Int.mul_zero]
    constructor <;> omega
  mul_add a b c := by
    obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨c1, c2⟩ := c
    simp only [grmul, Prod.mk.injEq, Int.mul_add]
    constructor <;> omega

/-- The regular character `x ↦ g^x` of Z/2 in Z[C2]. -/
def regularChar : Character groupRing 2 where
  χ x := if x % 2 = 0 then (1, 0) else (0, 1)
  map_zero := rfl
  map_add x y := by
    show (if (x + y) % 2 = 0 then ((1 : Int), (0 : Int)) else (0, 1)) =
      grmul (if x % 2 = 0 then ((1 : Int), (0 : Int)) else (0, 1))
        (if y % 2 = 0 then ((1 : Int), (0 : Int)) else (0, 1))
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
    simp [Nat.add_mod, hx, hy, grmul]
  period := rfl

/-- Without the no-zero-divisor premise the cancellation fails. -/
theorem group_ring_cancellation_fails :
    regularChar.χ 1 ≠ groupRing.one ∧
    sumTo groupRing regularChar.χ 2 ≠ groupRing.zero ∧
    groupRing.mul (1, -1) (1, 1) = groupRing.zero ∧
    ¬ NoZeroDivisors groupRing := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro h
  rcases h (1, -1) (1, 1) (by decide) with h1 | h1 <;> exact absurd h1 (by decide)

end FiniteToContinuum.CharacterOrthogonality
