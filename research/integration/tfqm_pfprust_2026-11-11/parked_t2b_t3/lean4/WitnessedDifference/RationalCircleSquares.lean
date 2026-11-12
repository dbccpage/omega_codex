import WitnessedDifference.ClassicalCorner
import WitnessedDifference.RationalUnitaryReachability

/-!
# The rational circle and sums of squares

Core-only reconstruction from the statements of these read-only sources (no proof text is
copied; the routes below differ from the legacy ones):

* TFQM at revision 127b1519ded2786543d727ecb666dcdf079c1795: `lean4/U1SelectorSegment.lean`
  (`circle_torsion`, `circle_torsion_iff`, `torsion_exponent_divides_four`, `cube_root_trivial`,
  `u345_infinite_order`; a Mathlib proof through `ZMod p` and `Rat.den`), `lean4/L1U1SelectorOtherSegment.lean`
  with `dag/derivations/08_l1_to_l2/tfq_1003_l1_u1_selector_other_segment.md` (the circle over
  `Z/7`), `code/rust/src/finite_probability/pfp_u1_selector_segment.rs` (orders searched up to
  12, valuations of six powers), `code/rust/src/number_theory/gaussian_norm.rs`,
  `code/rust/src/lie_theory/finite_order.rs`, `code/rust/src/lie_theory/rotation.rs` and
  `code/python/src/qm/finite_wigner.py` (`sum_of_two_rational_squares`).
* PFP at revision 8050c66900899771766f33e8f5fdd200b7dd9120:
  `code/rust/core_number_theory/src/gaussian_norm.rs` (`verify_obstruction` cites the
  two-squares criterion), `code/rust/core_number_theory/src/four_squares.rs` (searched
  witnesses for `n < 150`), `code/rust/core_lie_theory/src/finite_order.rs`,
  `code/rust/core_lie_theory/src/cayley.rs` (`gaussian_unit_order`) and
  `code/rust/tests/core_lie_theory/rotation.rs`.

Layer: formal distinction and structural obstruction over `Q(i)`, `Z[i]` and `Z`. The companion
`scripts/check_rational_circle_squares.py` is an operational specification (exact decisions
with re-checked certificates). No performed witnessing and no physical reading.

Statements.

* `circle_torsion`: a Gaussian rational `z` with `z ^ n = 1` for some `n > 0` is one of
  `1, -1, i, -i` (`Mu4`); `circle_torsion_iff`, `torsion_exponent_four`, `cube_root_trivial`.
  No norm hypothesis: `|z|^2 = 1` follows from `z ^ n = 1`. Route: clear denominators,
  `z = (a + bi)/c`; the real parts `A k` of `(a + bi)^k` satisfy
  `A (k+2) = 2a A (k+1) - c^2 A k`, and `c^n` clears every denominator `c^k` of `A k / c^k`
  because `(a + bi)^(k+n) = c^n (a + bi)^k`; a least-denominator descent then gives
  `c | 2a`, the same for `i z` gives `c | 2b`, and `(2a/c)^2 + (2b/c)^2 = 4` leaves the four
  units. No prime factor of `c` and no `gcd` is used.
* `pythagorean_infinite_order`: the phase `(3 + 4i)/5` of `RationalUnitaryReachability`
  has infinite order (from `circle_torsion`); independently, in `Z[i]`, `pyth_pow_mod_five`
  (`(3 + 4i)^k = 3 + 4i (mod 5)`) and `pyth_not_five_multiple` (`(3 + 4i)^k` is never `5^k`
  times a Gaussian integer), which give `pythagorean_infinite_order_by_congruence`. The
  legacy Lean already states this (`u345_infinite_order`); only the legacy Rust replay
  `pfp_u1_selector_segment.rs` labels it "infinite order" after a search up to 12.
* `prime_three_mod_four_dvd_sum_sq`: a prime `p = 3 (mod 4)` dividing `a^2 + b^2` divides `a`
  and `b`. Route: Fermat descent (`sum_two_squares_of_prime_dvd`: if `p | a^2 + b^2` and `p`
  does not divide `a`, then `p` is a sum of two squares, by centred residues and the
  Brahmagupta-Fibonacci identity), and `x^2 + y^2` is never `3 (mod 4)`. Neither Fermat's
  little theorem nor Wilson's theorem is used.
* `two_squares_necessity`: the necessity half of the two-squares criterion for positive
  rationals in the exact form of the premise `twoSquares` of
  `RationalUnitaryReachability.gaussian_norm_iff_prime_parity`, which
  `gaussian_norm_iff_prime_parity_of_sufficiency` restates with only sufficiency as a premise.
  `odd_valuation_not_two_rational_squares`: if `r (p^j t) = p^i s` with `p` dividing neither
  `s` nor `t` and `i + j` odd, `r` is not a sum of two rational squares (Euclid's lemma
  through `Nat.Coprime` of core); instances `three_not_two_rational_squares`,
  `one_third_not_two_rational_squares`; the parity predicate is not vacuous
  (`three_not_norm_parity`) and positivity is needed (`norm_parity_zero_false`).
* `two_squares_mul` (Brahmagupta-Fibonacci), `four_squares_mul` (Euler), `znorm_mul`,
  `znorm_pow`, `sum_two_sq_mod_four`: reusable identities for rational rotation groups.
* Decided instances: every `n < 150` is a sum of four squares (`four_squares_below_150`, a
  kernel-checked table); a minimum: TASK write 7 as a sum of `k` squares of natural numbers,
  COMPARISON CLASS sums of `k` squares for natural `k`, COST `k`; three squares do not suffice
  (`seven_not_three_squares`), so the minimum is 4. Over `Z/7` the solutions of
  `x^2 + y^2 = 1` are the eight powers of `(2, 2)`, of order exactly `8 = 7 + 1`
  (`mod7_circle_powers`, `mod7_generator_order`, `mod7_circle_count`): the `mu_4` bound is a
  property of `Q(i)`, not of finite carriers.

Admissions, by name: the Lean 4.33 core host (`propext`, `Quot.sound`); the constructive
rationals `Q` and the Gaussian rationals `GaussianRat` of `FiniteHermitianization`; the
Gaussian integers `GaussInt` of `ClassicalCorner`; the predicates `IsPrime`,
`EvenPrimeValuation` and `RationalNormParity` of `RationalUnitaryReachability`, as stated
there; `Nat.gcd` and `Nat.Coprime` of core for Euclid's lemma; cleared denominators, so every
statement is about rational data only.

Not claimed: the sufficiency half of the two-squares criterion (Fermat's theorem on primes
`1 (mod 4)`), which stays a premise; Lagrange's four-square theorem beyond `n < 150`; the
"finite subgroup" form of the torsion theorem (the pigeonhole step from a finite group to
elements of finite order is not carried); finite order of rational matrices, the Niven set and
the crystallographic restriction (Python only); any finite field other than `Z/7`; real or
complex numbers, the group `U(1)`, completion or continuity.
-/

namespace WitnessedDifference.RationalCircleSquares


open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.ClassicalCorner (GaussInt GaussInt.mul GaussInt.norm)

set_option linter.unusedSimpArgs false

/-! ## Gaussian integers: powers and the norm -/

def zOne : GaussInt := ⟨1, 0⟩
def zI : GaussInt := ⟨0, 1⟩

/-- `w ^ n` in `Z[i]`. -/
def zpow (w : GaussInt) : Nat → GaussInt
  | 0 => zOne
  | n + 1 => GaussInt.mul (zpow w n) w

theorem zext {z w : GaussInt} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := by
  cases z; cases w
  simp only at h1 h2
  rw [h1, h2]

theorem zmul_comm (z w : GaussInt) : GaussInt.mul z w = GaussInt.mul w z := by
  apply zext <;> simp only [GaussInt.mul] <;> int_ring

theorem zmul_assoc (x y z : GaussInt) :
    GaussInt.mul (GaussInt.mul x y) z = GaussInt.mul x (GaussInt.mul y z) := by
  apply zext <;> simp only [GaussInt.mul] <;> int_ring

theorem zmul_one (z : GaussInt) : GaussInt.mul z zOne = z := by
  apply zext <;> simp only [GaussInt.mul, zOne] <;> int_ring

theorem zone_mul (z : GaussInt) : GaussInt.mul zOne z = z := by
  rw [zmul_comm, zmul_one]

theorem zpow_add (w : GaussInt) (m n : Nat) :
    zpow w (m + n) = GaussInt.mul (zpow w m) (zpow w n) := by
  induction n with
  | zero => exact (zmul_one _).symm
  | succ n ih =>
    show GaussInt.mul (zpow w (m + n)) w = GaussInt.mul (zpow w m) (GaussInt.mul (zpow w n) w)
    rw [ih, zmul_assoc]

theorem zpow_mul (w : GaussInt) (m n : Nat) : zpow w (m * n) = zpow (zpow w m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show zpow w (m * n + m) = GaussInt.mul (zpow (zpow w m) n) (zpow w m)
    rw [zpow_add, ih]

theorem zmul_pow (z w : GaussInt) (n : Nat) :
    zpow (GaussInt.mul z w) n = GaussInt.mul (zpow z n) (zpow w n) := by
  induction n with
  | zero => exact (zmul_one zOne).symm
  | succ n ih =>
    show GaussInt.mul (zpow (GaussInt.mul z w) n) (GaussInt.mul z w) =
      GaussInt.mul (GaussInt.mul (zpow z n) z) (GaussInt.mul (zpow w n) w)
    rw [ih]
    apply zext <;> simp only [GaussInt.mul] <;> int_ring

/-- The Brahmagupta-Fibonacci identity: the norm of `Z[i]` is multiplicative. -/
theorem znorm_mul (z w : GaussInt) :
    GaussInt.norm (GaussInt.mul z w) = GaussInt.norm z * GaussInt.norm w := by
  simp only [GaussInt.norm, GaussInt.mul]; int_ring

private theorem zpow_succ (w : GaussInt) (n : Nat) : zpow w (n + 1) = GaussInt.mul (zpow w n) w := rfl

theorem znorm_pow (w : GaussInt) (n : Nat) : GaussInt.norm (zpow w n) = GaussInt.norm w ^ n := by
  induction n with
  | zero => rw [Int.pow_zero]; show GaussInt.norm zOne = 1; decide
  | succ n ih => rw [zpow_succ, Int.pow_succ, znorm_mul, ih]

theorem zpow_real (c : Int) (n : Nat) : zpow ⟨c, 0⟩ n = ⟨c ^ n, 0⟩ := by
  induction n with
  | zero => rw [Int.pow_zero]; rfl
  | succ n ih =>
    rw [zpow_succ, Int.pow_succ, ih]
    apply zext <;> simp only [GaussInt.mul] <;> int_ring

theorem zI_pow_four : zpow zI 4 = zOne := by decide

theorem zpow_zOne (n : Nat) : zpow zOne n = zOne := by
  induction n with
  | zero => rfl
  | succ n ih => rw [zpow_succ, ih, zmul_one]

/-! ## The denominator descent behind the torsion theorem -/

private theorem int_pos_of_mul_pos {c e : Int} (hc : 0 < c) (h : 0 < c * e) : 0 < e := by
  if he : 0 < e then exact he
  else
    have : c * e ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    omega

/-- The integer form of the integrality step. Let `A` satisfy the three-term recurrence
`A (k+2) = 2a A (k+1) - c^2 A k` with `A 1 = a`, and let `d > 0` clear every denominator
`c^k` of `A k / c^k`. Then `c` divides `2a`: the least such `d` is shown to be `1` by the
step `d -> d (2a/c - floor (2a/c))`, which keeps the property and strictly decreases `d`. -/
private theorem good_descent (a c : Int) (A : Nat → Int) (hc : 0 < c)
    (hrec : ∀ k, A (k + 2) = 2 * a * A (k + 1) - c * c * A k) (h1 : A 1 = a) :
    ∀ N : Nat, ∀ d : Int, 0 < d → d ≤ N → (∀ k, c ^ k ∣ d * A k) → c ∣ 2 * a := by
  intro N
  induction N with
  | zero => intro d hd hdN _; exfalso; omega
  | succ N ih =>
    intro d hd hdN hgood
    have hdec := Int.emod_add_mul_ediv (2 * a) c
    have hr0 := Int.emod_nonneg (2 * a) (b := c) (by omega)
    have hrc := Int.emod_lt_of_pos (2 * a) hc
    generalize (2 * a) % c = r at hdec hr0 hrc
    generalize (2 * a) / c = q at hdec
    if hr : r = 0 then
      exact ⟨q, by rw [← hdec, hr]; omega⟩
    else
      have hca : c ∣ d * a := by
        have := hgood 1
        rw [h1, Int.pow_one] at this
        exact this
      obtain ⟨f, hf⟩ := hca
      have he : d * r = c * (2 * f - d * q) := by
        have hr' : r = 2 * a - c * q := by omega
        rw [hr']
        calc d * (2 * a - c * q) = 2 * (d * a) - c * (d * q) := by int_ring
          _ = 2 * (c * f) - c * (d * q) := by rw [hf]
          _ = c * (2 * f - d * q) := by int_ring
      generalize 2 * f - d * q = e at he
      have hdr : 0 < d * r := Int.mul_pos hd (by omega)
      have hepos : 0 < e := int_pos_of_mul_pos hc (by rw [← he]; exact hdr)
      have hed : e < d := by
        have h2 : c * e < c * d := by
          rw [← he]
          have : d * r < d * c := Int.mul_lt_mul_of_pos_left hrc hd
          rw [Int.mul_comm c d]; exact this
        exact Int.lt_of_mul_lt_mul_left h2 (by omega)
      apply ih e hepos (by omega)
      intro k
      cases k with
      | zero => simp
      | succ j =>
        have key : c * (e * A (j + 1)) =
            d * A (j + 2) + c * c * (d * A j) - c * (q * (d * A (j + 1))) := by
          have hr' : r = 2 * a - c * q := by omega
          calc c * (e * A (j + 1)) = (c * e) * A (j + 1) := by int_ring
            _ = (d * r) * A (j + 1) := by rw [he]
            _ = d * A (j + 2) + c * c * (d * A j) - c * (q * (d * A (j + 1))) := by
              rw [hr', hrec j]; int_ring
        have hpow : c ^ (j + 1 + 1) = c * c ^ (j + 1) := by
          rw [Int.pow_succ, Int.mul_comm]
        have t1 : c ^ (j + 1 + 1) ∣ d * A (j + 2) := hgood (j + 2)
        have t2 : c ^ (j + 1 + 1) ∣ c * c * (d * A j) := by
          have : c ^ (j + 1 + 1) = c * c * c ^ j := by
            rw [Int.pow_succ, Int.pow_succ]; int_ring
          rw [this]
          exact Int.mul_dvd_mul_left _ (hgood j)
        have t3 : c ^ (j + 1 + 1) ∣ c * (q * (d * A (j + 1))) := by
          rw [hpow]
          exact Int.mul_dvd_mul_left _ (Int.dvd_trans (hgood (j + 1)) (Int.dvd_mul_left _ _))
        have hall : c * c ^ (j + 1) ∣ c * (e * A (j + 1)) := by
          rw [key, ← hpow]
          exact Int.dvd_sub (Int.dvd_add t1 t2) t3
        exact Int.dvd_of_mul_dvd_mul_left (by omega) hall

/-- The real parts of the powers of `w = a + bi` with `a^2 + b^2 = c^2` satisfy the
three-term recurrence of `2 Re`. -/
private theorem re_recurrence (a b c : Int) (hn : a * a + b * b = c * c) (k : Nat) :
    (zpow ⟨a, b⟩ (k + 2)).re =
      2 * a * (zpow ⟨a, b⟩ (k + 1)).re - c * c * (zpow ⟨a, b⟩ k).re := by
  show (GaussInt.mul (GaussInt.mul (zpow ⟨a, b⟩ k) ⟨a, b⟩) ⟨a, b⟩).re =
    2 * a * (GaussInt.mul (zpow ⟨a, b⟩ k) ⟨a, b⟩).re - c * c * (zpow ⟨a, b⟩ k).re
  generalize zpow ⟨a, b⟩ k = u
  rw [← hn, Int.mul_assoc 2 a, Int.two_mul]
  simp only [GaussInt.mul]
  int_ring

private theorem nonneg_pow_inj {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) {n : Nat} (hn : 0 < n)
    (h : x ^ n = y ^ n) : x = y := by
  have hxa : ((x.natAbs : Int)) = x := Int.natAbs_of_nonneg hx
  have hya : ((y.natAbs : Int)) = y := Int.natAbs_of_nonneg hy
  have hnat : x.natAbs ^ n = y.natAbs ^ n := by
    rw [← Int.natAbs_pow, ← Int.natAbs_pow, h]
  have heq : x.natAbs = y.natAbs := by
    if hlt : x.natAbs < y.natAbs then
      have := Nat.pow_lt_pow_left hlt (by omega : n ≠ 0)
      omega
    else if hgt : y.natAbs < x.natAbs then
      have := Nat.pow_lt_pow_left hgt (by omega : n ≠ 0)
      omega
    else omega
  rw [← hxa, ← hya, heq]

/-- A root of `c^n` on the circle of radius `c`: its norm is `c^2`. -/
private theorem norm_of_root (a b c : Int) (n : Nat) (hn : 0 < n)
    (hw : zpow ⟨a, b⟩ n = ⟨c ^ n, 0⟩) : a * a + b * b = c * c := by
  have h1 := znorm_pow ⟨a, b⟩ n
  rw [hw] at h1
  simp only [GaussInt.norm] at h1
  have h2 : c ^ n * c ^ n + 0 * 0 = (c * c) ^ n := by
    rw [Int.mul_pow]; int_ring
  rw [h2] at h1
  exact nonneg_pow_inj
    (Int.add_nonneg (int_sq_nonneg a) (int_sq_nonneg b)) (int_sq_nonneg c) hn h1.symm

private theorem dvd_two_re (a b c : Int) (hc : 0 < c) (n : Nat) (hn : 0 < n)
    (hw : zpow ⟨a, b⟩ n = ⟨c ^ n, 0⟩) : c ∣ 2 * a := by
  have hnorm := norm_of_root a b c n hn hw
  let A : Nat → Int := fun k => (zpow ⟨a, b⟩ k).re
  have hper : ∀ k, A (k + n) = c ^ n * A k := by
    intro k
    show (zpow ⟨a, b⟩ (k + n)).re = c ^ n * (zpow ⟨a, b⟩ k).re
    rw [zpow_add, hw]
    simp only [GaussInt.mul]
    int_ring
  have hgood : ∀ k, c ^ k ∣ c ^ n * A k := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      if hk : k < n then
        have : c ^ n = c ^ k * c ^ (n - k) := by
          rw [← Int.pow_add]; congr 1; omega
        rw [this, Int.mul_assoc]
        exact Int.dvd_mul_right _ _
      else
        have hj : k = (k - n) + n := by omega
        have ihj := ih (k - n) (by omega)
        rw [hj, hper, Int.pow_add]
        rw [Int.mul_comm (c ^ n) (c ^ n * A (k - n))]
        exact Int.mul_dvd_mul ihj (Int.dvd_refl _)
  exact good_descent a c A hc (re_recurrence a b c hnorm) (by
      show (GaussInt.mul zOne ⟨a, b⟩).re = a
      simp only [GaussInt.mul, zOne]; int_ring)
    (c ^ n).toNat (c ^ n) (Int.pow_pos hc) (by omega) hgood

private theorem int_sq_le_four {x : Int} (h : x * x ≤ 4) : -2 ≤ x ∧ x ≤ 2 := by
  constructor
  · if hx : -2 ≤ x then exact hx
    else
      have : 3 * 3 ≤ (-x) * (-x) := Int.mul_le_mul (by omega) (by omega) (by decide) (by omega)
      have e : (-x) * (-x) = x * x := by int_ring
      omega
  · if hx : x ≤ 2 then exact hx
    else
      have : 3 * 3 ≤ x * x := Int.mul_le_mul (by omega) (by omega) (by decide) (by omega)
      omega

/-- Integer form of the torsion theorem: if `(a + bi)^n = c^n` with `c > 0` and `n > 0`,
then `a + bi` is `c` times one of `1, -1, i, -i`. -/
private theorem int_circle_torsion (a b c : Int) (hc : 0 < c) (n : Nat) (hn : 0 < n)
    (hw : zpow ⟨a, b⟩ n = ⟨c ^ n, 0⟩) :
    (a = c ∧ b = 0) ∨ (a = -c ∧ b = 0) ∨ (a = 0 ∧ b = c) ∨ (a = 0 ∧ b = -c) := by
  have hnorm := norm_of_root a b c n hn hw
  obtain ⟨α, hα⟩ := dvd_two_re a b c hc n hn hw
  have hiw : zpow ⟨-b, a⟩ (n * 4) = ⟨c ^ (n * 4), 0⟩ := by
    have e : (⟨-b, a⟩ : GaussInt) = GaussInt.mul zI ⟨a, b⟩ := by
      apply zext <;> simp only [GaussInt.mul, zI] <;> int_ring
    have hA : zpow zI (n * 4) = zOne := by
      rw [Nat.mul_comm, zpow_mul, zI_pow_four, zpow_zOne]
    have hB : zpow ⟨a, b⟩ (n * 4) = ⟨c ^ (n * 4), 0⟩ := by
      rw [zpow_mul, hw, zpow_real, Int.pow_mul]
    rw [e, zmul_pow, hA, hB, zone_mul]
  obtain ⟨β0, hβ0⟩ := dvd_two_re (-b) a c hc (n * 4) (by omega) hiw
  have hβ : 2 * b = c * (-β0) := by rw [Int.mul_neg, ← hβ0]; int_ring
  generalize -β0 = β at hβ
  have hsum : c * c * (α * α + β * β) = c * c * 4 := by
    calc c * c * (α * α + β * β) = (c * α) * (c * α) + (c * β) * (c * β) := by int_ring
      _ = (2 * a) * (2 * a) + (2 * b) * (2 * b) := by rw [hα, hβ]
      _ = (2 * 2) * (a * a) + (2 * 2) * (b * b) := by
        rw [Int.mul_assoc 2 a, Int.mul_left_comm a 2 a, ← Int.mul_assoc 2 2,
          Int.mul_assoc 2 b, Int.mul_left_comm b 2 b, ← Int.mul_assoc 2 2]
      _ = c * c * 4 := by rw [← hnorm]; omega
  have h4 : α * α + β * β = 4 := int_eq_of_pos_mul_eq (int_sq_pos (by omega)) hsum
  have hαb := int_sq_le_four (show α * α ≤ 4 by have := int_sq_nonneg β; omega)
  have hβb := int_sq_le_four (show β * β ≤ 4 by have := int_sq_nonneg α; omega)
  have hα5 : α = -2 ∨ α = -1 ∨ α = 0 ∨ α = 1 ∨ α = 2 := by omega
  have hβ5 : β = -2 ∨ β = -1 ∨ β = 0 ∨ β = 1 ∨ β = 2 := by omega
  rcases hα5 with rfl | rfl | rfl | rfl | rfl <;> rcases hβ5 with rfl | rfl | rfl | rfl | rfl <;>
    first
    | (exfalso; omega)
    | exact Or.inl ⟨by omega, by omega⟩
    | exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))

/-! ## The rational circle: torsion is `mu_4` -/

/-- `z ^ n` in `Q(i)`. -/
def gpow (z : GaussianRat) : Nat → GaussianRat
  | 0 => gone
  | n + 1 => gmul (gpow z n) z

private theorem gpow_succ (z : GaussianRat) (n : Nat) : gpow z (n + 1) = gmul (gpow z n) z := rfl

/-- The Gaussian rational `w / c` for a Gaussian integer `w` and a positive integer `c`. -/
def embed (w : GaussInt) (c : Int) (hc : 0 < c) : GaussianRat :=
  ⟨Q.mk ⟨w.re, c, hc⟩, Q.mk ⟨w.im, c, hc⟩⟩

private theorem embed_congr {w w' : GaussInt} {c c' : Int} (hw : w = w') (hcc : c = c')
    (hc : 0 < c) (hc' : 0 < c') : embed w c hc = embed w' c' hc' := by
  subst hw; subst hcc; rfl

private theorem embed_mul (w w' : GaussInt) (c c' : Int) (hc : 0 < c) (hc' : 0 < c') :
    gmul (embed w c hc) (embed w' c' hc') =
      embed (GaussInt.mul w w') (c * c') (Int.mul_pos hc hc') := by
  apply gaussian_ext
  · show Q.mk _ * Q.mk _ - Q.mk _ * Q.mk _ = Q.mk _
    rw [Q.mk_mul, Q.mk_mul, Q.mk_sub]
    apply Quotient.sound
    show RawRat.equiv _ _
    simp only [RawRat.equiv, RawRat.sub, RawRat.mul, GaussInt.mul]
    int_ring
  · show Q.mk _ * Q.mk _ + Q.mk _ * Q.mk _ = Q.mk _
    rw [Q.mk_mul, Q.mk_mul, Q.mk_add]
    apply Quotient.sound
    show RawRat.equiv _ _
    simp only [RawRat.equiv, RawRat.add, RawRat.mul, GaussInt.mul]
    int_ring

private theorem embed_pow (w : GaussInt) (c : Int) (hc : 0 < c) (n : Nat) :
    gpow (embed w c hc) n = embed (zpow w n) (c ^ n) (Int.pow_pos hc) := by
  induction n with
  | zero =>
    apply gaussian_ext <;> apply Quotient.sound <;>
      simp only [zpow, zOne, Int.pow_zero, RawRat.equiv, RawRat.ofInt] <;> rfl
  | succ n ih =>
    rw [gpow_succ, ih, embed_mul]
    exact embed_congr rfl (Int.pow_succ c n).symm _ _

private theorem embed_eq_gone {w : GaussInt} {c : Int} {hc : 0 < c}
    (h : embed w c hc = gone) : w = ⟨c, 0⟩ := by
  have hre := Quotient.exact (congrArg GaussianRat.re h)
  have him := Quotient.exact (congrArg GaussianRat.im h)
  change w.re * 1 = 1 * c at hre
  change w.im * 1 = 0 * c at him
  apply zext
  · show w.re = c; omega
  · show w.im = 0; omega

private theorem exists_embed (z : GaussianRat) : ∃ (w : GaussInt) (c : Int) (hc : 0 < c), z = embed w c hc := by
  cases z with
  | mk x y =>
    induction x using Quotient.ind with
    | _ a =>
      induction y using Quotient.ind with
      | _ b =>
        refine ⟨⟨a.num * b.den, b.num * a.den⟩, a.den * b.den, Int.mul_pos a.den_pos b.den_pos, ?_⟩
        apply gaussian_ext <;> apply Quotient.sound <;> show RawRat.equiv _ _ <;>
          simp only [RawRat.equiv] <;> int_ring

private theorem embed_one (c : Int) (hc : 0 < c) : embed ⟨c, 0⟩ c hc = gone := by
  apply gaussian_ext <;> apply Quotient.sound <;>
    change RawRat.equiv _ _ <;> simp only [RawRat.equiv, RawRat.ofInt, Int.ofNat_eq_natCast] <;> omega

private theorem embed_neg_one (c : Int) (hc : 0 < c) : embed ⟨-c, 0⟩ c hc = gneg gone := by
  apply gaussian_ext <;> apply Quotient.sound <;>
    change RawRat.equiv _ _ <;> simp only [RawRat.equiv, RawRat.ofInt, RawRat.neg, Int.ofNat_eq_natCast] <;> omega

private theorem embed_i (c : Int) (hc : 0 < c) : embed ⟨0, c⟩ c hc = gi := by
  apply gaussian_ext <;> apply Quotient.sound <;>
    change RawRat.equiv _ _ <;> simp only [RawRat.equiv, RawRat.ofInt, Int.ofNat_eq_natCast] <;> omega

private theorem embed_neg_i (c : Int) (hc : 0 < c) : embed ⟨0, -c⟩ c hc = gneg gi := by
  apply gaussian_ext <;> apply Quotient.sound <;>
    change RawRat.equiv _ _ <;> simp only [RawRat.equiv, RawRat.ofInt, RawRat.neg, Int.ofNat_eq_natCast] <;> omega

/-- The four units `1, -1, i, -i` of `Z[i]`, as Gaussian rationals. -/
def Mu4 (z : GaussianRat) : Prop := z = gone ∨ z = gneg gone ∨ z = gi ∨ z = gneg gi

/-- Torsion of the rational unit circle: a Gaussian rational `z` with `z ^ n = 1` for some
`n > 0` is one of `1, -1, i, -i`. No norm hypothesis is needed: `|z|^2 = 1` follows from
`z ^ n = 1`. -/
theorem circle_torsion (z : GaussianRat) (n : Nat) (hn : 0 < n) (h : gpow z n = gone) :
    Mu4 z := by
  obtain ⟨w, c, hc, rfl⟩ := exists_embed z
  rw [embed_pow] at h
  have hw := embed_eq_gone h
  cases w with
  | mk a b =>
    have hw' : zpow ⟨a, b⟩ n = ⟨c ^ n, 0⟩ := hw
    rcases int_circle_torsion a b c hc n hn hw' with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      rw [ha, hb]
    · exact Or.inl (embed_one c hc)
    · exact Or.inr (Or.inl (embed_neg_one c hc))
    · exact Or.inr (Or.inr (Or.inl (embed_i c hc)))
    · exact Or.inr (Or.inr (Or.inr (embed_neg_i c hc)))

theorem mu4_pow_four (z : GaussianRat) (h : Mu4 z) : gpow z 4 = gone := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem circle_torsion_iff (z : GaussianRat) :
    (∃ n : Nat, 0 < n ∧ gpow z n = gone) ↔ Mu4 z :=
  ⟨fun ⟨n, hn, h⟩ => circle_torsion z n hn h, fun h => ⟨4, by decide, mu4_pow_four z h⟩⟩

/-- Every element of finite order of `Q(i)` satisfies `z^4 = 1`. (The finite-subgroup form, a
finite phase group inside `Q(i)` has exponent dividing 4, needs the pigeonhole step from a
finite group to elements of finite order, which is not carried here.) -/
theorem torsion_exponent_four (z : GaussianRat) (n : Nat) (hn : 0 < n) (h : gpow z n = gone) :
    gpow z 4 = gone :=
  mu4_pow_four z (circle_torsion z n hn h)

/-- The rational circle has no nontrivial cube root of unity. -/
theorem cube_root_trivial (z : GaussianRat) (h : gpow z 3 = gone) : z = gone := by
  rcases circle_torsion z 3 (by decide) h with h1 | h1 | h1 | h1
  · exact h1
  all_goals (rw [h1] at h; exact absurd h (by decide))

/-- The Pythagorean phase `(3 + 4i)/5` of `RationalUnitaryReachability` has infinite order. -/
theorem pythagorean_infinite_order (n : Nat) (hn : 0 < n) :
    gpow RationalUnitaryReachability.pythagoreanPhase n ≠ gone := by
  intro h
  rcases circle_torsion _ n hn h with h1 | h1 | h1 | h1 <;> exact absurd h1 (by decide)

/-- A statement in `Z[i]`: `(3 + 4i)^k = 3 + 4i (mod 5)` for every `k >= 1`, so
`2 Re (3 + 4i)^k` is prime to 5. It is linked to the rational phase by
`pythagorean_infinite_order_by_congruence`. -/
theorem pyth_pow_mod_five (k : Nat) :
    (zpow ⟨3, 4⟩ (k + 1)).re % 5 = 3 ∧ (zpow ⟨3, 4⟩ (k + 1)).im % 5 = 4 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [zpow_succ]
    obtain ⟨h1, h2⟩ := ih
    generalize zpow ⟨3, 4⟩ (k + 1) = u at h1 h2
    simp only [GaussInt.mul]
    constructor <;> omega

/-- A statement in `Z[i]`: no power `(3 + 4i)^k`, `k >= 1`, is `5^k` times a Gaussian integer.
The consequence for the rational phase `(3 + 4i)/5` is
`pythagorean_infinite_order_by_congruence`. -/
theorem pyth_not_five_multiple (k : Nat) (u : GaussInt) :
    zpow ⟨3, 4⟩ (k + 1) ≠ ⟨5 ^ (k + 1) * u.re, 5 ^ (k + 1) * u.im⟩ := by
  intro h
  have h1 := (pyth_pow_mod_five k).1
  rw [h] at h1
  change 5 ^ (k + 1) * u.re % 5 = 3 at h1
  rw [Int.pow_succ, Int.mul_comm (5 ^ k) 5, Int.mul_assoc, Int.mul_emod_right] at h1
  omega

/-- The congruence route to infinite order of the phase `(3 + 4i)/5` of
`RationalUnitaryReachability`, independent of `circle_torsion`: `((3 + 4i)/5)^(k+1) = 1` would
make `(3 + 4i)^(k+1) = 5^(k+1)`, against `pyth_not_five_multiple`. -/
theorem pythagorean_infinite_order_by_congruence (k : Nat) :
    gpow RationalUnitaryReachability.pythagoreanPhase (k + 1) ≠ gone := by
  intro h
  have hphase : RationalUnitaryReachability.pythagoreanPhase = embed ⟨3, 4⟩ 5 (by decide) := by
    apply gaussian_ext <;> decide
  rw [hphase, embed_pow] at h
  have hw := embed_eq_gone h
  apply pyth_not_five_multiple k ⟨1, 0⟩
  rw [hw]
  apply zext
  · show (5 : Int) ^ (k + 1) = 5 ^ (k + 1) * 1
    rw [Int.mul_one]
  · show (0 : Int) = 5 ^ (k + 1) * 0
    rw [Int.mul_zero]

/-! ## Sums of two squares: the identity and the residues modulo 4 -/

/-- Brahmagupta-Fibonacci on integer pairs. -/
theorem two_squares_mul (a b c d : Int) :
    (a * a + b * b) * (c * c + d * d) =
      (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) := by
  int_ring

/-- Euler's four-square identity: the norm of the integer quaternions is multiplicative. -/
theorem four_squares_mul (a b c d e f g h : Int) :
    (a * a + b * b + c * c + d * d) * (e * e + f * f + g * g + h * h) =
      (a * e - b * f - c * g - d * h) * (a * e - b * f - c * g - d * h) +
      (a * f + b * e + c * h - d * g) * (a * f + b * e + c * h - d * g) +
      (a * g - b * h + c * e + d * f) * (a * g - b * h + c * e + d * f) +
      (a * h + b * g - c * f + d * e) * (a * h + b * g - c * f + d * e) := by
  int_ring

theorem int_sq_mod_four (x : Int) : x * x % 4 = 0 ∨ x * x % 4 = 1 := by
  rw [Int.mul_emod]
  have h0 := Int.emod_nonneg x (b := 4) (by decide)
  have h1 := Int.emod_lt_of_pos x (b := 4) (by decide)
  generalize x % 4 = r at h0 h1
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- A sum of two squares is never `3 (mod 4)`. -/
theorem sum_two_sq_mod_four (x y : Int) : (x * x + y * y) % 4 ≠ 3 := by
  have hx := int_sq_mod_four x
  have hy := int_sq_mod_four y
  omega

/-! ## Descent: a prime dividing `a^2 + b^2` with `p` not dividing `a` is a sum of two squares -/

/-- Centred residue: `x = u + m q` with `-m <= 2u <= m`. -/
private theorem centred (x m : Int) (hm : 0 < m) :
    ∃ u q : Int, x = u + m * q ∧ -m ≤ 2 * u ∧ 2 * u ≤ m := by
  have hdec := Int.emod_add_mul_ediv x m
  have h0 := Int.emod_nonneg x (b := m) (by omega)
  have h1 := Int.emod_lt_of_pos x hm
  generalize x % m = s at hdec h0 h1
  generalize x / m = q at hdec
  if hs : 2 * s ≤ m then
    exact ⟨s, q, hdec.symm, by omega, hs⟩
  else
    refine ⟨s - m, q + 1, ?_, by omega, by omega⟩
    rw [Int.mul_add, Int.mul_one]; omega

private theorem four_sq_le {u m : Int} (h1 : -m ≤ 2 * u) (h2 : 2 * u ≤ m) :
    4 * (u * u) ≤ m * m := by
  have hp : 0 ≤ (m - 2 * u) * (m + 2 * u) := Int.mul_nonneg (by omega) (by omega)
  have e : (m - 2 * u) * (m + 2 * u) = m * m - (2 * u) * (2 * u) := by int_ring
  have e2 : (2 * u) * (2 * u) = (2 * 2) * (u * u) := by
    rw [Int.mul_assoc 2 u, Int.mul_left_comm u 2 u, ← Int.mul_assoc 2 2]
  omega

private theorem int_nonneg_of_mul_nonneg {m r : Int} (hm : 0 < m) (h : 0 ≤ m * r) : 0 ≤ r := by
  if hr : 0 ≤ r then exact hr
  else
    have := Int.mul_neg_of_pos_of_neg hm (by omega : r < 0)
    omega

private theorem sq_sum_eq_zero {u v : Int} (h : u * u + v * v = 0) : u = 0 ∧ v = 0 := by
  have hu := int_sq_nonneg u
  have hv := int_sq_nonneg v
  exact ⟨int_sq_eq_zero (by omega), int_sq_eq_zero (by omega)⟩

/-- One descent step: from `x^2 + y^2 = m p` with `1 < m < p` and `p` having no divisor
strictly between `1` and `p`, a representation `X^2 + Y^2 = r p` with `0 < r < m`. -/
private theorem descent_step (p m x y : Int) (hm1 : 1 < m) (hmp : m < p)
    (hprime : ∀ d : Int, 0 < d → d ∣ p → d = 1 ∨ d = p) (h : x * x + y * y = m * p) :
    ∃ r X Y : Int, 0 < r ∧ r < m ∧ X * X + Y * Y = r * p := by
  obtain ⟨u, s, hx, hu1, hu2⟩ := centred x m (by omega)
  obtain ⟨v, t, hy, hv1, hv2⟩ := centred y m (by omega)
  have hus : u = x - m * s := by omega
  have hvt : v = y - m * t := by omega
  have hr : u * u + v * v = m * (p - (x * s + x * s) + m * (s * s) - (y * t + y * t) + m * (t * t)) := by
    have e : u * u + v * v = (x * x + y * y) - m * ((x * s + x * s) - m * (s * s) + (y * t + y * t) - m * (t * t)) := by
      rw [hus, hvt]
      int_ring
    rw [e, h]
    int_ring
  generalize p - (x * s + x * s) + m * (s * s) - (y * t + y * t) + m * (t * t) = r at hr
  have hm0 : 0 < m := by omega
  have hr0 : 0 ≤ r := int_nonneg_of_mul_nonneg hm0
    (by rw [← hr]; exact Int.add_nonneg (int_sq_nonneg u) (int_sq_nonneg v))
  have hrm : 2 * r ≤ m := by
    have h4u := four_sq_le hu1 hu2
    have h4v := four_sq_le hv1 hv2
    have : m * (2 * r) ≤ m * m := by
      have e : m * (2 * r) = 2 * (m * r) := by int_ring
      omega
    exact int_le_of_pos_mul_le hm0 this
  have hrpos : 0 < r := by
    if hrz : r = 0 then
      exfalso
      rw [hrz, Int.mul_zero] at hr
      obtain ⟨hu0, hv0⟩ := sq_sum_eq_zero hr
      have hxs : x = m * s := by omega
      have hyt : y = m * t := by omega
      have hmm : m * (m * (s * s + t * t)) = m * p := by
        rw [← h, hxs, hyt]; int_ring
      have hmp' : m * (s * s + t * t) = p := int_eq_of_pos_mul_eq hm0 hmm
      rcases hprime m hm0 ⟨_, hmp'.symm⟩ with h1 | h1 <;> omega
    else omega
  refine ⟨r, r + s * u + t * v, s * v - t * u, hrpos, by omega, ?_⟩
  have hX : x * u + y * v = m * (r + s * u + t * v) := by
    have e : x * u + y * v = (u * u + v * v) + m * (s * u + t * v) := by
      rw [hx, hy]; int_ring
    rw [e, hr]; int_ring
  have hY : x * v - y * u = m * (s * v - t * u) := by
    rw [hx, hy]; int_ring
  have hmm : m * m * ((r + s * u + t * v) * (r + s * u + t * v) + (s * v - t * u) * (s * v - t * u)) =
      m * m * (r * p) := by
    calc m * m * ((r + s * u + t * v) * (r + s * u + t * v) + (s * v - t * u) * (s * v - t * u))
        = (m * (r + s * u + t * v)) * (m * (r + s * u + t * v)) +
          (m * (s * v - t * u)) * (m * (s * v - t * u)) := by int_ring
      _ = (x * u + y * v) * (x * u + y * v) + (x * v - y * u) * (x * v - y * u) := by rw [hX, hY]
      _ = (x * x + y * y) * (u * u + v * v) := by int_ring
      _ = m * m * (r * p) := by rw [h, hr]; int_ring
  exact int_eq_of_pos_mul_eq (int_sq_pos (by omega)) hmm

private theorem descent (p : Int) (hprime : ∀ d : Int, 0 < d → d ∣ p → d = 1 ∨ d = p) :
    ∀ N : Nat, ∀ m : Int, 0 < m → m ≤ N → m < p →
      (∃ x y : Int, x * x + y * y = m * p) → ∃ X Y : Int, X * X + Y * Y = p := by
  intro N
  induction N with
  | zero => intro m hm hmN; exfalso; omega
  | succ N ih =>
    intro m hm hmN hmp ⟨x, y, h⟩
    if h1 : m = 1 then
      exact ⟨x, y, by rw [h, h1, Int.one_mul]⟩
    else
      obtain ⟨r, X, Y, hr0, hrm, hXY⟩ := descent_step p m x y (by omega) hmp hprime h
      exact ih r hr0 (by omega) (by omega) ⟨X, Y, hXY⟩

/-- Integer divisors of a prime in the sense of `RationalUnitaryReachability.IsPrime`. -/
theorem int_divisors_of_isPrime {p : Nat} (hp : RationalUnitaryReachability.IsPrime p) :
    ∀ d : Int, 0 < d → d ∣ (p : Int) → d = 1 ∨ d = (p : Int) := by
  intro d hd hdp
  have h := Int.natAbs_dvd_natAbs.mpr hdp
  rw [Int.natAbs_natCast] at h
  rcases hp.2 d.natAbs h with h1 | h1 <;> omega

/-- Fermat descent: if a prime `p` divides `a^2 + b^2` and does not divide `a`, then `p` is
itself a sum of two integer squares. -/
theorem sum_two_squares_of_prime_dvd {p : Nat} (hp : RationalUnitaryReachability.IsPrime p)
    (a b : Int) (h : (p : Int) ∣ a * a + b * b) (ha : ¬ (p : Int) ∣ a) :
    ∃ X Y : Int, X * X + Y * Y = p := by
  have hp2 : (2 : Int) ≤ p := by have := hp.1; omega
  obtain ⟨u, s, hau, hu1, hu2⟩ := centred a p (by omega)
  obtain ⟨v, t, hbv, hv1, hv2⟩ := centred b p (by omega)
  have hu0 : u ≠ 0 := by
    intro hu; apply ha; exact ⟨s, by rw [hau, hu, Int.zero_add]⟩
  obtain ⟨k, hk⟩ := h
  have hm : u * u + v * v = (k - (u * s + u * s) - p * (s * s) - (v * t + v * t) - p * (t * t)) * p := by
    have e : a * a + b * b = u * u + v * v + p * ((u * s + u * s) + p * (s * s) + (v * t + v * t) + p * (t * t)) := by
      rw [hau, hbv]
      int_ring
    have e2 : u * u + v * v = (p : Int) * k - p * ((u * s + u * s) + p * (s * s) + (v * t + v * t) + p * (t * t)) := by
      omega
    rw [e2]
    int_ring
  generalize k - (u * s + u * s) - p * (s * s) - (v * t + v * t) - p * (t * t) = m at hm
  have hpos : 0 < u * u + v * v := by
    have := int_sq_pos hu0; have := int_sq_nonneg v; omega
  have hm0 : 0 < m := by
    if hm0 : 0 < m then exact hm0
    else
      have : m * (p : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega
  have hmp : m < p := by
    have h4u := four_sq_le hu1 hu2
    have h4v := four_sq_le hv1 hv2
    have : (p : Int) * (2 * m) ≤ p * p := by
      have e : (p : Int) * (2 * m) = 2 * (m * p) := by int_ring
      omega
    have := int_le_of_pos_mul_le (by omega) this
    omega
  exact descent p (int_divisors_of_isPrime hp) m.toNat m hm0 (by omega) hmp ⟨u, v, hm⟩

/-- A prime `p = 3 (mod 4)` dividing `a^2 + b^2` divides both `a` and `b`. -/
theorem prime_three_mod_four_dvd_sum_sq {p : Nat} (hp : RationalUnitaryReachability.IsPrime p)
    (h3 : p % 4 = 3) (a b : Int) (h : (p : Int) ∣ a * a + b * b) :
    (p : Int) ∣ a ∧ (p : Int) ∣ b := by
  have hnot : ∀ X Y : Int, X * X + Y * Y ≠ (p : Int) := by
    intro X Y hXY
    have := sum_two_sq_mod_four X Y
    rw [hXY] at this
    omega
  constructor
  · if ha : (p : Int) ∣ a then exact ha
    else
      obtain ⟨X, Y, hXY⟩ := sum_two_squares_of_prime_dvd hp a b h ha
      exact absurd hXY (hnot X Y)
  · if hb : (p : Int) ∣ b then exact hb
    else
      obtain ⟨X, Y, hXY⟩ := sum_two_squares_of_prime_dvd hp b a (by rw [Int.add_comm]; exact h) hb
      exact absurd hXY (hnot X Y)

/-! ## Small primes in the sense of `RationalUnitaryReachability.IsPrime` -/

theorem isPrime_of_bounded (p : Nat) (h2 : 2 ≤ p)
    (h : ∀ d, d < p + 1 → d ∣ p → d = 1 ∨ d = p) : RationalUnitaryReachability.IsPrime p :=
  ⟨h2, fun d hd => h d (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hd)) hd⟩

theorem isPrime_three : RationalUnitaryReachability.IsPrime 3 :=
  isPrime_of_bounded 3 (by decide) (by decide)

theorem isPrime_five : RationalUnitaryReachability.IsPrime 5 :=
  isPrime_of_bounded 5 (by decide) (by decide)

/-! ## Valuations: odd powers of `p = 3 (mod 4)` cannot divide a sum of two squares exactly -/

/-- If `p^(2k+1)` divides `a^2 + b^2`, then `p^(k+1)` divides `a` and `b`. -/
theorem prime_pow_dvd_sum_sq {p : Nat} (hp : RationalUnitaryReachability.IsPrime p)
    (h3 : p % 4 = 3) (k : Nat) :
    ∀ a b : Int, (p : Int) ^ (2 * k + 1) ∣ a * a + b * b →
      (p : Int) ^ (k + 1) ∣ a ∧ (p : Int) ^ (k + 1) ∣ b := by
  induction k with
  | zero =>
    intro a b h
    simp only [Nat.mul_zero, Nat.zero_add, Int.pow_one] at h ⊢
    exact prime_three_mod_four_dvd_sum_sq hp h3 a b h
  | succ k ih =>
    intro a b h
    have hP : (p : Int) ∣ a * a + b * b := by
      refine Int.dvd_trans ?_ h
      exact ⟨(p : Int) ^ (2 * k + 2), by rw [← Int.pow_succ']; congr 1⟩
    obtain ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩ := prime_three_mod_four_dvd_sum_sq hp h3 a b hP
    have hp0 : (p : Int) * p ≠ 0 := by
      have := hp.1; exact Int.ne_of_gt (int_sq_pos (by omega))
    have hsum : a * a + b * b = (p : Int) * p * (a1 * a1 + b1 * b1) := by
      rw [ha1, hb1]; int_ring
    have hpow : (p : Int) ^ (2 * (k + 1) + 1) = (p : Int) * p * (p : Int) ^ (2 * k + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega, Int.pow_succ, Int.pow_succ]
      int_ring
    rw [hpow, hsum] at h
    obtain ⟨h1, h2⟩ := ih a1 b1 (Int.dvd_of_mul_dvd_mul_left hp0 h)
    refine ⟨?_, ?_⟩
    · rw [ha1, Int.pow_succ, Int.mul_comm _ (p : Int)]; exact Int.mul_dvd_mul_left _ h1
    · rw [hb1, Int.pow_succ, Int.mul_comm _ (p : Int)]; exact Int.mul_dvd_mul_left _ h2

/-- The exponent of `p = 3 (mod 4)` in a factorisation `a^2 + b^2 = p^j m`, `p` not
dividing `m`, is even. -/
theorem sum_sq_valuation_even {p : Nat} (hp : RationalUnitaryReachability.IsPrime p)
    (h3 : p % 4 = 3) (a b m : Int) (j : Nat) (h : a * a + b * b = (p : Int) ^ j * m)
    (hm : ¬ (p : Int) ∣ m) : j % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
  · exact h0
  · exfalso
    have hj : j = 2 * (j / 2) + 1 := by omega
    generalize j / 2 = k at hj
    subst hj
    obtain ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩ := prime_pow_dvd_sum_sq hp h3 k a b ⟨m, h⟩
    have hpk : (p : Int) ^ (2 * k + 1) ≠ 0 := by
      have := hp.1; exact Int.ne_of_gt (Int.pow_pos (by omega))
    have e : (p : Int) ^ (2 * k + 1) * ((p : Int) * (a1 * a1 + b1 * b1)) =
        (p : Int) ^ (2 * k + 1) * m := by
      rw [← h, ha1, hb1, show 2 * k + 1 = k + k + 1 by omega, Int.pow_succ, Int.pow_add,
        Int.pow_succ]
      int_ring
    exact hm ⟨_, (Int.eq_of_mul_eq_mul_left hpk e).symm⟩

private theorem nat_dvd_of_int_dvd {m n : Nat} (h : (m : Int) ∣ (n : Int)) : m ∣ n := by
  have := Int.ofNat_dvd_left.mp h
  rwa [Int.natAbs_natCast] at this

private theorem exists_pow_mul_not_dvd_fuel (p : Nat) (hp : 2 ≤ p) :
    ∀ N n : Nat, 0 < n → n ≤ N → ∃ j m : Nat, n = p ^ j * m ∧ ¬ p ∣ m := by
  intro N
  induction N with
  | zero => intro n hn hnN; exfalso; omega
  | succ N ih =>
    intro n hn hnN
    if hd : p ∣ n then
      obtain ⟨n1, hn1⟩ := hd
      have hn1pos : 0 < n1 := by
        if h0 : n1 = 0 then rw [h0, Nat.mul_zero] at hn1; omega else omega
      have hlt : n1 < n := by
        rw [hn1]
        have : 1 * n1 < p * n1 := Nat.mul_lt_mul_of_pos_right (by omega) hn1pos
        omega
      obtain ⟨j, m, hjm, hm⟩ := ih n1 hn1pos (by omega)
      exact ⟨j + 1, m, by rw [hn1, hjm, Nat.pow_succ]; rw [Nat.mul_comm (p ^ j) p, Nat.mul_assoc], hm⟩
    else
      exact ⟨0, n, by rw [Nat.pow_zero, Nat.one_mul], hd⟩

/-- Every positive natural number is `p^j m` with `p` not dividing `m` (for `p >= 2`). -/
theorem exists_pow_mul_not_dvd (p : Nat) (hp : 2 ≤ p) (n : Nat) (hn : 0 < n) :
    ∃ j m : Nat, n = p ^ j * m ∧ ¬ p ∣ m :=
  exists_pow_mul_not_dvd_fuel p hp n n hn (Nat.le_refl n)

/-- A nonzero sum of two squares has even exact valuation at every prime `p = 3 (mod 4)`, in
the form `RationalUnitaryReachability.EvenPrimeValuation`. -/
theorem sum_sq_even_prime_valuation {p : Nat} (hp : RationalUnitaryReachability.IsPrime p)
    (h3 : p % 4 = 3) (a b : Int) (h0 : a * a + b * b ≠ 0) :
    RationalUnitaryReachability.EvenPrimeValuation p (a * a + b * b).natAbs := by
  have hnn : 0 ≤ a * a + b * b := Int.add_nonneg (int_sq_nonneg a) (int_sq_nonneg b)
  obtain ⟨j, m, hjm, hm⟩ := exists_pow_mul_not_dvd p hp.1 (a * a + b * b).natAbs
    (by omega)
  have hint : a * a + b * b = (p : Int) ^ j * (m : Int) := by
    rw [← Int.natAbs_of_nonneg hnn, hjm, Int.natCast_mul, Int.natCast_pow]
  have hj := sum_sq_valuation_even hp h3 a b m j hint
    (fun hd => hm (nat_dvd_of_int_dvd hd))
  have hj2 : j = 2 * (j / 2) := by omega
  refine ⟨j / 2, ?_, ?_⟩
  · rw [hjm, ← hj2]; exact Nat.dvd_mul_right _ _
  · intro hd
    rw [hjm, Nat.pow_succ, ← hj2] at hd
    exact hm ((Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by have := hp.1; omega))).mp hd)

/-- Necessity half of the two-squares criterion for positive rationals, in exactly the form
of the premise `twoSquares` of `RationalUnitaryReachability.gaussian_norm_iff_prime_parity`:
a positive rational that is a sum of two rational squares has a representative whose numerator
and denominator have even valuation at every prime `p = 3 (mod 4)`. -/
theorem two_squares_necessity (r : Rat) (hr : 0 < r) (h : ∃ x y : Rat, x * x + y * y = r) :
    RationalUnitaryReachability.RationalNormParity r := by
  obtain ⟨x, y, hxy⟩ := h
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      refine ⟨RawRat.add (RawRat.mul a a) (RawRat.mul b b), hxy, ?_⟩
      intro p hp h3
      have hnum : (RawRat.add (RawRat.mul a a) (RawRat.mul b b)).num =
          (a.num * b.den) * (a.num * b.den) + (b.num * a.den) * (b.num * a.den) := by
        simp only [RawRat.add, RawRat.mul]; int_ring
      have hden : (RawRat.add (RawRat.mul a a) (RawRat.mul b b)).den =
          (a.den * b.den) * (a.den * b.den) + 0 * 0 := by
        simp only [RawRat.add, RawRat.mul]; int_ring
      have hpos : 0 < (RawRat.add (RawRat.mul a a) (RawRat.mul b b)).num := by
        have hlt : RawRat.lt (RawRat.ofInt 0) (RawRat.add (RawRat.mul a a) (RawRat.mul b b)) := by
          rw [← hxy] at hr; exact hr
        simp only [RawRat.lt, RawRat.ofInt] at hlt
        omega
      have hdpos := (RawRat.add (RawRat.mul a a) (RawRat.mul b b)).den_pos
      constructor
      · rw [hnum]
        exact sum_sq_even_prime_valuation hp h3 _ _ (by rw [← hnum]; omega)
      · rw [hden]
        exact sum_sq_even_prime_valuation hp h3 _ _ (by rw [← hden]; omega)

/-- `RationalUnitaryReachability.gaussian_norm_iff_prime_parity` with only the sufficiency half
of the two-squares criterion left as a premise: necessity is `two_squares_necessity`. -/
theorem gaussian_norm_iff_prime_parity_of_sufficiency
    (sufficiency : ∀ r : Rat, 0 < r →
      RationalUnitaryReachability.RationalNormParity r → ∃ x y : Rat, x * x + y * y = r)
    (r : Rat) (hr : 0 < r) :
    (∃ a : GaussianRat, gnorm a = r) ↔ RationalUnitaryReachability.RationalNormParity r :=
  RationalUnitaryReachability.gaussian_norm_iff_prime_parity
    (fun r hr => ⟨two_squares_necessity r hr, sufficiency r hr⟩) r hr

/-! ## The rational obstruction with signed valuations (Euclid's lemma through `Nat.gcd`) -/

theorem prime_dvd_mul {p : Nat} (hp : RationalUnitaryReachability.IsPrime p) {x y : Int}
    (h : (p : Int) ∣ x * y) : (p : Int) ∣ x ∨ (p : Int) ∣ y := by
  have h1 : p ∣ x.natAbs * y.natAbs := by
    rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp h
  if hx : p ∣ x.natAbs then
    exact Or.inl (Int.ofNat_dvd_left.mpr hx)
  else
    have hcop : Nat.Coprime p x.natAbs := by
      rcases hp.2 (Nat.gcd p x.natAbs) (Nat.gcd_dvd_left _ _) with hg | hg
      · exact hg
      · exact absurd (hg ▸ Nat.gcd_dvd_right p x.natAbs) hx
    exact Or.inr (Int.ofNat_dvd_left.mpr (hcop.dvd_of_dvd_mul_left h1))

private theorem pow_mul_eq_exponents {p : Nat} (hp : 2 ≤ p) {α β : Nat} {X Y : Int}
    (h : (p : Int) ^ α * X = (p : Int) ^ β * Y) (hX : ¬ (p : Int) ∣ X) (hY : ¬ (p : Int) ∣ Y) :
    α = β := by
  have hpos : ∀ e : Nat, (p : Int) ^ e ≠ 0 := fun e => Int.ne_of_gt (Int.pow_pos (by omega))
  if hab : α < β then
    exfalso
    obtain ⟨d, hd⟩ : ∃ d, β = α + d + 1 := ⟨β - α - 1, by omega⟩
    have e : (p : Int) ^ α * X = (p : Int) ^ α * ((p : Int) * ((p : Int) ^ d * Y)) := by
      rw [h, hd, Int.pow_succ, Int.pow_add]
      int_ring
    exact hX ⟨_, Int.eq_of_mul_eq_mul_left (hpos α) e⟩
  else if hba : β < α then
    exfalso
    obtain ⟨d, hd⟩ : ∃ d, α = β + d + 1 := ⟨α - β - 1, by omega⟩
    have e : (p : Int) ^ β * Y = (p : Int) ^ β * ((p : Int) * ((p : Int) ^ d * X)) := by
      rw [← h, hd, Int.pow_succ, Int.pow_add]
      int_ring
    exact hY ⟨_, Int.eq_of_mul_eq_mul_left (hpos β) e⟩
  else omega

private theorem int_pow_mul_not_dvd {p : Nat} (hp : 2 ≤ p) (n : Int) (hn : n ≠ 0) :
    ∃ (j : Nat) (m : Int), n * n = (p : Int) ^ (2 * j) * (m * m) ∧ ¬ (p : Int) ∣ m := by
  obtain ⟨j, m, hjm, hm⟩ := exists_pow_mul_not_dvd p hp n.natAbs (by omega)
  refine ⟨j, (m : Int), ?_, fun hd => hm (nat_dvd_of_int_dvd hd)⟩
  have hsq : n * n = (n.natAbs : Int) * (n.natAbs : Int) := by
    rw [← Int.natCast_mul, ← Int.natAbs_mul, Int.natAbs_of_nonneg (int_sq_nonneg n)]
  rw [hsq, hjm, Int.natCast_mul, Int.natCast_pow, show 2 * j = j + j by omega, Int.pow_add]
  int_ring

/-- Necessity of the two-squares criterion with signed valuations: if `r` satisfies
`r * (p^j t) = p^i s` with `p = 3 (mod 4)` prime dividing neither `s` nor `t` and `i + j`
odd (so `v_p(r) = i - j` is odd), then `r` is not a sum of two rational squares. -/
theorem odd_valuation_not_two_rational_squares {p : Nat}
    (hp : RationalUnitaryReachability.IsPrime p) (h3 : p % 4 = 3)
    (i j : Nat) (hij : (i + j) % 2 = 1) (s t : Int) (hs : ¬ (p : Int) ∣ s)
    (ht : ¬ (p : Int) ∣ t) :
    ¬ ∃ x y : Rat, (x * x + y * y) * Q.ofInt ((p : Int) ^ j * t) = Q.ofInt ((p : Int) ^ i * s) := by
  intro ⟨x, y, hxy⟩
  have hp2 := hp.1
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      have heq := Quotient.exact hxy
      change (((a.num * a.num) * (b.den * b.den) + (b.num * b.num) * (a.den * a.den)) *
          ((p : Int) ^ j * t)) * 1 =
        ((p : Int) ^ i * s) * (((a.den * a.den) * (b.den * b.den)) * 1) at heq
      have hs0 : s ≠ 0 := fun h0 => hs ⟨0, by rw [h0, Int.mul_zero]⟩
      have hE0 : a.den * b.den ≠ 0 := Int.ne_of_gt (Int.mul_pos a.den_pos b.den_pos)
      have heq2 : ((a.num * b.den) * (a.num * b.den) + (b.num * a.den) * (b.num * a.den)) *
          ((p : Int) ^ j * t) = (p : Int) ^ i * s * ((a.den * b.den) * (a.den * b.den)) := by
        calc ((a.num * b.den) * (a.num * b.den) + (b.num * a.den) * (b.num * a.den)) *
              ((p : Int) ^ j * t)
            = (((a.num * a.num) * (b.den * b.den) + (b.num * b.num) * (a.den * a.den)) *
              ((p : Int) ^ j * t)) * 1 := by int_ring
          _ = ((p : Int) ^ i * s) * (((a.den * a.den) * (b.den * b.den)) * 1) := heq
          _ = (p : Int) ^ i * s * ((a.den * b.den) * (a.den * b.den)) := by int_ring
      generalize a.num * b.den = A at heq2
      generalize b.num * a.den = B at heq2
      generalize a.den * b.den = E at heq2 hE0
      have hS0 : A * A + B * B ≠ 0 := by
        intro h0
        rw [h0, Int.zero_mul] at heq2
        have hpi : (p : Int) ^ i ≠ 0 := Int.ne_of_gt (Int.pow_pos (by omega))
        have := int_sq_pos hE0
        rcases int_mul_eq_zero heq2.symm with h1 | h1
        · rcases int_mul_eq_zero h1 with h2 | h2
          · exact hpi h2
          · exact hs0 h2
        · omega
      have hnn : 0 ≤ A * A + B * B := Int.add_nonneg (int_sq_nonneg A) (int_sq_nonneg B)
      obtain ⟨u, m, hum, hm⟩ := exists_pow_mul_not_dvd p hp2 (A * A + B * B).natAbs
        (by omega)
      have hint : A * A + B * B = (p : Int) ^ u * (m : Int) := by
        rw [← Int.natAbs_of_nonneg hnn, hum, Int.natCast_mul, Int.natCast_pow]
      have hm' : ¬ (p : Int) ∣ (m : Int) := fun hd => hm (nat_dvd_of_int_dvd hd)
      have hu := sum_sq_valuation_even hp h3 A B m u hint hm'
      obtain ⟨l, e, hle, he⟩ := int_pow_mul_not_dvd hp2 E hE0
      have hfinal : (p : Int) ^ (u + j) * ((m : Int) * t) = (p : Int) ^ (i + 2 * l) * (s * (e * e)) := by
        rw [Int.pow_add, Int.pow_add]
        calc (p : Int) ^ u * (p : Int) ^ j * ((m : Int) * t)
            = ((p : Int) ^ u * (m : Int)) * ((p : Int) ^ j * t) := by int_ring
          _ = (p : Int) ^ i * s * (E * E) := by rw [← hint]; exact heq2
          _ = (p : Int) ^ i * (p : Int) ^ (2 * l) * (s * (e * e)) := by rw [hle]; int_ring
      have hX : ¬ (p : Int) ∣ (m : Int) * t := fun hd => (prime_dvd_mul hp hd).elim hm' ht
      have hY : ¬ (p : Int) ∣ s * (e * e) := fun hd =>
        (prime_dvd_mul hp hd).elim hs (fun hd2 => (prime_dvd_mul hp hd2).elim he he)
      have hexp := pow_mul_eq_exponents hp2 hfinal hX hY
      omega

private theorem three_not_dvd_one : ¬ ((3 : Nat) : Int) ∣ 1 := by decide

/-- `3` is not a sum of two rational squares (valuation `+1`). -/
theorem three_not_two_rational_squares : ¬ ∃ x y : Rat, x * x + y * y = 3 := by
  intro ⟨x, y, hxy⟩
  apply odd_valuation_not_two_rational_squares isPrime_three (by decide) 1 0 (by decide) 1 1
    three_not_dvd_one three_not_dvd_one
  refine ⟨x, y, ?_⟩
  rw [hxy]
  apply Quotient.sound
  change RawRat.equiv _ _
  simp only [RawRat.equiv, RawRat.mul, RawRat.ofInt]
  decide

/-- `1/3` is not a sum of two rational squares (valuation `-1`): no `x, y` with
`(x^2 + y^2) 3 = 1`. -/
theorem one_third_not_two_rational_squares : ¬ ∃ x y : Rat, (x * x + y * y) * 3 = 1 := by
  intro ⟨x, y, hxy⟩
  apply odd_valuation_not_two_rational_squares isPrime_three (by decide) 0 1 (by decide) 1 1
    three_not_dvd_one three_not_dvd_one
  exact ⟨x, y, hxy⟩

/-! ## Boundary cases and countermodels for the hypotheses -/

/-- The congruence condition is needed: `5 = 1 (mod 4)` divides `1^2 + 2^2` and not `1`. -/
theorem three_mod_four_needed :
    RationalUnitaryReachability.IsPrime 5 ∧ (5 : Int) ∣ 1 * 1 + 2 * 2 ∧ ¬ (5 : Int) ∣ 1 :=
  ⟨isPrime_five, by decide, by decide⟩

/-- Primality is needed: `15 = 3 (mod 4)` divides `6^2 + 12^2 = 180` and not `6`. -/
theorem primality_needed :
    ¬ RationalUnitaryReachability.IsPrime 15 ∧ 15 % 4 = 3 ∧
      (15 : Int) ∣ 6 * 6 + 12 * 12 ∧ ¬ (15 : Int) ∣ 6 := by
  refine ⟨fun h => ?_, by decide, by decide, by decide⟩
  rcases h.2 3 (by decide) with h1 | h1 <;> exact absurd h1 (by decide)

/-- Positivity is needed in `two_squares_necessity`: `0 = 0^2 + 0^2` has no representative of
even valuation (every power of 3 divides the numerator 0). -/
theorem norm_parity_zero_false : ¬ RationalUnitaryReachability.RationalNormParity 0 := by
  intro ⟨rep, hrep, hall⟩
  have hnum : rep.num = 0 := (Q.mk_eq_zero_iff rep).mp hrep
  obtain ⟨k, _, hk⟩ := (hall 3 isPrime_three (by decide)).1
  rw [hnum] at hk
  exact hk (Nat.dvd_zero _)

private theorem prime_not_norm_parity {p : Nat} (hp : RationalUnitaryReachability.IsPrime p)
    (h3 : p % 4 = 3) : ¬ RationalUnitaryReachability.RationalNormParity (Q.ofInt p) := by
  intro ⟨rep, hrep, hall⟩
  have he := Quotient.exact hrep
  change rep.num * 1 = (p : Int) * rep.den at he
  have hdpos := rep.den_pos
  have hN : rep.num.natAbs = rep.den.natAbs * p := by
    have : rep.num = rep.den * (p : Int) := by rw [Int.mul_one] at he; rw [he, Int.mul_comm]
    rw [this, Int.natAbs_mul, Int.natAbs_natCast]
  obtain ⟨⟨j, hj1, hj2⟩, ⟨k, hk1, hk2⟩⟩ := hall p hp h3
  rw [hN] at hj1 hj2
  have hp0 : 0 < p := by have := hp.1; omega
  if hjk : j ≤ k then
    apply hj2
    refine Nat.dvd_trans (Nat.pow_dvd_pow p (by omega : 2 * j + 1 ≤ 2 * k + 1)) ?_
    rw [Nat.pow_succ]
    exact Nat.mul_dvd_mul_right hk1 p
  else
    apply hk2
    have h1 : p ^ (2 * k + 2) ∣ rep.den.natAbs * p :=
      Nat.dvd_trans (Nat.pow_dvd_pow p (by omega : 2 * k + 2 ≤ 2 * j)) hj1
    rw [Nat.pow_succ, Nat.mul_comm (rep.den.natAbs) p, Nat.mul_comm _ p] at h1
    exact (Nat.mul_dvd_mul_iff_left hp0).mp h1

/-- The parity predicate is not vacuous: `3` has no representative with even valuations at 3,
since `num = 3 den` shifts the valuation by one. -/
theorem three_not_norm_parity : ¬ RationalUnitaryReachability.RationalNormParity (Q.ofInt 3) :=
  prime_not_norm_parity isPrime_three (by decide)

/-! ## Decided instances: sums of four squares below 150, and seven needs four -/

/-- Sums of four squares `a >= b >= c >= d` for `n = 0, ..., 149`, in order. -/
def fourSquareTable : List (Nat × Nat × Nat × Nat) :=
  [(0, 0, 0, 0), (1, 0, 0, 0), (1, 1, 0, 0), (1, 1, 1, 0), (2, 0, 0, 0), (2, 1, 0, 0),
     (2, 1, 1, 0), (2, 1, 1, 1), (2, 2, 0, 0), (3, 0, 0, 0), (3, 1, 0, 0), (3, 1, 1, 0),
     (3, 1, 1, 1), (3, 2, 0, 0), (3, 2, 1, 0), (3, 2, 1, 1), (4, 0, 0, 0), (4, 1, 0, 0),
     (4, 1, 1, 0), (4, 1, 1, 1), (4, 2, 0, 0), (4, 2, 1, 0), (4, 2, 1, 1), (3, 3, 2, 1),
     (4, 2, 2, 0), (5, 0, 0, 0), (5, 1, 0, 0), (5, 1, 1, 0), (5, 1, 1, 1), (5, 2, 0, 0),
     (5, 2, 1, 0), (5, 2, 1, 1), (4, 4, 0, 0), (5, 2, 2, 0), (5, 3, 0, 0), (5, 3, 1, 0),
     (6, 0, 0, 0), (6, 1, 0, 0), (6, 1, 1, 0), (6, 1, 1, 1), (6, 2, 0, 0), (6, 2, 1, 0),
     (6, 2, 1, 1), (5, 4, 1, 1), (6, 2, 2, 0), (6, 3, 0, 0), (6, 3, 1, 0), (6, 3, 1, 1),
     (6, 2, 2, 2), (7, 0, 0, 0), (7, 1, 0, 0), (7, 1, 1, 0), (7, 1, 1, 1), (7, 2, 0, 0),
     (7, 2, 1, 0), (7, 2, 1, 1), (6, 4, 2, 0), (7, 2, 2, 0), (7, 3, 0, 0), (7, 3, 1, 0),
     (7, 3, 1, 1), (7, 2, 2, 2), (7, 3, 2, 0), (7, 3, 2, 1), (8, 0, 0, 0), (8, 1, 0, 0),
     (8, 1, 1, 0), (8, 1, 1, 1), (8, 2, 0, 0), (8, 2, 1, 0), (8, 2, 1, 1), (7, 3, 3, 2),
     (8, 2, 2, 0), (8, 3, 0, 0), (8, 3, 1, 0), (8, 3, 1, 1), (8, 2, 2, 2), (8, 3, 2, 0),
     (8, 3, 2, 1), (7, 5, 2, 1), (8, 4, 0, 0), (9, 0, 0, 0), (9, 1, 0, 0), (9, 1, 1, 0),
     (9, 1, 1, 1), (9, 2, 0, 0), (9, 2, 1, 0), (9, 2, 1, 1), (8, 4, 2, 2), (9, 2, 2, 0),
     (9, 3, 0, 0), (9, 3, 1, 0), (9, 3, 1, 1), (9, 2, 2, 2), (9, 3, 2, 0), (9, 3, 2, 1),
     (8, 4, 4, 0), (9, 4, 0, 0), (9, 4, 1, 0), (9, 4, 1, 1), (10, 0, 0, 0), (10, 1, 0, 0),
     (10, 1, 1, 0), (10, 1, 1, 1), (10, 2, 0, 0), (10, 2, 1, 0), (10, 2, 1, 1), (9, 5, 1, 0),
     (10, 2, 2, 0), (10, 3, 0, 0), (10, 3, 1, 0), (10, 3, 1, 1), (10, 2, 2, 2), (10, 3, 2, 0),
     (10, 3, 2, 1), (9, 5, 3, 0), (10, 4, 0, 0), (10, 4, 1, 0), (10, 4, 1, 1), (10, 3, 3, 1),
     (10, 4, 2, 0), (11, 0, 0, 0), (11, 1, 0, 0), (11, 1, 1, 0), (11, 1, 1, 1), (11, 2, 0, 0),
     (11, 2, 1, 0), (11, 2, 1, 1), (8, 8, 0, 0), (11, 2, 2, 0), (11, 3, 0, 0), (11, 3, 1, 0),
     (11, 3, 1, 1), (11, 2, 2, 2), (11, 3, 2, 0), (11, 3, 2, 1), (10, 6, 0, 0), (11, 4, 0, 0),
     (11, 4, 1, 0), (11, 4, 1, 1), (11, 3, 3, 1), (11, 4, 2, 0), (11, 4, 2, 1), (11, 3, 3, 2),
     (12, 0, 0, 0), (12, 1, 0, 0), (12, 1, 1, 0), (12, 1, 1, 1), (12, 2, 0, 0), (12, 2, 1, 0)]

def sq4 (w : Nat × Nat × Nat × Nat) : Nat :=
  w.1 * w.1 + w.2.1 * w.2.1 + w.2.2.1 * w.2.2.1 + w.2.2.2 * w.2.2.2

theorem four_square_table_ok :
    ∀ n, n < 150 → sq4 (fourSquareTable.getD n (0, 0, 0, 0)) = n := by decide

/-- Every `n < 150` is a sum of four squares of natural numbers (a finite table, checked by
the kernel; Lagrange's theorem for every `n` is not stated). -/
theorem four_squares_below_150 (n : Nat) (hn : n < 150) :
    ∃ a b c d : Nat, a * a + b * b + c * c + d * d = n :=
  ⟨_, _, _, _, four_square_table_ok n hn⟩

private theorem nat_sq_ge_nine {a : Nat} (h : 3 ≤ a) : 9 ≤ a * a := Nat.mul_le_mul h h

/-- Minimum for `n = 7`. TASK: write 7 as a sum of `k` squares of natural numbers.
COMPARISON CLASS: sums of `k` squares, `k` a natural number. COST: `k`. Three squares do not
suffice (`seven_not_three_squares`), four do (`four_squares_below_150`), so the minimum is 4. -/
theorem seven_not_three_squares (a b c : Nat) : a * a + b * b + c * c ≠ 7 := by
  intro h
  have hb : ∀ a, a < 3 → ∀ b, b < 3 → ∀ c, c < 3 → a * a + b * b + c * c ≠ 7 := by decide
  if ha : 3 ≤ a then have := nat_sq_ge_nine ha; omega
  else if hb' : 3 ≤ b then have := nat_sq_ge_nine hb'; omega
  else if hc : 3 ≤ c then have := nat_sq_ge_nine hc; omega
  else exact hb a (by omega) b (by omega) c (by omega) h

/-! ## Decided contrast: the unit circle over `Z/7` is cyclic of order 8 -/

/-- Complex multiplication on pairs of residues modulo 7. -/
def mul7 (a b : Fin 7 × Fin 7) : Fin 7 × Fin 7 :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def pow7 (g : Fin 7 × Fin 7) : Nat → Fin 7 × Fin 7
  | 0 => (1, 0)
  | n + 1 => mul7 (pow7 g n) g

/-- The solutions of `x^2 + y^2 = 1` over `Z/7` are exactly the powers `g^0, ..., g^7` of
`g = (2, 2)`. -/
theorem mod7_circle_powers :
    ∀ x y : Fin 7, x * x + y * y = 1 ↔ ∃ k : Fin 8, pow7 (2, 2) k.val = (x, y) := by decide

/-- `g = (2, 2)` has order exactly 8 = 7 + 1, so the circle over `Z/7` has an element of order
8 > 4: the `mu_4` bound of `circle_torsion` is a property of `Q(i)`, not of finite carriers. -/
theorem mod7_generator_order :
    pow7 (2, 2) 8 = (1, 0) ∧ ∀ k : Fin 8, 0 < k.val → pow7 (2, 2) k.val ≠ (1, 0) := by decide

theorem mod7_circle_count :
    ((List.finRange 7).flatMap fun x => (List.finRange 7).filter fun y => x * x + y * y = 1).length
      = 8 := by decide

end WitnessedDifference.RationalCircleSquares
