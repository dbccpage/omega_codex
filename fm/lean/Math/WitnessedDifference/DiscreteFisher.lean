/-!
# A finite Fisher form on a chain of points: its exact change and three ways to write it

AuthorityEffect: None.

Fourth slice of the study "Three action principles, one witness?" of 2026-11-12. New
statements; nothing is copied from a legacy repository and no other module is imported.

Source. L. Smolin, "Quantum mechanics and the principle of maximal variety",
arXiv:1506.02938, version 1 (9 June 2015), eq. (31): the term `rho ((1/rho) d rho)^2`
integrated over positions, "the term whose variation gives the Bohmian quantum potential",
and eq. (52): the potential written as the second derivative of `sqrt rho` over `sqrt rho`.
Both equations are Supplied as read from a text extraction and are recorded in
`docs/wdp_discrete_fisher.md`. This module states no integral, no derivative and no limit.

Declared presentation. A table `a : Nat → Int` of integers stands for the square roots of a
positive table `rho`, so `rho k = a k * a k`. Working with `a` keeps every statement a statement
about integers; nothing here needs a square root to exist. `pair x y = (y - x)^2` is the
contribution of two neighbouring entries, and `energy a n` is the sum of `pair (a k) (a (k+1))`
for `k < n`. In the continuum notation of the source, `(d rho)^2 / rho = 4 (d sqrt rho)^2`,
so `4 * energy` is one finite form of the source's term.

Stated here.
* `amp_step`, `energy_bump`: the exact change of the sum when one interior entry `a j` is
  moved by `e` is `e * (2 * (2 * a j - a (j-1) - a (j+1))) + 2 * e^2`. The coefficient of `e`
  is minus twice the second difference of `a` at `j`. There is no remainder beyond `2 * e^2`.
* `first_order_zero_iff`, `amp_step_min`, `amp_step_min_strict`: the coefficient of `e` is
  zero exactly when the second difference is zero, and then the entry is the strict least
  value of the two neighbouring terms.
* `rho_step`: moving `a j` by `e` moves `rho j` by `e * (2 * a j) + e^2`.
* `density_coeff_cross`, `density_coeff_all_moves`: the link between the two first-order
  coefficients, cross-multiplied. An integer `d` is the coefficient of the sum per unit of
  density exactly when `d * a j` is minus the second difference. `density_coeff_unique` and
  `density_coeff_zero_iff`: for a nonzero entry there is at most one such `d`, and it is zero
  exactly when the second difference is. `density_coeff_unique_needs_nonzero`: uniqueness
  fails without that hypothesis. `density_coeff_not_integral`: for the entries `0, 2, 1` no
  integer `d` exists, so the coefficient is a fraction in general.
* `mid_exact`, `forward_split`, `mean_split`, `mean_le`: three ways to write one term of
  the source's sum from the table `rho` alone, compared with `4 * pair`. Dividing by the
  square of the mean of the two square roots gives `4 * pair` exactly. Dividing by the
  left entry leaves a remainder of third order in the difference, of either sign
  (`forward_defect_positive`, `forward_defect_negative`). Dividing by the mean of the two
  entries leaves a remainder of fourth order that is never positive.

Not stated here: the sum around a closed ring (the finite check covers rings), any statement
with a division carried out, the particle form of the source's variety (its eqs. 6 to 9),
its error term, a limit, or an equation of motion. These are formal identities on finite
integer tables. None is an operational specification or a performed witnessing, and none is
a statement about a physical system.
-/

namespace WitnessedDifference.DiscreteFisher

theorem two_mul_sum (x : Int) : 2 * x = x + x := by omega
theorem three_mul_sum (x : Int) : 3 * x = x + x + x := by omega
theorem four_mul_sum (x : Int) : 4 * x = x + x + x + x := by omega
theorem mul_two_sum (x : Int) : x * 2 = x + x := by omega
theorem mul_three_sum (x : Int) : x * 3 = x + x + x := by omega
theorem mul_four_sum (x : Int) : x * 4 = x + x + x + x := by omega

/-- Expand both sides of an integer polynomial identity into sums of products of the
variables and compare them term by term. -/
macro "poly" : tactic => `(tactic| (
  simp only [two_mul_sum, three_mul_sum, four_mul_sum, mul_two_sum, mul_three_sum, mul_four_sum,
    Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul, Int.neg_neg,
    Int.neg_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega))

/-- A square is not negative. -/
theorem sq_nonneg (e : Int) : 0 ≤ e * e := by
  cases Int.le_total 0 e with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    rwa [Int.neg_mul_neg] at this

/-- The square of a nonzero integer is positive. -/
theorem sq_pos {e : Int} (h : e ≠ 0) : 0 < e * e := by
  cases Int.lt_or_gt_of_ne h with
  | inl hneg =>
    have := Int.mul_pos (Int.neg_pos_of_neg hneg) (Int.neg_pos_of_neg hneg)
    rwa [Int.neg_mul_neg] at this
  | inr hpos => exact Int.mul_pos hpos hpos

/-- The contribution of two neighbouring entries: the square of their difference. -/
def pair (x y : Int) : Int := (y - x) * (y - x)

/-- Statement 1, local form. Entries `p, c, q` in a row; the middle one is moved by `e`.
The two terms that contain it change by exactly `e * (2 * (2c - p - q)) + 2 e^2`. -/
theorem amp_step (p c q e : Int) :
    pair p (c + e) + pair (c + e) q =
      pair p c + pair c q + e * (2 * (2 * c - p - q)) + 2 * (e * e) := by
  unfold pair; poly

/-- The coefficient of `e` is zero exactly when the second difference `p + q - 2c` is zero. -/
theorem first_order_zero_iff (p c q : Int) : 2 * (2 * c - p - q) = 0 ↔ p + q = 2 * c := by
  constructor <;> intro h <;> omega

/-- When the second difference is zero, no move of the middle entry lowers the two terms. -/
theorem amp_step_min (p c q e : Int) (h : p + q = 2 * c) :
    pair p c + pair c q ≤ pair p (c + e) + pair (c + e) q := by
  have h0 : 2 * (2 * c - p - q) = 0 := (first_order_zero_iff p c q).2 h
  rw [amp_step, h0, Int.mul_zero]
  have := sq_nonneg e
  omega

/-- When the second difference is zero, every nonzero move raises the two terms. -/
theorem amp_step_min_strict (p c q e : Int) (h : p + q = 2 * c) (he : e ≠ 0) :
    pair p c + pair c q < pair p (c + e) + pair (c + e) q := by
  have h0 : 2 * (2 * c - p - q) = 0 := (first_order_zero_iff p c q).2 h
  rw [amp_step, h0, Int.mul_zero]
  have := sq_pos he
  omega

/-- When the second difference is not zero, moving the middle entry by one unit up and by
one unit down gives two different values of the two terms: the first-order change does not
vanish there. -/
theorem amp_step_not_flat (p c q : Int) (h : p + q ≠ 2 * c) :
    pair p (c + 1) + pair (c + 1) q ≠ pair p (c + -1) + pair (c + -1) q := by
  rw [amp_step, amp_step]
  omega

/-- Moving the square root by `e` moves its square by `e * (2c) + e^2`. -/
theorem rho_step (c e : Int) : (c + e) * (c + e) = c * c + e * (2 * c) + e * e := by poly

/-- The coefficient per unit of density, cross-multiplied. An integer `d` multiplies the
first-order coefficient `2 * c` of the density to give the first-order coefficient
`2 * (2 * c - p - q)` of the two terms exactly when `d * c` is minus the second difference
`p + q - 2 * c`. No division is carried out. -/
theorem density_coeff_cross (p c q d : Int) :
    d * (2 * c) = 2 * (2 * c - p - q) ↔ d * c + (p + q - 2 * c) = 0 := by
  have h : d * (2 * c) = 2 * (d * c) := Int.mul_left_comm d 2 c
  rw [h]
  constructor <;> intro h' <;> omega

/-- The same link for every move: the first-order change `e * (2 * (2 * c - p - q))` of the
two terms is `d` times the first-order change `e * (2 * c)` of the density, for every integer
move `e`, exactly when `d * c + (p + q - 2 * c) = 0`. -/
theorem density_coeff_all_moves (p c q d : Int) :
    (∀ e : Int, e * (2 * (2 * c - p - q)) = d * (e * (2 * c))) ↔
      d * c + (p + q - 2 * c) = 0 := by
  rw [← density_coeff_cross]
  constructor
  · intro h
    have h1 := h 1
    rw [Int.one_mul, Int.one_mul] at h1
    exact h1.symm
  · intro h e
    rw [Int.mul_left_comm d e, h]

/-- For a nonzero amplitude there is at most one such coefficient. -/
theorem density_coeff_unique (p c q d1 d2 : Int) (hc : c ≠ 0)
    (h1 : d1 * c + (p + q - 2 * c) = 0) (h2 : d2 * c + (p + q - 2 * c) = 0) : d1 = d2 :=
  Int.eq_of_mul_eq_mul_right hc (by omega)

/-- For a nonzero amplitude the coefficient is zero exactly when the second difference is. -/
theorem density_coeff_zero_iff (p c q d : Int) (hc : c ≠ 0)
    (h : d * c + (p + q - 2 * c) = 0) : d = 0 ↔ p + q = 2 * c := by
  constructor
  · intro hd
    rw [hd, Int.zero_mul] at h
    omega
  · intro hpq
    have hdc : d * c = 0 := by omega
    cases Int.mul_eq_zero.1 hdc with
    | inl hd => exact hd
    | inr hc0 => exact absurd hc0 hc

/-- The hypothesis `c ≠ 0` of `density_coeff_unique` cannot be dropped: with `c = 0` and
`p + q = 0` both `d = 0` and `d = 1` satisfy the equation. -/
theorem density_coeff_unique_needs_nonzero :
    ¬ ∀ p c q d1 d2 : Int, d1 * c + (p + q - 2 * c) = 0 → d2 * c + (p + q - 2 * c) = 0 →
      d1 = d2 :=
  fun h => absurd (h 0 0 0 0 1 (by decide) (by decide)) (by decide)

/-- An integer coefficient need not exist: for `p = 0, c = 2, q = 1` the second difference is
`-3`, and no integer `d` has `d * 2 = 3`. The coefficient is a fraction in general; the
integer statement is the cross-multiplied one. -/
theorem density_coeff_not_integral :
    ¬ ∃ d : Int, d * 2 + (0 + 1 - 2 * 2) = 0 := by
  intro ⟨d, h⟩
  omega

/-- The sum of `pair (a k) (a (k+1))` for `k < n`. -/
def energy (a : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => energy a n + pair (a n) (a (n + 1))

/-- The table `a` with entry `j` moved by `e`. -/
def bump (a : Nat → Int) (j : Nat) (e : Int) : Nat → Int :=
  fun k => if k = j then a k + e else a k

theorem bump_at (a : Nat → Int) (j : Nat) (e : Int) : bump a j e j = a j + e := by
  simp [bump]

theorem bump_off (a : Nat → Int) {j k : Nat} (e : Int) (h : k ≠ j) : bump a j e k = a k := by
  simp [bump, h]

/-- Terms that end before the moved entry do not change. -/
theorem energy_bump_before (a : Nat → Int) (j : Nat) (e : Int) :
    ∀ n, n < j → energy (bump a j e) n = energy a n
  | 0, _ => rfl
  | n + 1, h => by
    have hn : n ≠ j := by omega
    have hn1 : n + 1 ≠ j := by omega
    show energy (bump a j e) n + pair (bump a j e n) (bump a j e (n + 1)) = _
    rw [energy_bump_before a j e n (by omega), bump_off a e hn, bump_off a e hn1]
    rfl

/-- The sum up to and including both terms that contain the moved entry `i + 1`. -/
theorem energy_bump_at (a : Nat → Int) (i : Nat) (e : Int) :
    energy (bump a (i + 1) e) (i + 2) =
      energy a (i + 2) + e * (2 * (2 * a (i + 1) - a i - a (i + 2))) + 2 * (e * e) := by
  show energy (bump a (i + 1) e) i + pair (bump a (i + 1) e i) (bump a (i + 1) e (i + 1))
      + pair (bump a (i + 1) e (i + 1)) (bump a (i + 1) e (i + 2)) = _
  rw [energy_bump_before a (i + 1) e i (by omega), bump_at,
    bump_off a e (show i ≠ i + 1 by omega), bump_off a e (show i + 2 ≠ i + 1 by omega)]
  have key := amp_step (a i) (a (i + 1)) (a (i + 2)) e
  show energy a i + pair (a i) (a (i + 1) + e) + pair (a (i + 1) + e) (a (i + 2)) =
    energy a i + pair (a i) (a (i + 1)) + pair (a (i + 1)) (a (i + 2))
      + e * (2 * (2 * a (i + 1) - a i - a (i + 2))) + 2 * (e * e)
  omega

/-- Later terms do not change either. -/
theorem energy_bump_after (a : Nat → Int) (i : Nat) (e : Int) :
    ∀ m, energy (bump a (i + 1) e) (i + 2 + m) =
      energy a (i + 2 + m) + e * (2 * (2 * a (i + 1) - a i - a (i + 2))) + 2 * (e * e)
  | 0 => energy_bump_at a i e
  | m + 1 => by
    show energy (bump a (i + 1) e) (i + 2 + m)
        + pair (bump a (i + 1) e (i + 2 + m)) (bump a (i + 1) e (i + 2 + m + 1)) = _
    rw [energy_bump_after a i e m, bump_off a e (show i + 2 + m ≠ i + 1 by omega),
      bump_off a e (show i + 2 + m + 1 ≠ i + 1 by omega)]
    show _ = energy a (i + 2 + m) + pair (a (i + 2 + m)) (a (i + 2 + m + 1))
      + e * (2 * (2 * a (i + 1) - a i - a (i + 2))) + 2 * (e * e)
    omega

/-- Statement 1, chain form. On a chain of `n + 1` entries, moving an interior entry
`a (i + 1)` by `e` changes the whole sum by exactly
`e * (2 * (2 * a (i+1) - a i - a (i+2))) + 2 * e^2`. -/
theorem energy_bump (a : Nat → Int) (i n : Nat) (e : Int) (h : i + 1 < n) :
    energy (bump a (i + 1) e) n =
      energy a n + e * (2 * (2 * a (i + 1) - a i - a (i + 2))) + 2 * (e * e) := by
  have hn : n = i + 2 + (n - (i + 2)) := by omega
  rw [hn]
  exact energy_bump_after a i e (n - (i + 2))

/-- Statement 2. With `rho = a^2` at two neighbouring points `a, b`: the squared difference
of the `rho` values equals the squared difference of the square roots times the square of
their sum. Dividing by the square of the mean `(a + b) / 2` therefore gives `4 * pair a b`
with no remainder. -/
theorem mid_exact (a b : Int) :
    (b * b - a * a) * (b * b - a * a) = pair a b * ((a + b) * (a + b)) := by
  unfold pair; poly

/-- Statement 3. The same squared difference, compared with `4 * pair a b * rho_left`:
the remainder is `(b - a)^3 * (b + 3a)`. Dividing by the left entry `rho = a^2` therefore
gives `4 * pair a b` plus a term of third order in the difference. -/
theorem forward_split (a b : Int) :
    (b * b - a * a) * (b * b - a * a) =
      4 * (pair a b * (a * a)) + (b - a) * (b - a) * (b - a) * (b + 3 * a) := by
  unfold pair; poly

/-- The third-order remainder is positive for the table `1, 2`. -/
theorem forward_defect_positive :
    0 < ((2 : Int) - 1) * (2 - 1) * (2 - 1) * (2 + 3 * 1) := by decide

/-- The third-order remainder is negative for the table `2, 1`. -/
theorem forward_defect_negative :
    ((1 : Int) - 2) * (1 - 2) * (1 - 2) * (1 + 3 * 2) < 0 := by decide

/-- Statement 4. Twice the squared difference, compared with `4 * pair a b * (a^2 + b^2)`:
the remainder is `-2 (b - a)^4`. Dividing by the mean `(a^2 + b^2) / 2` of the two entries
therefore gives `4 * pair a b` minus a term of fourth order in the difference. -/
theorem mean_split (a b : Int) :
    2 * ((b * b - a * a) * (b * b - a * a)) =
      4 * (pair a b * (a * a + b * b)) - 2 * (pair a b * pair a b) := by
  unfold pair; poly

/-- The fourth-order remainder is never positive: the mean form never exceeds `4 * pair`. -/
theorem mean_le (a b : Int) :
    2 * ((b * b - a * a) * (b * b - a * a)) ≤ 4 * (pair a b * (a * a + b * b)) := by
  rw [mean_split]
  have := sq_nonneg (pair a b)
  omega

end WitnessedDifference.DiscreteFisher
