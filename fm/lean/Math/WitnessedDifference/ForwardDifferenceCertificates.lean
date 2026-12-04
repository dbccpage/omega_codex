import WitnessedDifference.FiniteHermitianization

/-!
# Forward-difference certificates over the rational `Q`

Source: PFP (proposal_fidelity_protocol_pfp) at revision
`8050c66900899771766f33e8f5fdd200b7dd9120`, read in full:
`pfp/infrastructure/tower_evidence/level_engine/v1/engine/lean/ExactRat/Poly.lean`
(declarations `eval_diff`, `eval_padd`, `eval_pneg`, `eval_scale`, `eval_shift`,
`nonneg_step`, `pos_step`, `nonneg_from`, `pos_from`, `eval_append`, `eval_reverse`,
`halving_bound`), identical to
`pfp/infrastructure/tower_evidence/level_engine/v2/lean/sources/ExactRat/Poly.lean` and, after
a two-line vendoring header, to
`papers/pfp/008_pfp_mssn_tower_challenges_and_retraction_benchmarks/lean4/ExactRat/Poly.lean`
and to the unbuilt archive copy
`research/recovered_sources/external_sources/anomalon/lean4/ExactRat/Poly.lean` in this
repository; `pfp/infrastructure/tower_evidence/level_engine/v1/payload/rated_limits/lean/RatedLimits.lean`
(identical to `v2/lean/sources/RatedLimits.lean`; declarations `below`, `above`,
`eval_below`, `eval_above`, `num_pos`, `den_pos`, `lim_pos`, `c_pos`,
`pos_denominator_positive`, `pos_bound_holds`, `near_slow_bound_holds`,
`near_zero_denominator_positive`); `.../v1/payload/rated_limits/spec.py` (identical up to
imports and a header comment to `pfp/infrastructure/tower_research/level_engine/payload/rated_limits/spec.py`),
`RESTATEMENT.md` and `instance.json` there. This module is a Lean 4.33 core-only
reconstruction over `WitnessedDifference.FiniteHermitianization.Q`, not a copy.

Layer: operational specification. A finite Boolean check at one start point, decided by
`decide`, is turned into a bound for every natural from that point (or every dyadic depth
from `k0`). It is not a performed witnessing of any listed mesh and not a structural
obstruction.

Content. Order facts on `Q` missing from FiniteHermitianization: `le_refl`, `lt_irrefl`,
`le_of_lt`, `lt_trans`, `le_trans`, `pos_add_nonneg`, `zero_lt_one`,
`nonneg_of_mul_pos_left`, `mul_right_cancel`. Naturals and powers inside `Q`: `natQ`
(counting), `natQ_nonneg`, `natQ_pos`, `natQ_ne_zero`, `qpow`, `qpow_pos`. Coefficient
lists (lowest power first, Horner `eval`) with `padd`, `pneg`, `scale`, `shift`, `diff` and
`eval_padd`, `eval_pneg`, `eval_scale`, `eval_shift`, `eval_diff` (`diff p` evaluates to
`p (x + 1) - p x` for every `x`). `nonneg_from`: if the `d`-th forward difference of `p` is
a constant list and `p`, `Δp`, ..., `Δ^d p` are nonnegative at `n0`, then `0 ≤ p n` for every
natural `n ≥ n0`; `pos_from` is the strict form. `eval_reverse_mul` (for every `x`) and
`eval_reverse` (for `x ≠ 0`) relate a reversed list to the value at `x⁻¹`; `halving_bound`
turns two checks at `2 ^ k0` into `0 ≤ c - g (1 / 2 ^ k)` and `0 ≤ c + g (1 / 2 ^ k)` for every
`k ≥ k0`. `rated_limit` reduces `L - C / n ≤ P n / D n ≤ L + C / n` for every `n ≥ n0 ≥ 1` to
a strict check on `D` and two nonnegativity checks on the polynomials `rateUpper` and
`rateLower`; `third_rate` is its instance `(n + 2) / (3 n)`, `L = 1 / 3`, `C = 2 / 3`, for
every `n ≥ 1`; `halving_identity` is a `halving_bound` instance (`g x = x`, `c = 1 / 2`,
`k ≥ 1`).

Admissions: `S0_lean_core_host`; the chosen carrier `Q` of FiniteHermitianization (rational
data only, with `0⁻¹ = 0`; no real-valued version is claimed); polynomials supplied as
coefficient lists of `Q`; the hypotheses are Booleans decided at the single start point;
`DecidableEq Q` and the decidable order on `Q` (used by `tailZero`, `startsNonneg`,
`startsPositive` and the fixtures); the target `L`, the constant `C`, the start `n0` and the
difference orders are supplied with each instance.

Bounds. `third_rate` is an upper bound on a distance. Task: bound `|a_n - 1 / 3|` for
`a_n = (n + 2) / (3 n)`. Comparison class: constants `C` with `|a_n - 1 / 3| ≤ C / n` for every
natural `n ≥ 1`. Cost measure: the value of `C` in `Q`. `third_rate` carries `C = 2 / 3`;
`third_rate_constant_least` states that every `C` in the class has `2 / 3 ≤ C`, so `2 / 3` is
the least such constant; `third_rate_constant_sharp` is the decided instance `C = 1 / 3`
failing at `n = 1`. `halving_identity` is a bound `|g (1 / 2 ^ k)| ≤ 1 / 2` for every `k ≥ 1`, with
the same comparison class over `c` and depth start `k0`; `halving_identity_fails_at_zero`
shows `k0 = 0` fails. No minimum on the size of a certificate is claimed.

Negative fixtures and countermodels: `nonneg_from_needs_const` (`1 - n`),
`nonneg_from_needs_start` (`-1`), `pos_from_needs_strict_start` (the zero polynomial),
`rated_limit_needs_positive_start` (`(n + 2) / (n + 1)`, `L = C = 1`: every check passes from
`0`, the bound fails at `0`), `rated_limit_needs_positive_den` (`D = -1`, `C = -1`),
`eval_reverse_needs_nonzero`, `third_rate_fails_at_zero`, `halving_identity_fails_at_zero`.

Differences from the legacy. (1) The legacy works over its own carrier `ExactRat.QN`; here
the carrier is the `Q` of FiniteHermitianization by import, which has no trichotomy lemma,
so `nonneg_of_mul_pos_left` goes through `le_of_mul_le_mul_left` instead of a case split.
(2) `eval_reverse_mul` is stated for every `x` (multiplied by `x`, both sides vanish at `0`)
and `eval_reverse` only for nonempty lists, instead of one statement with `length - 1`.
(3) Rated limit. The legacy `pos_bound_holds` states, for every `n ≥ 1`, the
cleared-denominator form `0 ≤ C Q(n) - n (P(n) - L Q(n))` and `0 ≤ C Q(n) + n (P(n) - L Q(n))`
for the generated fixture `num_pos = [2, 1]`, `den_pos = [0, 3]`, `L = 1 / 3`, `C = 2 / 3`, with
`pos_denominator_positive` as a separate clause; spec.py reads that pair as
`|a_n - L| ≤ C / n` without a Lean theorem for the divided form. Here `rateUpper` and
`rateLower` evaluate to the same two polynomials as the legacy `below` and `above` (written
in another order, same difference orders 0 and 1 from `n0 = 1`), and `rated_limit` is one
general theorem over any `P`, `D`, `L`, `C` that also carries the division step, with
explicit `n0 ≥ 1` (spec.py requires start at least 1 in `well_formed`) and positive `D`;
`third_rate` states the divided form `L - C / n ≤ a_n ≤ L + C / n` as two inequalities, not
with an absolute value, for every `n ≥ 1`, which is the legacy range. `third_rate_constant_sharp`
matches the legacy negative `near_slow_bound_holds` (`C = 1 / 3`, refuted at `n = 1`). Not
carried: the legacy fixtures `near_far`, `near_zero`, `near_modulus`, `near_sample`, the
`modulusOk` and `samplesExact` clauses. (4) The `Int`-polynomial variant named in the slice is not built separately:
`Int` data embed into `Q`. Not carried: the refined-sums every-depth claim for left Riemann
sums (it needs a closed form per integrand), the Python Cauchy-bound scan, and any
real-valued limit statement.
-/

namespace WitnessedDifference.ForwardDifferenceCertificates

open WitnessedDifference.FiniteHermitianization

/-! ## Order facts on `Q` that the inductions use -/

theorem int_lt_of_pos_mul_lt {c x y : Int} (hc : 0 < c) (h : c * x < c * y) : x < y := by
  if hxy : x < y then exact hxy
  else
    have hyx : y ≤ x := by omega
    have hm : c * y ≤ c * x := Int.mul_le_mul_of_nonneg_left hyx (Int.le_of_lt hc)
    omega

theorem le_refl (a : Q) : a ≤ a := by
  induction a using Quotient.ind with
  | _ a =>
    change a.num * a.den ≤ a.num * a.den
    exact Int.le_refl _

theorem lt_irrefl (a : Q) : ¬ a < a := by
  induction a using Quotient.ind with
  | _ a =>
    change ¬ a.num * a.den < a.num * a.den
    exact Int.lt_irrefl _

theorem le_of_lt {a b : Q} (h : a < b) : a ≤ b := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change a.num * b.den < b.num * a.den at h
      change a.num * b.den ≤ b.num * a.den
      exact Int.le_of_lt h

theorem lt_trans {a b c : Q} (hab : a < b) (hbc : b < c) : a < c := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      induction c using Quotient.ind with
      | _ c =>
        change a.num * b.den < b.num * a.den at hab
        change b.num * c.den < c.num * b.den at hbc
        change a.num * c.den < c.num * a.den
        apply int_lt_of_pos_mul_lt b.den_pos
        have h1 := Int.mul_lt_mul_of_pos_right hab c.den_pos
        have h2 := Int.mul_lt_mul_of_pos_right hbc a.den_pos
        have e1 : b.den * (a.num * c.den) = a.num * b.den * c.den := by int_ring
        have e2 : b.num * a.den * c.den = b.num * c.den * a.den := by int_ring
        have e3 : b.den * (c.num * a.den) = c.num * b.den * a.den := by int_ring
        omega

theorem le_trans {a b c : Q} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      induction c using Quotient.ind with
      | _ c =>
        change a.num * b.den ≤ b.num * a.den at hab
        change b.num * c.den ≤ c.num * b.den at hbc
        change a.num * c.den ≤ c.num * a.den
        apply int_le_of_pos_mul_le b.den_pos
        have h1 := Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt c.den_pos)
        have h2 := Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt a.den_pos)
        have e1 : b.den * (a.num * c.den) = a.num * b.den * c.den := by int_ring
        have e2 : b.num * a.den * c.den = b.num * c.den * a.den := by int_ring
        have e3 : b.den * (c.num * a.den) = c.num * b.den * a.den := by int_ring
        omega

theorem pos_add_nonneg {a b : Q} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change 0 * a.den < a.num * 1 at ha
      change 0 * b.den ≤ b.num * 1 at hb
      change 0 * (a.den * b.den) < (a.num * b.den + b.num * a.den) * 1
      have h1 : 0 < a.num * b.den := Int.mul_pos (by omega) b.den_pos
      have h2 : 0 ≤ b.num * a.den := Int.mul_nonneg (by omega) (Int.le_of_lt a.den_pos)
      have h0 : 0 * (a.den * b.den) = 0 := Int.zero_mul _
      omega

theorem zero_lt_one : (0 : Q) < 1 := by decide

theorem nonneg_of_mul_pos_left {a y : Q} (ha : 0 < a) (h : 0 ≤ a * y) : 0 ≤ y := by
  rw [← Q.mul_zero a] at h
  exact Q.le_of_mul_le_mul_left h ha

theorem add_sub_cancel_left (a b : Q) : a + (b - a) = b := by
  rw [Q.sub_eq_add_neg, Q.add_left_comm, Q.add_neg_cancel, Q.add_zero]

theorem mul_right_cancel {a b x : Q} (hx : x ≠ 0) (h : a * x = b * x) : a = b := by
  calc a = a * x * x⁻¹ := by rw [Q.mul_assoc, Q.mul_inv_cancel x hx, Q.mul_one]
    _ = b * x * x⁻¹ := by rw [h]
    _ = b := by rw [Q.mul_assoc, Q.mul_inv_cancel x hx, Q.mul_one]

/-! ## Naturals and powers inside `Q` -/

/-- The natural `n` as an element of `Q`, by counting up from `0`. -/
def natQ : Nat → Q
  | 0 => 0
  | n + 1 => natQ n + 1

theorem natQ_nonneg : ∀ n : Nat, 0 ≤ natQ n
  | 0 => le_refl 0
  | n + 1 => by
      show 0 ≤ natQ n + 1
      exact Q.add_nonneg (natQ_nonneg n) (by decide)

theorem natQ_pos : ∀ n : Nat, 0 < n → 0 < natQ n
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | n + 1, _ => by
      show 0 < natQ n + 1
      rw [Q.add_comm]
      exact pos_add_nonneg zero_lt_one (natQ_nonneg n)

theorem natQ_ne_zero {n : Nat} (hn : 0 < n) : natQ n ≠ 0 := by
  intro h
  have hp := natQ_pos n hn
  rw [h] at hp
  exact lt_irrefl 0 hp

/-- `x` to the natural power `n`. -/
def qpow (x : Q) : Nat → Q
  | 0 => 1
  | n + 1 => qpow x n * x

theorem qpow_pos {x : Q} (hx : 0 < x) : ∀ n : Nat, 0 < qpow x n
  | 0 => zero_lt_one
  | n + 1 => Q.mul_pos (qpow_pos hx n) hx

/-! ## Coefficient-list polynomials and the forward difference -/

/-- Coefficients over `Q`, lowest power first. -/
abbrev Poly := List Q

/-- Horner evaluation. -/
def eval : Poly → Q → Q
  | [], _ => 0
  | c :: p, x => c + x * eval p x

def padd : Poly → Poly → Poly
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: padd p q

def pneg (p : Poly) : Poly := p.map (fun c => -c)

def scale (a : Q) (p : Poly) : Poly := p.map (fun c => a * c)

/-- The product `(x + 1) * p`. -/
def mulX1 (p : Poly) : Poly := padd (0 :: p) p

/-- The polynomial `x ↦ p (x + 1)`. -/
def shift : Poly → Poly
  | [] => []
  | c :: p => padd [c] (mulX1 (shift p))

/-- The forward difference `x ↦ p (x + 1) - p x`. -/
def diff (p : Poly) : Poly := padd (shift p) (pneg p)

theorem eval_padd : ∀ (p q : Poly) (x : Q), eval (padd p q) x = eval p x + eval q x
  | [], q, x => (Q.zero_add _).symm
  | a :: p, [], x => (Q.add_zero _).symm
  | a :: p, b :: q, x => by
      show (a + b) + x * eval (padd p q) x = (a + x * eval p x) + (b + x * eval q x)
      rw [eval_padd p q x, Q.mul_add]
      rat_ring

theorem eval_pneg : ∀ (p : Poly) (x : Q), eval (pneg p) x = -(eval p x)
  | [], _ => Q.neg_zero.symm
  | c :: p, x => by
      show -c + x * eval (pneg p) x = -(c + x * eval p x)
      rw [eval_pneg p x, Q.mul_neg, Q.neg_add]

theorem eval_scale (a : Q) : ∀ (p : Poly) (x : Q), eval (scale a p) x = a * eval p x
  | [], _ => (Q.mul_zero a).symm
  | c :: p, x => by
      show a * c + x * eval (scale a p) x = a * (c + x * eval p x)
      rw [eval_scale a p x, Q.mul_add, Q.mul_left_comm]

theorem eval_cons_zero (p : Poly) (x : Q) : eval (0 :: p) x = x * eval p x := Q.zero_add _

theorem eval_single (c x : Q) : eval [c] x = c := by
  show c + x * 0 = c
  rw [Q.mul_zero, Q.add_zero]

theorem eval_mulX1 (p : Poly) (x : Q) : eval (mulX1 p) x = (x + 1) * eval p x := by
  show eval (padd (0 :: p) p) x = _
  rw [eval_padd, eval_cons_zero, Q.add_mul, Q.one_mul]

theorem eval_shift : ∀ (p : Poly) (x : Q), eval (shift p) x = eval p (x + 1)
  | [], _ => rfl
  | c :: p, x => by
      show eval (padd [c] (mulX1 (shift p))) x = c + (x + 1) * eval p (x + 1)
      rw [eval_padd, eval_mulX1, eval_shift p x, eval_single]

theorem eval_diff (p : Poly) (x : Q) : eval (diff p) x = eval p (x + 1) - eval p x := by
  show eval (padd (shift p) (pneg p)) x = _
  rw [eval_padd, eval_shift, eval_pneg, Q.sub_eq_add_neg]

/-! ## Constant coefficient lists -/

def tailZero : Poly → Bool
  | [] => true
  | c :: p => decide (c = 0) && tailZero p

theorem eval_tailZero : ∀ (p : Poly) (x : Q), tailZero p = true → eval p x = 0
  | [], _, _ => rfl
  | c :: p, x, h => by
      have hc : decide (c = 0) = true := (Bool.and_eq_true _ _ ▸ h).1
      have hp : tailZero p = true := (Bool.and_eq_true _ _ ▸ h).2
      show c + x * eval p x = 0
      rw [of_decide_eq_true hc, eval_tailZero p x hp, Q.mul_zero, Q.add_zero]

/-- Every coefficient past the first is zero. -/
def isConst : Poly → Bool
  | [] => true
  | _ :: p => tailZero p

theorem eval_const : ∀ (p : Poly) (x y : Q), isConst p = true → eval p x = eval p y
  | [], _, _, _ => rfl
  | c :: p, x, y, h => by
      show c + x * eval p x = c + y * eval p y
      rw [eval_tailZero p x h, eval_tailZero p y h, Q.mul_zero, Q.mul_zero]

/-! ## Bounds for every natural from a start -/

theorem nonneg_step {f : Nat → Q} {n0 : Nat} (h0 : 0 ≤ f n0)
    (hs : ∀ n, n0 ≤ n → 0 ≤ f (n + 1) - f n) : ∀ n, n0 ≤ n → 0 ≤ f n := by
  intro n hn
  induction n with
  | zero =>
      have e : n0 = 0 := by omega
      rw [← e]
      exact h0
  | succ n ih =>
      if h : n0 ≤ n then
        have hsum := Q.add_nonneg (ih h) (hs n h)
        rw [add_sub_cancel_left] at hsum
        exact hsum
      else
        have e : n0 = n + 1 := by omega
        rw [← e]
        exact h0

theorem pos_step {f : Nat → Q} {n0 : Nat} (h0 : 0 < f n0)
    (hs : ∀ n, n0 ≤ n → 0 ≤ f (n + 1) - f n) : ∀ n, n0 ≤ n → 0 < f n := by
  intro n hn
  induction n with
  | zero =>
      have e : n0 = 0 := by omega
      rw [← e]
      exact h0
  | succ n ih =>
      if h : n0 ≤ n then
        have hsum := pos_add_nonneg (ih h) (hs n h)
        rw [add_sub_cancel_left] at hsum
        exact hsum
      else
        have e : n0 = n + 1 := by omega
        rw [← e]
        exact h0

/-- `p` and its first `d` forward differences are nonnegative at `n0`. -/
def startsNonneg (n0 : Nat) : Nat → Poly → Bool
  | 0, p => decide (0 ≤ eval p (natQ n0))
  | d + 1, p => decide (0 ≤ eval p (natQ n0)) && startsNonneg n0 d (diff p)

/-- The `d`-th forward difference of `p` is a constant list. -/
def constAfter : Nat → Poly → Bool
  | 0, p => isConst p
  | d + 1, p => constAfter d (diff p)

theorem nonneg_from (n0 : Nat) : ∀ (d : Nat) (p : Poly), constAfter d p = true →
    startsNonneg n0 d p = true → ∀ n, n0 ≤ n → 0 ≤ eval p (natQ n)
  | 0, p, hc, hs, n, _ => by
      rw [eval_const p (natQ n) (natQ n0) hc]
      exact of_decide_eq_true hs
  | d + 1, p, hc, hs, n, hn => by
      have hs1 : decide (0 ≤ eval p (natQ n0)) = true := (Bool.and_eq_true _ _ ▸ hs).1
      have hs2 : startsNonneg n0 d (diff p) = true := (Bool.and_eq_true _ _ ▸ hs).2
      have ih := nonneg_from n0 d (diff p) hc hs2
      refine nonneg_step (f := fun m => eval p (natQ m)) (of_decide_eq_true hs1) (fun m hm => ?_) n hn
      have hm' := ih m hm
      rw [eval_diff] at hm'
      exact hm'

/-- Strict start: positive at `n0`, the differences of orders `1..d+1` nonnegative there. -/
def startsPositive (n0 d : Nat) (p : Poly) : Bool :=
  decide (0 < eval p (natQ n0)) && startsNonneg n0 d (diff p)

theorem pos_from (n0 d : Nat) (p : Poly) (hc : constAfter d (diff p) = true)
    (hs : startsPositive n0 d p = true) : ∀ n, n0 ≤ n → 0 < eval p (natQ n) := by
  have hs1 : decide (0 < eval p (natQ n0)) = true := (Bool.and_eq_true _ _ ▸ hs).1
  have hs2 : startsNonneg n0 d (diff p) = true := (Bool.and_eq_true _ _ ▸ hs).2
  have ih := nonneg_from n0 d (diff p) hc hs2
  refine pos_step (f := fun m => eval p (natQ m)) (of_decide_eq_true hs1) (fun m hm => ?_)
  have hm' := ih m hm
  rw [eval_diff] at hm'
  exact hm'

/-! ## Reciprocal substitution and the halving bound -/

theorem eval_append : ∀ (a b : Poly) (x : Q),
    eval (a ++ b) x = eval a x + qpow x a.length * eval b x
  | [], b, x => by
      show eval b x = 0 + 1 * eval b x
      rw [Q.zero_add, Q.one_mul]
  | c :: a, b, x => by
      show c + x * eval (a ++ b) x = (c + x * eval a x) + qpow x a.length * x * eval b x
      rw [eval_append a b x]
      rat_ring

theorem qpow_zero_mul_eval : ∀ q : Poly, qpow 0 q.length * eval q 0 = 0
  | [] => Q.mul_zero 1
  | _ :: _ => by
      show qpow 0 _ * 0 * _ = 0
      rw [Q.mul_zero, Q.zero_mul]

/-- Reversed coefficients, multiplied by `x`, against the value at `x⁻¹`, for every `x`
(at `x = 0` both sides vanish since `0⁻¹ = 0` in `Q`). -/
theorem eval_reverse_mul (x : Q) :
    ∀ p : Poly, eval p.reverse x * x = qpow x p.length * eval p x⁻¹
  | [] => by
      show 0 * x = 1 * 0
      rw [Q.zero_mul, Q.mul_zero]
  | c :: q => by
      rw [List.reverse_cons, eval_append, eval_single, List.length_reverse, Q.add_mul,
        eval_reverse_mul x q]
      show qpow x q.length * eval q x⁻¹ + qpow x q.length * c * x
          = qpow x q.length * x * (c + x⁻¹ * eval q x⁻¹)
      if hx : x = 0 then
        subst hx
        rw [Q.inv_zero, qpow_zero_mul_eval, Q.mul_zero, Q.mul_zero, Q.zero_mul, Q.add_zero]
      else
        have hxx : x * x⁻¹ = 1 := Q.mul_inv_cancel x hx
        calc qpow x q.length * eval q x⁻¹ + qpow x q.length * c * x
            = qpow x q.length * eval q x⁻¹ * (x * x⁻¹) + qpow x q.length * c * x := by
              rw [hxx, Q.mul_one]
          _ = qpow x q.length * x * (c + x⁻¹ * eval q x⁻¹) := by rat_ring

/-- At `x ≠ 0`, reading a nonempty coefficient list backwards is
`x ^ (length - 1)` times the value at `x⁻¹`. -/
theorem eval_reverse {x : Q} (hx : x ≠ 0) (c : Q) (q : Poly) :
    eval (c :: q).reverse x = qpow x q.length * eval (c :: q) x⁻¹ := by
  apply mul_right_cancel hx
  rw [eval_reverse_mul x (c :: q)]
  show qpow x q.length * x * eval (c :: q) x⁻¹ = qpow x q.length * eval (c :: q) x⁻¹ * x
  rw [Q.mul_assoc, Q.mul_assoc, Q.mul_comm x]

/-- The polynomial `c - g`. -/
def belowBy (c : Q) : Poly → Poly
  | [] => [c]
  | a :: p => (c - a) :: pneg p

/-- The polynomial `c + g`. -/
def aboveBy (c : Q) : Poly → Poly
  | [] => [c]
  | a :: p => (c + a) :: p

theorem eval_belowBy (c x : Q) : ∀ p : Poly, eval (belowBy c p) x = c - eval p x
  | [] => by
      show c + x * 0 = c - 0
      rw [Q.mul_zero, Q.add_zero, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
  | a :: p => by
      show (c - a) + x * eval (pneg p) x = c - (a + x * eval p x)
      rw [eval_pneg, Q.mul_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.add_assoc]

theorem eval_aboveBy (c x : Q) : ∀ p : Poly, eval (aboveBy c p) x = c + eval p x
  | [] => by
      show eval [c] x = c + 0
      rw [eval_single, Q.add_zero]
  | a :: p => Q.add_assoc c a _

/-- If the reversed lists of `c - g` and `c + g` pass the forward-difference check
from `2 ^ k0`, then `-c ≤ g (1 / 2 ^ k) ≤ c` (as two nonnegativities) for every `k ≥ k0`. -/
theorem halving_bound (g : Poly) (c : Q) (k0 d : Nat)
    (h1 : constAfter d (belowBy c g).reverse = true)
    (h2 : startsNonneg (2 ^ k0) d (belowBy c g).reverse = true)
    (h3 : constAfter d (aboveBy c g).reverse = true)
    (h4 : startsNonneg (2 ^ k0) d (aboveBy c g).reverse = true) :
    ∀ k, k0 ≤ k → 0 ≤ c - eval g (natQ (2 ^ k))⁻¹ ∧ 0 ≤ c + eval g (natQ (2 ^ k))⁻¹ := by
  intro k hk
  have hle : 2 ^ k0 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hxpos : 0 < natQ (2 ^ k) := natQ_pos _ (Nat.two_pow_pos k)
  have a1 := Q.mul_nonneg (nonneg_from (2 ^ k0) d _ h1 h2 (2 ^ k) hle) (le_of_lt hxpos)
  have a2 := Q.mul_nonneg (nonneg_from (2 ^ k0) d _ h3 h4 (2 ^ k) hle) (le_of_lt hxpos)
  rw [eval_reverse_mul, eval_belowBy] at a1
  rw [eval_reverse_mul, eval_aboveBy] at a2
  exact ⟨nonneg_of_mul_pos_left (qpow_pos hxpos _) a1, nonneg_of_mul_pos_left (qpow_pos hxpos _) a2⟩

/-! ## Rated limits: `L - C / n ≤ P(n) / D(n) ≤ L + C / n` for every `n ≥ n0` -/

/-- `L * n * D(n) + C * D(n) - n * P(n)`: nonnegative exactly when the upper bound holds
(for `n D(n) > 0`). -/
def rateUpper (P D : Poly) (L C : Q) : Poly :=
  padd (scale L (0 :: D)) (padd (scale C D) (pneg (0 :: P)))

/-- `n * P(n) - L * n * D(n) + C * D(n)`: nonnegative exactly when the lower bound holds
(for `n D(n) > 0`). -/
def rateLower (P D : Poly) (L C : Q) : Poly :=
  padd (0 :: P) (padd (pneg (scale L (0 :: D))) (scale C D))

theorem eval_rateUpper (P D : Poly) (L C x : Q) :
    eval (rateUpper P D L C) x = L * (x * eval D x) + (C * eval D x + -(x * eval P x)) := by
  simp only [rateUpper, eval_padd, eval_scale, eval_pneg, eval_cons_zero]

theorem eval_rateLower (P D : Poly) (L C x : Q) :
    eval (rateLower P D L C) x = x * eval P x + (-(L * (x * eval D x)) + C * eval D x) := by
  simp only [rateLower, eval_padd, eval_scale, eval_pneg, eval_cons_zero]

/-- The rated-limit certificate: a positive denominator from `n0 ≥ 1` and two
forward-difference checks at `n0` give the two-sided rate bound at every `n ≥ n0`. -/
theorem rated_limit (P D : Poly) (L C : Q) (n0 dD dU dW : Nat) (hn0 : 0 < n0)
    (hDc : constAfter dD (diff D) = true) (hDs : startsPositive n0 dD D = true)
    (hUc : constAfter dU (rateUpper P D L C) = true)
    (hUs : startsNonneg n0 dU (rateUpper P D L C) = true)
    (hWc : constAfter dW (rateLower P D L C) = true)
    (hWs : startsNonneg n0 dW (rateLower P D L C) = true) :
    ∀ n, n0 ≤ n →
      L - C / natQ n ≤ eval P (natQ n) / eval D (natQ n) ∧
      eval P (natQ n) / eval D (natQ n) ≤ L + C / natQ n := by
  intro n hn
  have hnpos : 0 < n := Nat.lt_of_lt_of_le hn0 hn
  have hx : 0 < natQ n := natQ_pos n hnpos
  have hxne : natQ n ≠ 0 := natQ_ne_zero hnpos
  have hD : 0 < eval D (natQ n) := pos_from n0 dD D hDc hDs n hn
  have hDne : eval D (natQ n) ≠ 0 := Q.ne_of_gt hD
  have hm : 0 < natQ n * eval D (natQ n) := Q.mul_pos hx hD
  have hU := nonneg_from n0 dU _ hUc hUs n hn
  have hW := nonneg_from n0 dW _ hWc hWs n hn
  rw [eval_rateUpper] at hU
  rw [eval_rateLower] at hW
  have e1 : C / natQ n * (natQ n * eval D (natQ n)) = C * eval D (natQ n) := by
    rw [← Q.mul_assoc, Q.div_mul_cancel hxne]
  have e2 : eval P (natQ n) / eval D (natQ n) * (natQ n * eval D (natQ n))
      = natQ n * eval P (natQ n) := by
    rw [Q.mul_left_comm, Q.div_mul_cancel hDne]
  constructor
  · apply Q.le_of_mul_le_mul_right _ hm
    rw [Q.le_iff_sub_nonneg, Q.sub_mul, e1, e2]
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
    exact hW
  · apply Q.le_of_mul_le_mul_right _ hm
    rw [Q.le_iff_sub_nonneg, Q.add_mul, e1, e2, Q.sub_eq_add_neg, Q.add_assoc]
    exact hU

/-! ## The instance `(n + 2) / (3 n) → 1 / 3` with `C = 2 / 3` -/

/-- Numerator `n + 2`. -/
def thirdNum : Poly := [2, 1]
/-- Denominator `3 n`. -/
def thirdDen : Poly := [0, 3]

theorem thirdNum_eval (x : Q) : eval thirdNum x = x + 2 := by
  show 2 + x * (1 + x * 0) = x + 2
  rw [Q.mul_zero, Q.add_zero, Q.mul_one, Q.add_comm]

theorem thirdDen_eval (x : Q) : eval thirdDen x = 3 * x := by
  show 0 + x * (3 + x * 0) = 3 * x
  rw [Q.mul_zero, Q.add_zero, Q.zero_add, Q.mul_comm]

/-- `|(n + 2) / (3 n) - 1 / 3| ≤ (2 / 3) / n` for every natural `n ≥ 1`, as two inequalities. -/
theorem third_rate : ∀ n, 1 ≤ n →
    1 / 3 - (2 / 3) / natQ n ≤ (natQ n + 2) / (3 * natQ n) ∧
    (natQ n + 2) / (3 * natQ n) ≤ 1 / 3 + (2 / 3) / natQ n := by
  intro n hn
  have h := rated_limit thirdNum thirdDen (1 / 3) (2 / 3) 1 0 0 1 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) n hn
  rw [thirdNum_eval, thirdDen_eval] at h
  exact h

/-- The constant `2 / 3` cannot be halved: at `n = 1` the upper bound with `C = 1 / 3` fails. -/
theorem third_rate_constant_sharp :
    ¬ ((natQ 1 + 2) / (3 * natQ 1) ≤ 1 / 3 + (1 / 3) / natQ 1) := by decide

/-- At `n = 0` (where `0⁻¹ = 0` in `Q`) the bound fails, so the range starts at `1`. -/
theorem third_rate_fails_at_zero :
    ¬ (1 / 3 - (2 / 3) / natQ 0 ≤ (natQ 0 + 2) / (3 * natQ 0)) := by decide

/-- `2 / 3` is the least constant: any `C` with the upper bound at every `n ≥ 1` has
`2 / 3 ≤ C` (already forced at `n = 1`). -/
theorem third_rate_constant_least (C : Q)
    (h : ∀ n, 1 ≤ n → (natQ n + 2) / (3 * natQ n) ≤ 1 / 3 + C / natQ n) : 2 / 3 ≤ C := by
  have h1 := h 1 (Nat.le_refl 1)
  have e1 : (natQ 1 + 2) / (3 * natQ 1) = 1 := by decide
  have e2 : C / natQ 1 = C := by
    show C / (0 + 1) = C
    rw [Q.zero_add, Q.div_one]
  rw [e1, e2, Q.le_iff_sub_nonneg] at h1
  rw [Q.le_iff_sub_nonneg]
  have e3 : C - 2 / 3 = 1 / 3 + C - 1 := by
    have e4 : (2 / 3 : Q) = 1 - 1 / 3 := by decide
    rw [e4]
    rat_ring
  rw [e3]
  exact h1

/-! ## Countermodels for the hypotheses -/

/-- `nonneg_from` needs the constant-difference check: `1 - n` starts nonnegative at `0`
but is negative at `2`. -/
theorem nonneg_from_needs_const :
    startsNonneg 0 0 [1, -1] = true ∧ constAfter 0 [1, -1] = false ∧
      ¬ (0 ≤ eval [1, -1] (natQ 2)) := ⟨by decide, by decide, by decide⟩

/-- `nonneg_from` needs the start check: the constant `-1`. -/
theorem nonneg_from_needs_start :
    constAfter 0 [-1] = true ∧ startsNonneg 0 0 [-1] = false ∧
      ¬ (0 ≤ eval [-1] (natQ 0)) := ⟨by decide, by decide, by decide⟩

/-- `pos_from` needs a strictly positive start: the zero constant passes every
nonnegativity check. -/
theorem pos_from_needs_strict_start :
    constAfter 0 (diff [0]) = true ∧ startsNonneg 0 1 [0] = true ∧
      startsPositive 0 0 [0] = false ∧ ¬ (0 < eval [0] (natQ 0)) :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- `rated_limit` needs `n0 ≥ 1`: for `(n + 2) / (n + 1)`, `L = 1`, `C = 1`, every check
passes from `0`, yet the upper bound fails at `n = 0`. -/
theorem rated_limit_needs_positive_start :
    constAfter 0 (diff [1, 1]) = true ∧ startsPositive 0 0 [1, 1] = true ∧
      constAfter 0 (rateUpper [2, 1] [1, 1] 1 1) = true ∧
      startsNonneg 0 0 (rateUpper [2, 1] [1, 1] 1 1) = true ∧
      constAfter 1 (rateLower [2, 1] [1, 1] 1 1) = true ∧
      startsNonneg 0 1 (rateLower [2, 1] [1, 1] 1 1) = true ∧
      ¬ (eval [2, 1] (natQ 0) / eval [1, 1] (natQ 0) ≤ 1 + 1 / natQ 0) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- `rated_limit` needs a positive denominator: with `D = -1`, `P = 0`, `L = 0`, `C = -1`
both rate polynomials pass from `1`, yet the lower bound fails at `n = 1`. -/
theorem rated_limit_needs_positive_den :
    constAfter 0 (diff [-1]) = true ∧ startsPositive 1 0 [-1] = false ∧
      constAfter 0 (rateUpper [0] [-1] 0 (-1)) = true ∧
      startsNonneg 1 0 (rateUpper [0] [-1] 0 (-1)) = true ∧
      constAfter 0 (rateLower [0] [-1] 0 (-1)) = true ∧
      startsNonneg 1 0 (rateLower [0] [-1] 0 (-1)) = true ∧
      ¬ (0 - (-1) / natQ 1 ≤ eval [0] (natQ 1) / eval [-1] (natQ 1)) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- `eval_reverse` needs `x ≠ 0`: at `x = 0` the reversed list `[2, 1]` reads `2`, the
right side `0`. -/
theorem eval_reverse_needs_nonzero :
    ¬ (eval [1, 2].reverse 0 = qpow 0 1 * eval [1, 2] 0⁻¹) := by decide

/-! ## A halving instance: `|g (1 / 2 ^ k)| ≤ 1 / 2` for `g x = x` and every `k ≥ 1` -/

theorem halving_identity : ∀ k, 1 ≤ k →
    0 ≤ 1 / 2 - eval [0, 1] (natQ (2 ^ k))⁻¹ ∧ 0 ≤ 1 / 2 + eval [0, 1] (natQ (2 ^ k))⁻¹ :=
  halving_bound [0, 1] (1 / 2) 1 1 (by decide) (by decide) (by decide) (by decide)

/-- From `k0 = 0` the check fails, and so does the bound at `k = 0`. -/
theorem halving_identity_fails_at_zero :
    startsNonneg (2 ^ 0) 1 (belowBy (1 / 2) [0, 1]).reverse = false ∧
      ¬ (0 ≤ 1 / 2 - eval [0, 1] (natQ (2 ^ 0))⁻¹) := ⟨by decide, by decide⟩

end WitnessedDifference.ForwardDifferenceCertificates
