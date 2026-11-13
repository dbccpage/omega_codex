import WitnessedDifference.PathSum

/-!
The sum over one middle configuration for the quadratic cost (DER-345).

General form: if `n` units make a turn and some integer `v` has `n` dividing
`2 a (2 v - 1)`, the sum over the middle configuration is the phase of
`a (2 v^2 - 2 v + 1) (x2 - x0)^2` times a sum that does not depend on the ends. Two
cases follow. For an odd number `2h + 1` of units, `v = h + 1` is the inverse of 2 and the
factor in front is the phase of `a (h + 1) (x2 - x0)^2`. For two units, `v = 0` and the
factor is the phase of the direct step. With four units and `a = 1` no such `v` exists,
and the statement fails: the size of the middle sum depends on the ends.

Supplied, not derived: the quadratic cost, the carrier in which amplitudes add (OWE-118)
and, in the general statements, an element `z` with `pow z n = one`. The carriers of the
two fixtures (three and four units) are built here as pairs of integers. No statement
says that a path is stationary, and nothing is said about a limit.
-/

-- One rewriting set is used for both components of a pair and for several identities;
-- some of its lemmas go unused in some of them.
set_option linter.unusedSimpArgs false

namespace WitnessedDifference.QuadraticPathSum

open WitnessedDifference WitnessedDifference.PathAction WitnessedDifference.PathSum

universe g

variable {A : Type g}

/-! ### A phase with an integer exponent, read modulo the turn -/

/-- `z` to the integer `k`, read modulo `n`. Meant for `pow z n = one`. -/
def iph (C : PhaseCarrier A) (z : A) (n : Nat) (k : Int) : A :=
  C.pow z (k % (n : Int)).toNat

theorem iph_add_turns (C : PhaseCarrier A) (z : A) (n : Nat) (k t : Int) :
    iph C z n (k + (n : Int) * t) = iph C z n k := by
  unfold iph
  rw [Int.add_mul_emod_self_left]

theorem iph_add (C : PhaseCarrier A) (z : A) (n : Nat) (pos : 0 < n)
    (turn : C.pow z n = C.one) (j k : Int) :
    iph C z n (j + k) = C.mul (iph C z n j) (iph C z n k) := by
  unfold iph
  have nz : (n : Int) ≠ 0 := by omega
  have hj : 0 ≤ j % (n : Int) := Int.emod_nonneg j nz
  have hk : 0 ≤ k % (n : Int) := Int.emod_nonneg k nz
  have ej : ((j % (n : Int)).toNat : Int) = j % (n : Int) := Int.toNat_of_nonneg hj
  have ek : ((k % (n : Int)).toNat : Int) = k % (n : Int) := Int.toNat_of_nonneg hk
  rw [← C.pow_add, C.pow_mod z n turn ((j % (n : Int)).toNat + (k % (n : Int)).toNat)]
  congr 1
  apply Int.ofNat.inj
  show (((j + k) % (n : Int)).toNat : Int) =
    ((((j % (n : Int)).toNat + (k % (n : Int)).toNat) % n : Nat) : Int)
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ nz), Int.natCast_emod, Int.natCast_add, ej, ek,
    ← Int.add_emod]

/-! ### A sum over all residues does not change under a shift -/

variable (C : AmpCarrier A)

theorem sum_congr_mem {X : Type _} (xs : List X) (f h : X → A) (e : ∀ x, x ∈ xs → f x = h x) :
    sum C xs f = sum C xs h := by
  induction xs with
  | nil => rfl
  | cons x r ih =>
      simp only [sum]
      rw [ih (fun y hy => e y (List.mem_cons_of_mem x hy)), e x List.mem_cons_self]

theorem sum_shift_one (n : Nat) (f : Nat → A) :
    sum C (List.range (n + 1)) (fun x => f ((x + 1) % (n + 1))) =
      sum C (List.range (n + 1)) f := by
  have l : sum C (List.range (n + 1)) (fun x => f ((x + 1) % (n + 1))) =
      C.add (sum C (List.range n) (fun x => f (x + 1))) (f 0) := by
    rw [List.range_succ, sum_append]
    simp only [sum]
    rw [Nat.mod_self, C.add_comm (f 0) C.zero, C.zero_add]
    congr 1
    apply sum_congr_mem
    intro x hx
    have : x < n := List.mem_range.mp hx
    rw [Nat.mod_eq_of_lt (by omega)]
  have r : sum C (List.range (n + 1)) f =
      C.add (f 0) (sum C (List.range n) (fun x => f (x + 1))) := by
    rw [List.range_succ_eq_map]
    simp only [sum]
    rw [sum_map]
  rw [l, r, C.add_comm]

/-- For `g` of period `n`, the sum of `g (x + c)` over `x < n` is the sum of `g x`. -/
theorem sum_shift (n : Nat) (g : Int → A) (per : ∀ y, g (y + (n : Int)) = g y) (c : Nat) :
    sum C (List.range n) (fun x => g ((x : Int) + (c : Int))) =
      sum C (List.range n) (fun x => g (x : Int)) := by
  induction c with
  | zero => apply sum_congr; intro x; rw [Int.natCast_zero, Int.add_zero]
  | succ c ih =>
      rw [← ih]
      cases n with
      | zero => rfl
      | succ m =>
          rw [← sum_shift_one C m (fun x => g ((x : Int) + (c : Int)))]
          apply sum_congr_mem
          intro x hx
          have hx' : x < m + 1 := List.mem_range.mp hx
          by_cases last : x = m
          · subst last
            rw [Nat.mod_self, ← per ((0 : Nat) + (c : Int))]
            congr 1
            omega
          · rw [Nat.mod_eq_of_lt (by omega)]
            congr 1
            omega

theorem sum_shift_int (n : Nat) (pos : 0 < n) (g : Int → A)
    (per : ∀ y, g (y + (n : Int)) = g y) (c : Int) :
    sum C (List.range n) (fun x => g ((x : Int) + c)) =
      sum C (List.range n) (fun x => g (x : Int)) := by
  have nz : (n : Int) ≠ 0 := by omega
  have many : ∀ (t : Nat) (y : Int), g (y + (n : Int) * (t : Int)) = g y := by
    intro t
    induction t with
    | zero => intro y; rw [Int.natCast_zero, Int.mul_zero, Int.add_zero]
    | succ t ih =>
        intro y
        have e : y + (n : Int) * ((t + 1 : Nat) : Int) = (y + (n : Int) * (t : Int)) + (n : Int) := by
          rw [Int.natCast_succ, Int.mul_add, Int.mul_one, Int.add_assoc]
        rw [e, per, ih]
  have manyInt : ∀ (t y : Int), g (y + (n : Int) * t) = g y := by
    intro t y
    cases t with
    | ofNat t => exact many t y
    | negSucc t =>
        have h := many (t + 1) (y + (n : Int) * Int.negSucc t)
        rw [← h]
        congr 1
        rw [Int.add_assoc, ← Int.mul_add]
        have z : Int.negSucc t + ((t + 1 : Nat) : Int) = 0 := by omega
        rw [z, Int.mul_zero, Int.add_zero]
  rw [← sum_shift C n g per (c % (n : Int)).toNat]
  apply sum_congr
  intro x
  rw [Int.toNat_of_nonneg (Int.emod_nonneg c nz)]
  have e : (x : Int) + c = ((x : Int) + c % (n : Int)) + (n : Int) * (c / (n : Int)) := by
    have := Int.emod_add_mul_ediv c (n : Int)
    omega
  rw [e, manyInt]

/-! ### The quadratic cost -/

theorem quad_algebra (a y x0 x2 v : Int) :
    a * (((y + (x0 + v * (x2 - x0))) - x0) * ((y + (x0 + v * (x2 - x0))) - x0)
        + (x2 - (y + (x0 + v * (x2 - x0)))) * (x2 - (y + (x0 + v * (x2 - x0)))))
      = (a * ((v * v + v * v - (v + v) + 1) * ((x2 - x0) * (x2 - x0))) + a * (y * y + y * y))
        + (a * ((v + v - 1) + (v + v - 1))) * (y * (x2 - x0)) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem square_period (a y n : Int) :
    a * ((y + n) * (y + n) + (y + n) * (y + n)) =
      a * (y * y + y * y) + n * (a * (y + y + n) + a * (y + y + n)) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

/-- The quadratic law in its general form. Let `n` units make a turn and let `v` be an
integer with `n` dividing `2 a (2 v - 1)` (written `a ((2v - 1) + (2v - 1)) = n t`).
Then the sum over the middle configuration `x` of the phase of
`a ((x - x0)^2 + (x2 - x)^2)` is the phase of `a (2 v^2 - 2 v + 1) (x2 - x0)^2` times a
sum that does not depend on the ends. -/
theorem quadratic_middle_sum_general (z : A) (n : Nat) (pos : 0 < n)
    (turn : C.pow z n = C.one) (a x0 x2 v t : Int)
    (hv : a * ((v + v - 1) + (v + v - 1)) = (n : Int) * t) :
    sum C (List.range n) (fun x =>
        iph C.toPhaseCarrier z n
          (a * (((x : Int) - x0) * ((x : Int) - x0) + (x2 - (x : Int)) * (x2 - (x : Int))))) =
      C.mul (iph C.toPhaseCarrier z n
          (a * ((v * v + v * v - (v + v) + 1) * ((x2 - x0) * (x2 - x0)))))
        (sum C (List.range n) (fun y =>
          iph C.toPhaseCarrier z n (a * ((y : Int) * (y : Int) + (y : Int) * (y : Int))))) := by
  let m : Int := x0 + v * (x2 - x0)
  let G : Int → A := fun y =>
    iph C.toPhaseCarrier z n
      (a * (((y + m) - x0) * ((y + m) - x0) + (x2 - (y + m)) * (x2 - (y + m))))
  have Gform : ∀ y, G y =
      C.mul (iph C.toPhaseCarrier z n
          (a * ((v * v + v * v - (v + v) + 1) * ((x2 - x0) * (x2 - x0)))))
        (iph C.toPhaseCarrier z n (a * (y * y + y * y))) := by
    intro y
    show iph C.toPhaseCarrier z n _ = _
    rw [quad_algebra a y x0 x2 v, hv, Int.mul_assoc, iph_add_turns,
      iph_add C.toPhaseCarrier z n pos turn]
  have Gper : ∀ y, G (y + (n : Int)) = G y := by
    intro y
    rw [Gform, Gform, square_period, iph_add_turns]
  have start : sum C (List.range n) (fun x =>
        iph C.toPhaseCarrier z n
          (a * (((x : Int) - x0) * ((x : Int) - x0) + (x2 - (x : Int)) * (x2 - (x : Int))))) =
      sum C (List.range n) (fun x => G ((x : Int) + (-m))) := by
    apply sum_congr
    intro x
    show _ = iph C.toPhaseCarrier z n _
    have e : (x : Int) + (-m) + m = (x : Int) := by omega
    rw [e]
  rw [start, sum_shift_int C n pos G Gper (-m), mul_sum]
  apply sum_congr
  intro y
  exact Gform (y : Int)

theorem odd_constant (a h d : Int) :
    a * (((h + 1) * (h + 1) + (h + 1) * (h + 1) - ((h + 1) + (h + 1)) + 1) * (d * d)) =
      a * ((h + 1) * (d * d)) + (h + h + 1) * (a * (h * (d * d))) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

/-- An odd number `2h + 1` of units to the turn: the factor in front is the phase of
`a (h + 1) (x2 - x0)^2`, and `h + 1` is the inverse of 2 modulo `2h + 1`. -/
theorem quadratic_middle_sum (z : A) (h : Nat)
    (turn : C.pow z (h + h + 1) = C.one) (a x0 x2 : Int) :
    sum C (List.range (h + h + 1)) (fun x =>
        iph C.toPhaseCarrier z (h + h + 1)
          (a * (((x : Int) - x0) * ((x : Int) - x0) + (x2 - (x : Int)) * (x2 - (x : Int))))) =
      C.mul (iph C.toPhaseCarrier z (h + h + 1) (a * (((h : Int) + 1) * ((x2 - x0) * (x2 - x0)))))
        (sum C (List.range (h + h + 1)) (fun y =>
          iph C.toPhaseCarrier z (h + h + 1) (a * ((y : Int) * (y : Int) + (y : Int) * (y : Int))))) := by
  have cast : ((h + h + 1 : Nat) : Int) = (h : Int) + (h : Int) + 1 := by omega
  have hv : a * ((((h : Int) + 1) + ((h : Int) + 1) - 1) + (((h : Int) + 1) + ((h : Int) + 1) - 1)) =
      ((h + h + 1 : Nat) : Int) * (a + a) := by
    rw [cast]
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_one, Int.one_mul, Int.mul_comm]
    omega
  have g := quadratic_middle_sum_general C z (h + h + 1) (by omega) turn a x0 x2
    ((h : Int) + 1) (a + a) hv
  rw [odd_constant a (h : Int) (x2 - x0), ← cast, iph_add_turns] at g
  exact g

/-- Two units to the turn (the sign): the factor in front is the phase of `a (x2 - x0)^2`,
the phase of the direct step. No inverse of 2 is used. -/
theorem two_units_middle_sum (z : A) (turn : C.pow z 2 = C.one) (a x0 x2 : Int) :
    sum C (List.range 2) (fun x =>
        iph C.toPhaseCarrier z 2
          (a * (((x : Int) - x0) * ((x : Int) - x0) + (x2 - (x : Int)) * (x2 - (x : Int))))) =
      C.mul (iph C.toPhaseCarrier z 2 (a * ((x2 - x0) * (x2 - x0))))
        (sum C (List.range 2) (fun y =>
          iph C.toPhaseCarrier z 2 (a * ((y : Int) * (y : Int) + (y : Int) * (y : Int))))) := by
  have hv : a * (((0 : Int) + 0 - 1) + ((0 : Int) + 0 - 1)) = ((2 : Nat) : Int) * (-a) := by
    simp only [Int.mul_add, Int.mul_sub, Int.mul_one, Int.mul_zero, Int.mul_neg,
      Int.zero_add, Int.zero_sub]
    omega
  have g := quadratic_middle_sum_general C z 2 (by omega) turn a x0 x2 0 (-a) hv
  have e : a * (((0 : Int) * 0 + 0 * 0 - (0 + 0) + 1) * ((x2 - x0) * (x2 - x0))) =
      a * ((x2 - x0) * (x2 - x0)) := by simp
  rw [e] at g
  exact g

/-! ### Countermodel: four units to the turn, over the Gaussian integers -/

/-- The Gaussian integers `(re, im)`. -/
def gauss : AmpCarrier (Int × Int) where
  one := (1, 0)
  mul := fun p q => (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)
  mul_assoc := by
    intro a b c
    apply Prod.ext <;>
    · simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
        Int.mul_comm, Int.mul_left_comm]
      omega
  one_mul := by intro a; apply Prod.ext <;> simp
  mul_one := by intro a; apply Prod.ext <;> simp
  zero := (0, 0)
  add := fun p q => (p.1 + q.1, p.2 + q.2)
  add_assoc := by intro a b c; apply Prod.ext <;> simp [Int.add_assoc]
  add_comm := by intro a b; apply Prod.ext <;> simp [Int.add_comm]
  zero_add := by intro a; apply Prod.ext <;> simp
  mul_add := by
    intro a b c
    apply Prod.ext <;>
    · simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
      omega
  add_mul := by
    intro a b c
    apply Prod.ext <;>
    · simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
      omega
  mul_zero := by intro a; apply Prod.ext <;> simp
  zero_mul := by intro a; apply Prod.ext <;> simp

/-- `i`. -/
def gi : Int × Int := (0, 1)

theorem gi_turn : gauss.pow gi 4 = gauss.one := by decide

/-- With four units and `a = 1` the hypothesis of the general law has no solution. -/
theorem four_units_no_shift :
    ¬ ∃ v t : Int, 1 * ((v + v - 1) + (v + v - 1)) = ((4 : Nat) : Int) * t := by
  intro ⟨v, t, e⟩
  omega

/-- With four units to the turn the middle sum depends on the ends in size: it is zero
when the ends differ by an even number and `4 i` when they differ by an odd number. -/
theorem four_units_middle_sum :
    (∀ x2 ∈ [0, 2], sum gauss (List.range 4) (fun x => gauss.pow gi (sq x 0 + sq x2 x)) = (0, 0)) ∧
    (∀ x2 ∈ [1, 3], sum gauss (List.range 4) (fun x => gauss.pow gi (sq x 0 + sq x2 x)) = (0, 4)) := by
  decide

/-! ### The law is not empty: three units to the turn, over the Eisenstein integers -/

/-- The Eisenstein integers `p + q w` with `w * w = -1 - w`, as pairs `(p, q)`. -/
def eisenstein : AmpCarrier (Int × Int) where
  one := (1, 0)
  mul := fun p q => (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1 - p.2 * q.2)
  mul_assoc := by
    intro a b c
    apply Prod.ext <;>
    · simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
        Int.mul_comm, Int.mul_left_comm]
      omega
  one_mul := by intro a; apply Prod.ext <;> simp
  mul_one := by intro a; apply Prod.ext <;> simp
  zero := (0, 0)
  add := fun p q => (p.1 + q.1, p.2 + q.2)
  add_assoc := by intro a b c; apply Prod.ext <;> simp [Int.add_assoc]
  add_comm := by intro a b; apply Prod.ext <;> simp [Int.add_comm]
  zero_add := by intro a; apply Prod.ext <;> simp
  mul_add := by
    intro a b c
    apply Prod.ext <;>
    · simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
      omega
  add_mul := by
    intro a b c
    apply Prod.ext <;>
    · simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
      omega
  mul_zero := by intro a; apply Prod.ext <;> simp
  zero_mul := by intro a; apply Prod.ext <;> simp

/-- `w`, a cube root of one. -/
def ew : Int × Int := (0, 1)

theorem ew_turn : eisenstein.pow ew (1 + 1 + 1) = eisenstein.one := by decide

/-- The factor that does not depend on the ends, at three units and `a = 1`: it is
`-1 - 2 w`, which is not zero (its norm is 3). -/
theorem three_units_factor :
    sum eisenstein (List.range 3) (fun y =>
      iph eisenstein.toPhaseCarrier ew 3 (1 * ((y : Int) * (y : Int) + (y : Int) * (y : Int)))) =
      (-1, -2) := by decide

/-- The quadratic law at three units to the turn, for all ends. -/
theorem three_units_middle_sum (x0 x2 : Int) :
    sum eisenstein (List.range 3) (fun x =>
        iph eisenstein.toPhaseCarrier ew 3
          (1 * (((x : Int) - x0) * ((x : Int) - x0) + (x2 - (x : Int)) * (x2 - (x : Int))))) =
      eisenstein.mul
        (iph eisenstein.toPhaseCarrier ew 3 (1 * ((((1 : Nat) : Int) + 1) * ((x2 - x0) * (x2 - x0)))))
        (-1, -2) := by
  have h := quadratic_middle_sum eisenstein ew 1 ew_turn 1 x0 x2
  rw [three_units_factor] at h
  exact h

end WitnessedDifference.QuadraticPathSum
