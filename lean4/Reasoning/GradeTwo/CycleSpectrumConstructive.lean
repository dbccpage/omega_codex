import Reasoning.GradeTwo.CycleSpectrumExact

namespace Reasoning.GradeTwo.CycleSpectrumConstructive

open Lean.Grind CycleSpectrum CycleSpectrumExact
open WitnessedDifference.DiscreteSchrodingerRefinement
open WitnessedDifference.FiniteHermitianization

section Algebra
variable {R : Type} [CommRing R]

-- Move every subtraction to the two sides of an additive cancellation.
-- The resulting certificate uses distributivity and commutative reassociation.
private def atom (a : R) : R × R := (a, 0)
private def plus (a b : R × R) : R × R := (a.1 + b.1, a.2 + b.2)
private def minus (a b : R × R) : R × R := (a.1 + b.2, a.2 + b.1)
private def times (a b : R × R) : R × R :=
  (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private def value (a : R × R) : R := a.1 - a.2

local macro "expand_ring" : tactic => `(tactic| simp only [Ring.sub_eq_add_neg,
  AddCommGroup.neg_add, AddCommGroup.neg_neg, Semiring.left_distrib, Semiring.right_distrib,
  Ring.mul_neg, Ring.neg_mul, Semiring.mul_assoc, CommRing.mul_comm, CommSemiring.mul_left_comm,
  Semiring.add_assoc, Semiring.add_comm, AddCommMonoid.add_left_comm])

private theorem atom_value (a : R) : value (atom a) = a := by
  simp only [value, atom, Ring.sub_eq_add_neg,
    AddCommGroup.neg_zero, AddCommMonoid.add_zero]

private theorem plus_value (a b : R × R) : value (plus a b) = value a + value b := by
  simp only [value, plus]
  expand_ring

private theorem minus_value (a b : R × R) : value (minus a b) = value a - value b := by
  simp only [value, minus]
  expand_ring

private theorem times_value (a b : R × R) : value (times a b) = value a * value b := by
  simp only [value, times]
  expand_ring

private theorem certify (a b : R × R) (h : a.1 + b.2 = b.1 + a.2) : value a = value b := by
  apply (AddCommGroup.add_left_inj (a.2 + b.2)).mp
  calc
    _ = a.1 + b.2 := by simp only [value, ← Semiring.add_assoc, AddCommGroup.sub_add_cancel]
    _ = b.1 + a.2 := h
    _ = _ := by
      rw [Semiring.add_comm a.2 b.2]
      simp only [value, ← Semiring.add_assoc, AddCommGroup.sub_add_cancel]

local syntax "balance% " term:max : term
local macro_rules
  | `(balance% ($a + $b)) => `(plus (balance% ($a)) (balance% ($b)))
  | `(balance% ($a - $b)) => `(minus (balance% ($a)) (balance% ($b)))
  | `(balance% ($a * $b)) => `(times (balance% ($a)) (balance% ($b)))
  | `(balance% ($a ^ 2)) => `(times (balance% ($a)) (balance% ($a)))
  | `(balance% (-$a)) => `(minus (atom 0) (balance% ($a)))
  | `(balance% ($a)) => `(balance% $a)
  | `(balance% $a) => `(atom $a)

private theorem two_sum : (2 : R) = 1 + 1 := Semiring.ofNat_succ 1
private theorem three_sum : (3 : R) = 2 + 1 := Semiring.ofNat_succ 2
private theorem four_sum : (4 : R) = 3 + 1 := Semiring.ofNat_succ 3
private theorem five_sum : (5 : R) = 4 + 1 := Semiring.ofNat_succ 4

local instance : Std.Associative (fun a b : R => a + b) := ⟨Semiring.add_assoc⟩
local instance : Std.Commutative (fun a b : R => a + b) := ⟨Semiring.add_comm⟩

local macro "balance_ring " a:term:max " = " b:term:max : tactic =>
  `(tactic| (
    have cert : value (balance% $a) = value (balance% $b) := by
      apply certify
      simp only [plus, minus, times, atom, Prod.fst, Prod.snd, five_sum, four_sum, three_sum, two_sum,
        Semiring.left_distrib, Semiring.right_distrib, Semiring.zero_mul, Semiring.mul_zero,
        Semiring.one_mul, Semiring.mul_one, AddCommMonoid.add_zero, AddCommMonoid.zero_add,
        Semiring.mul_assoc, CommRing.mul_comm, CommSemiring.mul_left_comm] <;>
      (ac_nf0 <;> simp only [Semiring.add_assoc, Semiring.add_comm, AddCommMonoid.add_left_comm])
    simpa only [plus_value, minus_value, times_value, atom_value, Semiring.pow_two,
      Ring.sub_eq_add_neg, AddCommMonoid.zero_add] using cert))

private theorem split_energy (t ab bc dc ad aa bb cc dd : R) :
    ab+bc+dc+ad+4*(aa+bb)-(5-t)*(aa+bb+cc+dd) =
      (ab+dc)+(ad+(t-1)*aa+(t-5)*dd)+(bc+(t-1)*bb+(t-5)*cc) := by
  balance_ring (ab+bc+dc+ad+4*(aa+bb)-(5-t)*(aa+bb+cc+dd)) =
    ((ab+dc)+(ad+(t-1)*aa+(t-5)*dd)+(bc+(t-1)*bb+(t-5)*cc))

private theorem pair_energy (t x y : R) :
    t*((x-y)^2+(t-1)*x^2+(t-5)*y^2) = (t*x-y)^2+(t^2-4*t-1)*y^2 := by
  balance_ring (t*((x-y)^2+(t-1)*x^2+(t-5)*y^2)) = ((t*x-y)^2+(t^2-4*t-1)*y^2)

private theorem swap_square (a b : R) : (a-b)^2 = (b-a)^2 := by
  balance_ring ((a-b)^2) = ((b-a)^2)

private theorem pair_squares (t a b c d : R) :
    (t*(a+b)-(d+c))^2+(t*(a-b)-(d-c))^2 = 2*((t*a-d)^2+(t*b-c)^2) := by
  have plus : t*(a+b)-(d+c) = (t*a-d)+(t*b-c) := by
    balance_ring (t*(a+b)-(d+c)) = ((t*a-d)+(t*b-c))
  have minus : t*(a-b)-(d-c) = (t*a-d)-(t*b-c) := by
    balance_ring (t*(a-b)-(d-c)) = ((t*a-d)-(t*b-c))
  rw [plus, minus]
  generalize t*a-d = x, t*b-c = y
  balance_ring ((x+y)^2+(x-y)^2) = (2*(x^2+y^2))

private theorem collect_pairs (t u v w x y q : R) :
    (2*t)*u+2*(v+q*x)+2*(w+q*y) = 2*(v+w)+(2*t)*u+(2*q)*(y+x) := by
  balance_ring ((2*t)*u+2*(v+q*x)+2*(w+q*y)) = (2*(v+w)+(2*t)*u+(2*q)*(y+x))

private theorem apply_split (t u v w : R) :
    (2*t)*(u+v+w) = (2*t)*u+2*(t*v)+2*(t*w) := by
  balance_ring ((2*t)*(u+v+w)) = ((2*t)*u+2*(t*v)+2*(t*w))

private theorem scale_identity (t a b c d : R) :
    (2*t) * (concentratedEnergy a b c d - (5-t) * normSq a b c d) =
      (t*(a+b)-(d+c))^2 + (t*(a-b)-(d-c))^2 + (2*t)*((a-b)^2+(d-c)^2) +
        (2*(t^2-4*t-1))*(c^2+d^2) := by
  unfold concentratedEnergy laplaceCycle normSq
  rw [swap_square c d, swap_square d a, split_energy, apply_split, pair_energy t a d,
    pair_energy t b c, collect_pairs, pair_squares]

private theorem scale_root (r : R) (hr : r^2 = 5) : (2+r)^2-4*(2+r)-1 = 0 := by
  calc
    _ = r^2 - 5 := by balance_ring ((2+r)^2-4*(2+r)-1) = (r^2-5)
    _ = 0 := by rw [hr, AddCommGroup.sub_self]

private theorem scale_complement (r : R) : 5 - (2+r) = 3-r := by
  balance_ring (5-(2+r)) = (3-r)

private theorem triangle_energy_identity (a b c : R) :
    a^2+b^2+c^2-3 = (a-1)^2+(b-1)^2+(c-1)^2 + 2*(a+b+c-3) := by
  balance_ring (a^2+b^2+c^2-3) = ((a-1)^2+(b-1)^2+(c-1)^2+2*(a+b+c-3))

theorem triangle_gap (x y z : R) (h : x+y+z = 0) :
    (x-y)^2+(y-z)^2+(z-x)^2 = 3*(x^2+y^2+z^2) := by
  calc
    _ = 3*(x^2+y^2+z^2)-(x+y+z)^2 := by
      balance_ring ((x-y)^2+(y-z)^2+(z-x)^2) = (3*(x^2+y^2+z^2)-(x+y+z)^2)
    _ = _ := by simp only [h, Semiring.pow_two, Semiring.zero_mul, Ring.sub_eq_add_neg,
      AddCommGroup.neg_zero, AddCommMonoid.add_zero]

theorem named_cycle_residuals :
    ((1 : R) - (-3 - 0), (1 : R) - (-2 - -3), (1 : R) - (-1 - -2), (1 : R) - (0 - -1)) =
      (4, 0, 0, 0) ∧
    ((3 : R) - (2 - 0), (0 : R) - (1 - 2), (0 : R) - (0 - 1)) = (1, 1, 1) := by
  refine ⟨Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · balance_ring ((1 : R)-(-3-0)) = 4
  · balance_ring ((1 : R)-(-2 - -3)) = 0
  · balance_ring ((1 : R)-(-1 - -2)) = 0
  · balance_ring ((1 : R)-(0 - -1)) = 0
  · balance_ring ((3 : R)-(2-0)) = 1
  · balance_ring ((0 : R)-(1-2)) = 1
  · balance_ring ((0 : R)-(0-1)) = 1

theorem c4_residual_circulation (a b c d : R) :
    (1-(b-a))+(1-(c-b))+(1-(d-c))+(1-(a-d)) = 4 := by
  balance_ring (((1 : R)-(b-a))+(1-(c-b))+(1-(d-c))+(1-(a-d))) = 4

theorem triangle_residual_circulation (a b c : R) :
    (3-(b-a))+(0-(c-b))+(0-(a-c)) = 3 := by
  balance_ring (((3 : R)-(b-a))+(0-(c-b))+(0-(a-c))) = 3

section Order
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
variable [DecidableLE R]

omit [CommRing R] [OrderedRing R] in
private theorem le_of_not_lt {a b : R} (h : ¬ b < a) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exact (h (Std.not_le.mp hab)).elim

omit [Std.LawfulOrderLT R] [DecidableLE R] in
private theorem add_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a+b := by
  simpa only [AddCommMonoid.zero_add] using OrderedAdd.add_le_add ha hb

private theorem mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a*b := by
  by_cases haz : a ≤ 0
  · rw [Std.le_antisymm haz ha, Semiring.zero_mul]
    exact Std.le_refl 0
  · by_cases hbz : b ≤ 0
    · rw [Std.le_antisymm hbz hb, Semiring.mul_zero]
      exact Std.le_refl 0
    · exact Std.le_of_lt (OrderedRing.mul_pos (Std.not_le.mp haz) (Std.not_le.mp hbz))

private theorem square_nonneg (a : R) : 0 ≤ a^2 := by
  rw [Semiring.pow_two]
  rcases Std.le_total (a := 0) (b := a) with h | h
  · exact mul_nonneg h h
  · have hn := OrderedAdd.neg_nonneg_iff.mpr h
    simpa only [Ring.mul_neg, Ring.neg_mul, AddCommGroup.neg_neg] using mul_nonneg hn hn

private theorem square_zero {a : R} (h : a^2 = 0) : a = 0 := by
  have impossible (hpos : 0 < a^2) : False := by
    rw [h] at hpos
    exact Std.lt_irrefl hpos
  apply Std.le_antisymm
  · apply le_of_not_lt
    intro ha
    apply impossible
    rw [Semiring.pow_two]
    exact OrderedRing.mul_pos ha ha
  · apply le_of_not_lt
    intro ha
    have hn := OrderedAdd.neg_pos_iff.mpr ha
    apply impossible
    simpa only [Semiring.pow_two, Ring.mul_neg, Ring.neg_mul, AddCommGroup.neg_neg]
      using OrderedRing.mul_pos hn hn

private theorem unscale_nonneg {s x : R} (hs : 0 < s) (h : 0 ≤ s*x) : 0 ≤ x := by
  apply le_of_not_lt
  intro hx
  have ht := OrderedRing.mul_lt_mul_of_pos_left hx hs
  rw [Semiring.mul_zero] at ht
  exact (Std.not_le.mpr ht) h

private theorem unscale_zero {s x : R} (hs : 0 < s) (h : s*x = 0) : x = 0 := by
  have nonneg : 0 ≤ x := unscale_nonneg hs (by rw [h]; exact Std.le_refl 0)
  have hn : s*(-x) = 0 := by rw [Ring.mul_neg, h, AddCommGroup.neg_zero]
  have negNonneg : 0 ≤ -x := unscale_nonneg hs (by rw [hn]; exact Std.le_refl 0)
  exact Std.le_antisymm (OrderedAdd.neg_nonneg_iff.mp negNonneg) nonneg

theorem uniform_load_ground_value :
    (∀ a b c d : R, 2 * normSq a b c d ≤ laplaceCycle a b c d + 2 * normSq a b c d) ∧
    laplaceCycle (1 : R) 1 1 1 + 2 * normSq (1 : R) 1 1 1 = 2 * normSq (1 : R) 1 1 1 := by
  constructor
  · intro a b c d
    have hl : 0 ≤ laplaceCycle a b c d :=
      add_nonneg (add_nonneg (add_nonneg (square_nonneg _) (square_nonneg _)) (square_nonneg _))
        (square_nonneg _)
    simpa only [AddCommMonoid.zero_add] using OrderedAdd.add_le_left hl (2 * normSq a b c d)
  · simp only [laplaceCycle, AddCommGroup.sub_self, Semiring.pow_two, Semiring.zero_mul,
      AddCommMonoid.zero_add]

omit [DecidableLE R] in
theorem uniform_witness_nonzero : 0 < normSq (1 : R) 1 1 1 := by
  have h : (0 : R) < 1 := OrderedRing.zero_lt_one
  have pair : (0 : R) < 1+1 := by
    simpa only [AddCommMonoid.zero_add] using OrderedAdd.add_lt_add h h
  have triple : (0 : R) < 1+1+1 := by
    simpa only [AddCommMonoid.zero_add] using OrderedAdd.add_lt_add pair h
  simpa only [normSq, Semiring.pow_two, Semiring.one_mul, AddCommMonoid.zero_add]
    using OrderedAdd.add_lt_add triple h

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] [DecidableLE R] in
private theorem scaled_concentrated_energy (r a b c d : R) (hr : r^2 = 5) :
    (2*(2+r)) * (concentratedEnergy a b c d - (3-r)*normSq a b c d) =
      ((2+r)*(a+b)-(d+c))^2 + ((2+r)*(a-b)-(d-c))^2 + (2*(2+r))*((a-b)^2+(d-c)^2) := by
  have identity := scale_identity (2+r) a b c d
  rw [scale_complement, scale_root r hr, Semiring.mul_zero, Semiring.zero_mul, AddCommMonoid.add_zero] at identity
  exact identity

theorem concentrated_load_ground_value (r : R) (hr : r^2 = 5) (hp : 0 < r) :
    (∀ a b c d : R, (3-r)*normSq a b c d ≤ concentratedEnergy a b c d) ∧
    concentratedEnergy 1 1 (2+r) (2+r) = (3-r)*normSq 1 1 (2+r) (2+r) ∧
    0 < normSq 1 1 (2+r) (2+r) := by
  have one : (0 : R) < 1 := OrderedRing.zero_lt_one
  have two : (0 : R) < 2 := by
    simpa only [AddCommMonoid.zero_add, ← two_sum] using OrderedAdd.add_lt_add one one
  have sum : 0 < 2+r := by
    simpa only [AddCommMonoid.zero_add] using OrderedAdd.add_lt_add two hp
  have scale := OrderedRing.mul_pos two sum
  refine ⟨?_, ?_, ?_⟩
  · intro a b c d
    apply OrderedAdd.sub_nonneg_iff.mp
    apply unscale_nonneg scale
    rw [scaled_concentrated_energy r a b c d hr]
    exact add_nonneg (add_nonneg (square_nonneg _) (square_nonneg _))
      (mul_nonneg (Std.le_of_lt scale) (add_nonneg (square_nonneg _) (square_nonneg _)))
  · apply AddCommGroup.sub_eq_zero_iff.mp
    apply unscale_zero scale
    rw [scaled_concentrated_energy r 1 1 (2+r) (2+r) hr]
    have doubled : (2+r)*(1+1) = (2+r)+(2+r) := by
      rw [Semiring.left_distrib, Semiring.mul_one]
    simp only [doubled, AddCommGroup.sub_self, Semiring.mul_zero, Semiring.pow_two,
      AddCommMonoid.zero_add]
  · unfold normSq
    simp only [Semiring.pow_two (1 : R), Semiring.one_mul, ← two_sum]
    have first : 2 ≤ (2 : R) + (2+r)^2 := by
      simpa only [AddCommMonoid.add_zero] using OrderedAdd.add_le_right 2 (square_nonneg (2+r))
    have second : 2 ≤ (2 : R) + (2+r)^2 + (2+r)^2 := by
      exact Std.le_trans first (by
        simpa only [AddCommMonoid.add_zero] using
          OrderedAdd.add_le_right (2+(2+r)^2) (square_nonneg (2+r)))
    exact Std.lt_of_lt_of_le two second

omit [Std.LawfulOrderLT R] [DecidableLE R] in
private theorem left_nonneg_le_sum {a b : R} (hb : 0 ≤ b) : a ≤ a+b := by
  simpa only [AddCommMonoid.add_zero] using OrderedAdd.add_le_right a hb

omit [Std.LawfulOrderLT R] [DecidableLE R] in
private theorem summands_eq_zero {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 0) :
    a = 0 ∧ b = 0 := by
  have ha' := left_nonneg_le_sum (a := a) hb
  have hb' : b ≤ a+b := by simpa only [Semiring.add_comm] using left_nonneg_le_sum (a := b) ha
  rw [h] at ha' hb'
  exact ⟨Std.le_antisymm ha' ha, Std.le_antisymm hb' hb⟩

theorem triangle_harmonic_minimum (a b c : R) (hs : a+b+c = 3) :
    3 ≤ a^2+b^2+c^2 ∧ (a^2+b^2+c^2 = 3 ↔ a = 1 ∧ b = 1 ∧ c = 1) := by
  have ha := square_nonneg (a-1)
  have hb := square_nonneg (b-1)
  have hc := square_nonneg (c-1)
  have hid := triangle_energy_identity a b c
  rw [hs, AddCommGroup.sub_self, Semiring.mul_zero, AddCommMonoid.add_zero] at hid
  constructor
  · apply OrderedAdd.sub_nonneg_iff.mp
    rw [hid]
    exact add_nonneg (add_nonneg ha hb) hc
  · constructor
    · intro eq
      have zero : (a-1)^2+(b-1)^2+(c-1)^2 = 0 := by
        rw [← hid, eq, AddCommGroup.sub_self]
      obtain ⟨hab, hcz⟩ := summands_eq_zero (add_nonneg ha hb) hc zero
      obtain ⟨haz, hbz⟩ := summands_eq_zero ha hb hab
      exact ⟨AddCommGroup.sub_eq_zero_iff.mp (square_zero haz),
        AddCommGroup.sub_eq_zero_iff.mp (square_zero hbz), AddCommGroup.sub_eq_zero_iff.mp (square_zero hcz)⟩
    · rintro ⟨rfl, rfl, rfl⟩
      balance_ring (((1 : R)^2)+(1 : R)^2+(1 : R)^2) = 3

private theorem le_absolute (a : R) : a ≤ absolute a := by
  unfold absolute
  split
  · exact Std.le_refl a
  · rename_i h
    have nonpos := Std.le_of_lt (Std.not_le.mp h)
    exact Std.le_trans nonpos (OrderedAdd.neg_nonneg_iff.mpr nonpos)

theorem c4_unit_minimisers_and_loads :
    (∀ a b c d : R, a+b+c+d = 4 → 4 ≤ residualMass4 a b c d) ∧
    residualMass4 (1 : R) 1 1 1 = 4 ∧ residualMass4 (4 : R) 0 0 0 = 4 ∧
    loads4 (1 : R) 1 1 1 = (2, 2, 2, 2) ∧ loads4 (4 : R) 0 0 0 = (4, 4, 0, 0) := by
  have h0 : (0 : R) ≤ 0 := Std.le_refl 0
  have h1 : (0 : R) ≤ 1 := OrderedRing.ofNat_nonneg 1
  have h4 : (0 : R) ≤ 4 := OrderedRing.ofNat_nonneg 4
  simp only [loads4, residualMass4, absolute, if_pos h0, if_pos h1, if_pos h4]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b c d h
    rw [← h]
    exact OrderedAdd.add_le_add (OrderedAdd.add_le_add
      (OrderedAdd.add_le_add (le_absolute a) (le_absolute b)) (le_absolute c)) (le_absolute d)
  · balance_ring (((1 : R)+1+1+1)) = 4
  · simp only [AddCommMonoid.add_zero]
  · rw [two_sum]
  · simp only [AddCommMonoid.zero_add, AddCommMonoid.add_zero]

theorem triangle_harmonic_l1_minimum :
    (∀ a b c : R, a+b+c = 3 → 3 ≤ absolute a+absolute b+absolute c) ∧
    absolute (1 : R)+absolute (1 : R)+absolute (1 : R) = 3 := by
  constructor
  · intro a b c h
    rw [← h]
    exact OrderedAdd.add_le_add (OrderedAdd.add_le_add (le_absolute a) (le_absolute b)) (le_absolute c)
  · simp only [absolute, if_pos (OrderedRing.ofNat_nonneg (R := R) 1), three_sum, two_sum]

theorem triangle_uniform_loads :
    let load := absolute (1 : R)+absolute (1 : R)
    (load, load, load) = (2, 2, 2) := by
  simp only [absolute, if_pos (OrderedRing.ofNat_nonneg (R := R) 1), two_sum]

end Order
end Algebra

theorem triangle_gap_and_load_expression : (3 : Q) * 2 / (3 + 2 + 2) = 6 / 7 := by decide +kernel

theorem concentrated_ground_exact :
    (∀ a b c d : F_sqrt5, (3-rootFive)*normSq a b c d ≤ concentratedEnergy a b c d) ∧
    concentratedEnergy 1 1 (2+rootFive) (2+rootFive) =
      (3-rootFive)*normSq 1 1 (2+rootFive) (2+rootFive) ∧
    0 < normSq 1 1 (2+rootFive) (2+rootFive) :=
  concentrated_load_ground_value rootFive root_five_square root_five_positive

end Reasoning.GradeTwo.CycleSpectrumConstructive
