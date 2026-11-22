import Lean

namespace Reasoning.GradeTwo.CycleSpectrum

open Lean.Grind

section
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

private theorem square_nonneg (x : R) : 0 ≤ x ^ 2 := OrderedRing.sq_nonneg

omit [Std.LawfulOrderLT R] in
private theorem add_nonneg {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y := by
  have h := OrderedAdd.add_le_add hx hy
  simpa only [AddCommMonoid.zero_add] using h

def normSq (a b c d : R) : R := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2

def laplaceCycle (a b c d : R) : R := (a - b) ^ 2 + (b - c) ^ 2 + (c - d) ^ 2 + (d - a) ^ 2

def concentratedEnergy (a b c d : R) : R := laplaceCycle a b c d + 4 * (a ^ 2 + b ^ 2)

theorem uniform_load_ground_value :
    (∀ a b c d : R, 2 * normSq a b c d ≤ laplaceCycle a b c d + 2 * normSq a b c d) ∧
    laplaceCycle (1 : R) 1 1 1 + 2 * normSq (1 : R) 1 1 1 = 2 * normSq (1 : R) 1 1 1 := by
  constructor
  · intro a b c d
    have pos : 0 ≤ laplaceCycle a b c d := add_nonneg
      (add_nonneg (add_nonneg (square_nonneg _) (square_nonneg _)) (square_nonneg _))
      (square_nonneg _)
    grind
  · unfold laplaceCycle; grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem scaled_concentrated_energy (r a b c d : R) (hr : r ^ 2 = 5) :
    (2 * (2 + r)) * (concentratedEnergy a b c d - (3 - r) * normSq a b c d) =
      ((2 + r) * (a + b) - (d + c)) ^ 2 +
      ((2 + r) * (a - b) - (d - c)) ^ 2 +
      (2 * (2 + r)) * ((a - b) ^ 2 + (d - c) ^ 2) := by
  unfold concentratedEnergy laplaceCycle normSq
  grind

theorem concentrated_load_ground_value (r : R) (hr : r ^ 2 = 5) (hp : 0 < r) :
    (∀ a b c d : R, (3 - r) * normSq a b c d ≤ concentratedEnergy a b c d) ∧
    concentratedEnergy 1 1 (2 + r) (2 + r) = (3 - r) * normSq 1 1 (2 + r) (2 + r) ∧
    0 < normSq 1 1 (2 + r) (2 + r) := by
  have scale : 0 < 2 * (2 + r) := by
    exact OrderedRing.mul_pos (by grind) (by grind)
  constructor
  · intro a b c d
    have rhs := add_nonneg (add_nonneg (square_nonneg ((2 + r) * (a + b) - (d + c)))
      (square_nonneg ((2 + r) * (a - b) - (d - c))))
      (OrderedRing.mul_nonneg (Std.le_of_lt scale)
        (add_nonneg (square_nonneg (a - b)) (square_nonneg (d - c))))
    rw [← scaled_concentrated_energy r a b c d hr] at rhs
    apply Std.not_lt.mp
    intro lt
    have pos : 0 < (3 - r) * normSq a b c d - concentratedEnergy a b c d := by grind
    have hm := OrderedRing.mul_pos scale pos
    have opposite : (2 * (2 + r)) * ((3 - r) * normSq a b c d - concentratedEnergy a b c d) =
        -((2 * (2 + r)) * (concentratedEnergy a b c d - (3 - r) * normSq a b c d)) := by grind
    rw [opposite] at hm
    grind
  · constructor
    · unfold concentratedEnergy laplaceCycle normSq; grind
    · have sq := square_nonneg (2 + r)
      unfold normSq
      grind

private theorem square_zero {x : R} (hx : x ^ 2 = 0) : x = 0 := by
  apply Std.le_antisymm
  · apply Std.not_lt.mp
    intro h
    have sq := OrderedRing.mul_pos h h
    grind
  · apply Std.not_lt.mp
    intro h
    have hp : 0 < -x := by grind
    have sq := OrderedRing.mul_pos hp hp
    grind

theorem triangle_harmonic_minimum (a b c : R) (hs : a + b + c = 3) :
    3 ≤ a ^ 2 + b ^ 2 + c ^ 2 ∧
    (a ^ 2 + b ^ 2 + c ^ 2 = 3 ↔ a = 1 ∧ b = 1 ∧ c = 1) := by
  have ha := square_nonneg (a - 1)
  have hb := square_nonneg (b - 1)
  have hc := square_nonneg (c - 1)
  have id : a ^ 2 + b ^ 2 + c ^ 2 - 3 = (a - 1) ^ 2 + (b - 1) ^ 2 + (c - 1) ^ 2 := by grind
  constructor
  · grind
  · constructor
    · intro h
      have zeroA : (a - 1) ^ 2 = 0 := by grind
      have zeroB : (b - 1) ^ 2 = 0 := by grind
      have zeroC : (c - 1) ^ 2 = 0 := by grind
      have zA := square_zero zeroA
      have zB := square_zero zeroB
      have zC := square_zero zeroC
      grind
    · rintro ⟨rfl, rfl, rfl⟩
      grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem triangle_gap (x y z : R) (h : x + y + z = 0) :
    (x - y)^2 + (y - z)^2 + (z - x)^2 = 3 * (x^2 + y^2 + z^2) := by grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem named_cycle_residuals :
    ((1 : R) - (-3 - 0), (1 : R) - (-2 - -3), (1 : R) - (-1 - -2), (1 : R) - (0 - -1)) =
      (4, 0, 0, 0) ∧
    ((3 : R) - (2 - 0), (0 : R) - (1 - 2), (0 : R) - (0 - 1)) = (1, 1, 1) := by
  constructor <;> (repeat' apply Prod.ext) <;> grind

section
variable [DecidableLE R]

def absolute (x : R) : R := if 0 ≤ x then x else -x

private theorem le_absolute (x : R) : x ≤ absolute x := by
  unfold absolute
  split <;> grind

def residualMass4 (a b c d : R) : R := absolute a + absolute b + absolute c + absolute d

def loads4 (a b c d : R) : R × R × R × R :=
  (absolute d + absolute a, absolute a + absolute b, absolute b + absolute c, absolute c + absolute d)

theorem c4_unit_minimisers_and_loads :
    (∀ a b c d : R, a + b + c + d = 4 → 4 ≤ residualMass4 a b c d) ∧
    residualMass4 (1 : R) 1 1 1 = 4 ∧ residualMass4 (4 : R) 0 0 0 = 4 ∧
    loads4 (1 : R) 1 1 1 = (2, 2, 2, 2) ∧ loads4 (4 : R) 0 0 0 = (4, 4, 0, 0) := by
  have h0 : (0 : R) ≤ 0 := by grind
  have h1 : (0 : R) ≤ 1 := by grind
  have h4 : (0 : R) ≤ 4 := by grind
  have values : absolute (0 : R) = 0 ∧ absolute (1 : R) = 1 ∧ absolute (4 : R) = 4 := by
    simp only [absolute, if_pos h0, if_pos h1, if_pos h4, and_self]
  simp only [residualMass4, loads4, values.1, values.2.1, values.2.2]
  refine ⟨?_, by grind, by grind, ?_, ?_⟩
  · intro a b c d h
    have ha := le_absolute a
    have hb := le_absolute b
    have hc := le_absolute c
    have hd := le_absolute d
    grind
  · repeat' apply Prod.ext <;> grind
  · repeat' apply Prod.ext <;> grind

theorem triangle_harmonic_l1_minimum :
    (∀ a b c : R, a + b + c = 3 → 3 ≤ absolute a + absolute b + absolute c) ∧
    absolute (1 : R) + absolute (1 : R) + absolute (1 : R) = 3 := by
  constructor
  · intro a b c h
    have ha := le_absolute a
    have hb := le_absolute b
    have hc := le_absolute c
    grind
  · rw [show absolute (1 : R) = 1 by rw [absolute, if_pos (by grind)]]
    grind

end

end

theorem triangle_gap_and_load_expression : (3 : Rat) * 2 / (3 + 2 + 2) = 6 / 7 := by decide +kernel

end Reasoning.GradeTwo.CycleSpectrum
