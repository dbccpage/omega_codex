/-!
# AmplitudeBridge: From integer cochains to two-path amplitudes without Born commitment
Pure Lean 4 core formalization (0 Mathlib, zero placeholders, 0 Classical.choice)
-/

namespace WitnessedDifference.AmplitudeBridge

set_option linter.unusedSimpArgs false

macro "int_ring" : tactic =>
  `(tactic| (simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add]; try omega))

/-- Exact Gaussian lattice amplitudes `ℤ[i]` (and cleared-denominator `ℚ(i)`). -/
structure GaussRat where
  re : Int
  im : Int
deriving DecidableEq, Repr

namespace GaussRat

@[ext] theorem ext {z w : GaussRat} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; congr

def zero : GaussRat := ⟨0, 0⟩
def one : GaussRat := ⟨1, 0⟩
def I : GaussRat := ⟨0, 1⟩

instance : Zero GaussRat := ⟨zero⟩
instance : One GaussRat := ⟨one⟩

def add (z w : GaussRat) : GaussRat := ⟨z.re + w.re, z.im + w.im⟩
def neg (z : GaussRat) : GaussRat := ⟨-z.re, -z.im⟩
def sub (z w : GaussRat) : GaussRat := ⟨z.re - w.re, z.im - w.im⟩
def mul (z w : GaussRat) : GaussRat := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : GaussRat) : GaussRat := ⟨z.re, -z.im⟩
def normSq (z : GaussRat) : Int := z.re * z.re + z.im * z.im

instance : Add GaussRat := ⟨add⟩
instance : Neg GaussRat := ⟨neg⟩
instance : Sub GaussRat := ⟨sub⟩
instance : Mul GaussRat := ⟨mul⟩

def star (z : GaussRat) : GaussRat := conj z

theorem normSq_mul (z w : GaussRat) : normSq (z * w) = normSq z * normSq w := by
  change (z.re * w.re - z.im * w.im) * (z.re * w.re - z.im * w.im) +
         (z.re * w.im + z.im * w.re) * (z.re * w.im + z.im * w.re) =
         (z.re * z.re + z.im * z.im) * (w.re * w.re + w.im * w.im)
  int_ring

theorem star_mul_self (z : GaussRat) : star z * z = ⟨normSq z, 0⟩ := by
  ext
  · change z.re * z.re - (-z.im) * z.im = z.re * z.re + z.im * z.im
    int_ring
  · change z.re * z.im + (-z.im) * z.re = 0
    int_ring

theorem mul_one (z : GaussRat) : z * 1 = z := by
  ext
  · change z.re * 1 - z.im * 0 = z.re
    int_ring
  · change z.re * 0 + z.im * 1 = z.im
    int_ring

theorem one_mul (z : GaussRat) : 1 * z = z := by
  ext
  · change 1 * z.re - 0 * z.im = z.re
    int_ring
  · change 1 * z.im + 0 * z.re = z.im
    int_ring

theorem mul_assoc (a b c : GaussRat) : (a * b) * c = a * (b * c) := by
  ext
  · change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
           a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    int_ring
  · change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
           a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    int_ring

theorem mul_comm (a b : GaussRat) : a * b = b * a := by
  ext
  · change a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im
    int_ring
  · change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re
    int_ring

theorem star_mul (z w : GaussRat) : star (z * w) = star w * star z := by
  ext
  · change z.re * w.re - z.im * w.im = w.re * z.re - (-w.im) * (-z.im)
    int_ring
  · change -(z.re * w.im + z.im * w.re) = w.re * (-z.im) + (-w.im) * z.re
    int_ring

def isPhase (g : GaussRat) : Prop := normSq g = 1

theorem isPhase_iff {g : GaussRat} : star g * g = 1 ↔ isPhase g := by
  rw [star_mul_self]
  constructor
  · intro h
    exact congrArg GaussRat.re h
  · intro h
    ext
    · exact h
    · rfl

def npow (z : GaussRat) : Nat → GaussRat
  | 0 => 1
  | n + 1 => z * npow z n

def zpow (z : GaussRat) : Int → GaussRat
  | Int.ofNat n => npow z n
  | Int.negSucc n => npow (star z) (n + 1)

end GaussRat

open GaussRat

abbrev G := GaussRat
abbrev N (z : G) : Int := normSq z

def quadReadout (z1 z2 : G) : Int := N (z1 + z2)
def quarticReadout (z1 z2 : G) : Int := (N (z1 + z2)) * (N (z1 + z2))

theorem quadReadout_phaseBlind (g z1 z2 : G) (hg : isPhase g) :
    quadReadout (g * z1) (g * z2) = quadReadout z1 z2 := by
  have hdist : g * z1 + g * z2 = g * (z1 + z2) := by
    ext
    · change (g.re * z1.re - g.im * z1.im) + (g.re * z2.re - g.im * z2.im) =
             g.re * (z1.re + z2.re) - g.im * (z1.im + z2.im)
      int_ring
    · change (g.re * z1.im + g.im * z1.re) + (g.re * z2.im + g.im * z2.re) =
             g.re * (z1.im + z2.im) + g.im * (z1.re + z2.re)
      int_ring
  unfold quadReadout N
  rw [hdist, normSq_mul]
  have hg' : g.normSq = 1 := hg
  rw [hg']
  change 1 * (z1 + z2).normSq = (z1 + z2).normSq
  omega

theorem quarticReadout_phaseBlind (g z1 z2 : G) (hg : isPhase g) :
    quarticReadout (g * z1) (g * z2) = quarticReadout z1 z2 := by
  have hq := quadReadout_phaseBlind g z1 z2 hg
  dsimp [quarticReadout, quadReadout] at *
  rw [hq]

theorem gauge_invariance_does_not_select_the_readout :
    (∀ g z1 z2, isPhase g → quadReadout (g * z1) (g * z2) = quadReadout z1 z2) ∧
    (∀ g z1 z2, isPhase g → quarticReadout (g * z1) (g * z2) = quarticReadout z1 z2) ∧
    quadReadout 1 1 ≠ quarticReadout 1 1 := by
  refine ⟨quadReadout_phaseBlind, quarticReadout_phaseBlind, ?_⟩
  decide

/-- Cleared-denominator numerator of `u = (3 + 4i)/5` (with normSq 25). -/
def phaseU : G := ⟨3, 4⟩
def scale5 (z : G) : G := ⟨5 * z.re, 5 * z.im⟩

theorem phaseU_unit_norm : normSq phaseU = 25 := by
  decide

/-- Loop holonomy gauge invariance: if a gauge transformation multiplies path 1 by g and path 2 by g,
    the relative phase (amp1 * star amp2) is invariant. -/
theorem holonomy_gauge_invariant (g a1 a2 : G) (hg : isPhase g) :
    (g * a1) * star (g * a2) = a1 * star a2 := by
  have hnorm : g.re * g.re + g.im * g.im = 1 := hg
  have hre_id :
      ((g.re * a1.re - g.im * a1.im) * (g.re * a2.re - g.im * a2.im) -
       (g.re * a1.im + g.im * a1.re) * (-(g.re * a2.im + g.im * a2.re))) =
      (g.re * g.re + g.im * g.im) * (a1.re * a2.re - a1.im * (-a2.im)) := by
    int_ring
  have him_id :
      ((g.re * a1.re - g.im * a1.im) * (-(g.re * a2.im + g.im * a2.re)) +
       (g.re * a1.im + g.im * a1.re) * (g.re * a2.re - g.im * a2.im)) =
      (g.re * g.re + g.im * g.im) * (a1.re * (-a2.im) + a1.im * a2.re) := by
    int_ring
  ext
  · change ((g.re * a1.re - g.im * a1.im) * (g.re * a2.re - g.im * a2.im) -
            (g.re * a1.im + g.im * a1.re) * (-(g.re * a2.im + g.im * a2.re))) =
           a1.re * a2.re - a1.im * (-a2.im)
    rw [hre_id, hnorm, Int.one_mul]
  · change ((g.re * a1.re - g.im * a1.im) * (-(g.re * a2.im + g.im * a2.re)) +
            (g.re * a1.im + g.im * a1.re) * (g.re * a2.re - g.im * a2.im)) =
           a1.re * (-a2.im) + a1.im * a2.re
    rw [him_id, hnorm, Int.one_mul]

theorem nat_sq_ne_twenty (n : Nat) : n * n ≠ 20 := by
  intro h
  if hle : n ≤ 4 then
    if h0 : n = 0 then subst h0; revert h; decide
    else if h1 : n = 1 then subst h1; revert h; decide
    else if h2 : n = 2 then subst h2; revert h; decide
    else if h3 : n = 3 then subst h3; revert h; decide
    else
      have h4 : n = 4 := by omega
      subst h4; revert h; decide
  else
    have hge : 5 ≤ n := by omega
    have hprod : 5 * 5 ≤ n * n := Nat.mul_le_mul hge hge
    omega

theorem no_rational_sq_twenty (q : Int) : q * q ≠ 20 := by
  intro h
  if hneg : q < -4 then
    have hpos : 5 ≤ -q := by omega
    have hprod : 5 * 5 ≤ (-q) * (-q) := Int.mul_le_mul hpos hpos (by decide) (by omega)
    have hsq : (-q) * (-q) = q * q := by int_ring
    omega
  else if hle : q ≤ 4 then
    if hm4 : q = -4 then subst hm4; revert h; decide
    else if hm3 : q = -3 then subst hm3; revert h; decide
    else if hm2 : q = -2 then subst hm2; revert h; decide
    else if hm1 : q = -1 then subst hm1; revert h; decide
    else if h0 : q = 0 then subst h0; revert h; decide
    else if h1 : q = 1 then subst h1; revert h; decide
    else if h2 : q = 2 then subst h2; revert h; decide
    else if h3 : q = 3 then subst h3; revert h; decide
    else
      have h4 : q = 4 := by omega
      subst h4; revert h; decide
  else
    have hpos : 5 ≤ q := by omega
    have hprod : 5 * 5 ≤ q * q := Int.mul_le_mul hpos hpos (by decide) (by omega)
    omega

theorem phaseU_no_square_root : ¬ ∃ w : G, normSq w = 25 ∧ w * w = scale5 phaseU := by
  rintro ⟨w, hw_norm, hw_sq⟩
  dsimp [normSq] at hw_norm
  have hre : w.re * w.re - w.im * w.im = 15 := by
    have := congrArg GaussRat.re hw_sq
    change w.re * w.re - w.im * w.im = 5 * 3 at this
    exact this
  have h20 : w.re * w.re = 20 := by omega
  exact no_rational_sq_twenty w.re h20

theorem no_rational_exponentiation :
    ¬ ∃ (φ : Int → G), (∀ q1 q2, φ (q1 + q2) = φ q1 * φ q2) ∧ (∀ q, normSq (φ q) = 25) ∧ φ 2 = scale5 phaseU := by
  rintro ⟨φ, hhom, hphase, h2⟩
  apply phaseU_no_square_root
  refine ⟨φ 1, hphase 1, ?_⟩
  have h11 : (1 : Int) + 1 = 2 := rfl
  rw [← hhom 1 1, h11, h2]

theorem exponentiation_obstruction :
    (¬ ∃ w : G, normSq w = 25 ∧ w * w = scale5 phaseU) ∧
    (¬ ∃ (φ : Int → G), (∀ q1 q2, φ (q1 + q2) = φ q1 * φ q2) ∧ (∀ q, normSq (φ q) = 25) ∧ φ 2 = scale5 phaseU) :=
  ⟨phaseU_no_square_root, no_rational_exponentiation⟩

end WitnessedDifference.AmplitudeBridge
