import Init.Data.Rat
import Init.Grind.Ordered.Rat

/-!
# AmplitudeBridge: From integer cochains to two-path amplitudes without Born commitment
Pure Lean 4 core formalization (0 Mathlib, zero placeholders, 0 Classical.choice)
-/

namespace WitnessedDifference.AmplitudeBridge

/-- The Gaussian rationals `ℚ(i)`. -/
structure GaussRat where
  re : Rat
  im : Rat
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
def normSq (z : GaussRat) : Rat := z.re * z.re + z.im * z.im

instance : Add GaussRat := ⟨add⟩
instance : Neg GaussRat := ⟨neg⟩
instance : Sub GaussRat := ⟨sub⟩
instance : Mul GaussRat := ⟨mul⟩

def star (z : GaussRat) : GaussRat := conj z

theorem normSq_mul (z w : GaussRat) : normSq (z * w) = normSq z * normSq w := by
  change (z.re * w.re - z.im * w.im) * (z.re * w.re - z.im * w.im) +
         (z.re * w.im + z.im * w.re) * (z.re * w.im + z.im * w.re) =
         (z.re * z.re + z.im * z.im) * (w.re * w.re + w.im * w.im)
  grind

theorem star_mul_self (z : GaussRat) : star z * z = ⟨normSq z, 0⟩ := by
  ext
  · change z.re * z.re - (-z.im) * z.im = z.re * z.re + z.im * z.im
    grind
  · change z.re * z.im + (-z.im) * z.re = 0
    grind

theorem mul_one (z : GaussRat) : z * 1 = z := by
  ext
  · change z.re * 1 - z.im * 0 = z.re
    grind
  · change z.re * 0 + z.im * 1 = z.im
    grind

theorem one_mul (z : GaussRat) : 1 * z = z := by
  ext
  · change 1 * z.re - 0 * z.im = z.re
    grind
  · change 1 * z.im + 0 * z.re = z.im
    grind

theorem mul_assoc (a b c : GaussRat) : (a * b) * c = a * (b * c) := by
  ext
  · change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
           a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    grind
  · change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
           a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    grind

theorem mul_comm (a b : GaussRat) : a * b = b * a := by
  ext
  · change a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im
    grind
  · change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re
    grind

theorem star_mul (z w : GaussRat) : star (z * w) = star w * star z := by
  ext
  · change z.re * w.re - z.im * w.im = w.re * z.re - (-w.im) * (-z.im)
    grind
  · change -(z.re * w.im + z.im * w.re) = w.re * (-z.im) + (-w.im) * z.re
    grind

def isPhase (g : GaussRat) : Prop := normSq g = 1

theorem isPhase_iff {g : GaussRat} : star g * g = 1 ↔ isPhase g := by
  rw [star_mul_self]
  constructor
  · intro h
    have hre := congrArg GaussRat.re h
    exact hre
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
abbrev N (z : G) : Rat := normSq z

def quadReadout (z1 z2 : G) : Rat := N (z1 + z2)
def quarticReadout (z1 z2 : G) : Rat := (N (z1 + z2)) * (N (z1 + z2))

theorem quadReadout_phaseBlind (g z1 z2 : G) (hg : isPhase g) :
    quadReadout (g * z1) (g * z2) = quadReadout z1 z2 := by
  have hdist : g * z1 + g * z2 = g * (z1 + z2) := by
    ext
    · change (g.re * z1.re - g.im * z1.im) + (g.re * z2.re - g.im * z2.im) =
             g.re * (z1.re + z2.re) - g.im * (z1.im + z2.im)
      grind
    · change (g.re * z1.im + g.im * z1.re) + (g.re * z2.im + g.im * z2.re) =
             g.re * (z1.im + z2.im) + g.im * (z1.re + z2.re)
      grind
  unfold quadReadout N
  rw [hdist, normSq_mul]
  have hg' : g.normSq = 1 := hg
  rw [hg']
  change 1 * (z1 + z2).normSq = (z1 + z2).normSq
  grind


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
  dsimp [quadReadout, quarticReadout, normSq, one, add]
  intro h
  have hfalse : (4 : Rat) = 16 := by
    calc (4 : Rat) = (1 + 1 : Rat) * (1 + 1) + (0 + 0) * (0 + 0) := by grind
      _ = ((1 + 1) * (1 + 1) + (0 + 0) * (0 + 0)) * ((1 + 1) * (1 + 1) + (0 + 0) * (0 + 0)) := h
      _ = 16 := by grind
  revert hfalse
  decide

/-- The fixed rational phase `u = (3 + 4i)/5`. -/
def phaseU : G := ⟨3 / 5, 4 / 5⟩

theorem phaseU_unit_norm : isPhase phaseU := by
  dsimp [isPhase, phaseU, normSq]
  grind

/-- Loop holonomy gauge invariance: if a gauge transformation multiplies path 1 by g and path 2 by g,
    the relative phase (amp1 * star amp2) is invariant. -/
theorem holonomy_gauge_invariant (g a1 a2 : G) (hg : isPhase g) :
    (g * a1) * star (g * a2) = a1 * star a2 := by
  have hnorm : g.re * g.re + g.im * g.im = 1 := hg
  ext
  · change ((g.re * a1.re - g.im * a1.im) * (g.re * a2.re - g.im * a2.im) -
            (g.re * a1.im + g.im * a1.re) * (-(g.re * a2.im + g.im * a2.re))) =
           a1.re * a2.re - a1.im * (-a2.im)
    grind
  · change ((g.re * a1.re - g.im * a1.im) * (-(g.re * a2.im + g.im * a2.re)) +
            (g.re * a1.im + g.im * a1.re) * (g.re * a2.re - g.im * a2.im)) =
           a1.re * (-a2.im) + a1.im * a2.re
    grind

theorem nat_sq_ne_twenty (n : Nat) : n * n ≠ 20 := by
  intro h
  if hle : n ≤ 4 then
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> revert h <;> decide
  else
    have hge : 5 ≤ n := by omega
    have hprod : 5 * 5 ≤ n * n := Nat.mul_le_mul hge hge
    omega

theorem no_rational_sq_twenty (q : Rat) : q * q ≠ 20 := by
  intro h
  have h2 : q ^ 2 = 20 := by
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.one_mul]; exact h
  have hn : q.num ^ 2 = 20 := by
    have := congrArg Rat.num h2
    rw [Rat.num_pow] at this
    exact this
  have hnat : q.num.natAbs * q.num.natAbs = 20 := by
    have := congrArg Int.natAbs hn
    rw [Int.natAbs_pow] at this
    rw [Nat.pow_two] at this
    exact this
  exact nat_sq_ne_twenty _ hnat

theorem phaseU_no_square_root : ¬ ∃ w : G, isPhase w ∧ w * w = phaseU := by
  rintro ⟨w, hw_phase, hw_sq⟩
  dsimp [isPhase, normSq] at hw_phase
  have hre : w.re * w.re - w.im * w.im = 3 / 5 := by
    have := congrArg GaussRat.re hw_sq
    change (w.re * w.re - w.im * w.im) = (3 : Rat) / 5 at this
    exact this
  have hsum : 2 * (w.re * w.re) = 8 / 5 := by
    calc 2 * (w.re * w.re) = (w.re * w.re + w.im * w.im) + (w.re * w.re - w.im * w.im) := by grind
      _ = 1 + 3 / 5 := by rw [hw_phase, hre]
      _ = 8 / 5 := by grind
  have hsq : w.re * w.re = 4 / 5 := by
    calc w.re * w.re = (2 * (w.re * w.re)) / 2 := by grind
      _ = (8 / 5) / 2 := by rw [hsum]
      _ = 4 / 5 := by grind
  have h20 : (5 * w.re) * (5 * w.re) = 20 := by
    calc (5 * w.re) * (5 * w.re) = 25 * (w.re * w.re) := by grind
      _ = 25 * (4 / 5) := by rw [hsq]
      _ = 20 := by grind
  exact no_rational_sq_twenty (5 * w.re) h20

theorem no_rational_exponentiation :
    ¬ ∃ (φ : Rat → G), (∀ q1 q2, φ (q1 + q2) = φ q1 * φ q2) ∧ (∀ q, isPhase (φ q)) ∧ φ 1 = phaseU := by
  rintro ⟨φ, hhom, hphase, h1⟩
  apply phaseU_no_square_root
  refine ⟨φ (1 / 2), hphase (1 / 2), ?_⟩
  have hhalf : (1 : Rat) / 2 + 1 / 2 = 1 := by grind
  rw [← hhom, hhalf, h1]

theorem exponentiation_obstruction :
    (¬ ∃ w : G, isPhase w ∧ w * w = phaseU) ∧
    (¬ ∃ (φ : Rat → G), (∀ q1 q2, φ (q1 + q2) = φ q1 * φ q2) ∧ (∀ q, isPhase (φ q)) ∧ φ 1 = phaseU) :=
  ⟨phaseU_no_square_root, no_rational_exponentiation⟩

end WitnessedDifference.AmplitudeBridge
