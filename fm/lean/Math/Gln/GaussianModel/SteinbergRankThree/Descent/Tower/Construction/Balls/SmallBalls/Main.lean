import Gln.GaussianModel.RankTwo.Multipliers.Balls.SmallBall.FieldIndependence
import Gln.GaussianModel.RankTwo.Multipliers.Balls.SmallBall.CommonDivisors
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.SmallBalls.RadiusContinuity

namespace RankTwoForms.Origin₃
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf SubsystemClass
open Balls

variable {K K' L : Ground} {O : Origin₃ K} {B B' : Ball} {u v : ℕ → ℕ} {X Y : ℕ → SubsystemClass (Fun L.k)} {σ θ ε : ℝ}

namespace Small
variable (h : O.Small B) (z : Centre K L) (t : Tendsto u (hyperfilter ℕ) atTop)
include h t

theorem abs_error_sub_le (m : B'.members = B.members) (l : B'.radius ≤ B.radius) (x : z.Based u X) :
    |O.error z B u X - O.error z B' u X| ≤ 4 * √(1 - O.weight B' / O.weight B) := by
  obtain ⟨Y, a, y⟩ := exists_tied t x
  simpa only [a.error_eq₃] using h.abs_error_sub_le' z t m l y

theorem error_hamming (l : B' ≤ B) {m : ℕ} (p : 0 < m) : O.error z B u (fun n => O.ham z B' (m * u n)) = 0 := by
  have o {v : ℕ → ℕ} : L.OverSub fun n => O.ham z B' (v n) := .of_forall fun _ => (O.fixed_hamming ..).1
  induction m, p using Nat.le_induction with
  | base => simpa using h.error_hamming_one z t l
  | succ m _ ih =>
    refine le_antisymm (le_trans ?_ ((O.error_add_le z B u o o).trans (add_nonpos ih.le (h.error_hamming_one z t l).le))) (O.error_nonneg z B u o)
    refine O.error_mono z B u o (.of_forall fun _ => (O.fixed_hamming ..).1.add (O.fixed_hamming ..).1) (.of_forall fun n => hamming_le_add _ _ _ ?_ |>.trans_eq' (by rw [ham, ← add_one_mul]))
    have c (k : ℕ) := Nat.ceil_lt_add_one (mul_nonneg B'.pos.le k.cast_nonneg)
    have a := c (m * u n); have b := c (u n); have d := Nat.le_ceil (B'.radius * ((m + 1) * u n : ℕ))
    rw [← Nat.lt_add_one_iff, ← Nat.cast_lt (α := ℝ)]
    push_cast at *; linarith

end Small
end RankTwoForms.Origin₃
