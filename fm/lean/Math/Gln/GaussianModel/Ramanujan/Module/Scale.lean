import Gln.GaussianModel.Ramanujan.Module.ProductOfLines.Defs
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits Real Lines

structure Scale (r : ℕ) where
  ε : ℝ
  pos : 0 < ε
  le : ε ≤ 1 / 10
  b₀ : ℤ
  v : ℕ

namespace Scale
variable {r : ℕ} (s : Scale r)

def half (r : ℕ) (ε : ℝ) : ℕ := ⌊512 * r * (r + 1) / ε ^ 2⌋₊ + 1

def reach (r : ℕ) (ε : ℝ) : ℕ := 2 * half r ε + r

def b₁ : ℤ := s.b₀ + reach r s.ε * (s.v + 1)

def far : ℤ := s.b₀ + 2 * half r s.ε * (s.v + 1)

theorem le_far : s.b₀ ≤ s.far := le_add_of_nonneg_right (by positivity)

theorem far_le : s.far + r ≤ s.b₁ := by simp only [far, b₁, reach]; push_cast; nlinarith [Int.natCast_nonneg (r * s.v)]

def point : UpperHalfPlane := ⟨⟨s.b₀ + half r s.ε * (s.v + 1), 64 * (r + 1) * (s.v + 1) / s.ε⟩, by have := s.pos; dsimp; positivity⟩

def lines (R : Type) [Ring R] [BigLength R] : Stability ((Axes.lines r).Mod R) := stab r R s.point

private theorem arg_lt {w : ℂ} (re : half r s.ε * (s.v + 1) ≤ w.re) (im : w.im = s.point.im) : r * w.arg < s.ε / 8 := by
  have e := s.pos
  have p : 0 < w.re := lt_of_lt_of_le (by unfold half; positivity) re
  have l := le_tan (Complex.arg_nonneg_iff.2 (im ▸ s.point.im_pos.le)) (Complex.arg_lt_pi_div_two_iff.2 (.inl p))
  have h : 512 * r * (r + 1) / s.ε ^ 2 < half r s.ε := by simpa [half] using Nat.lt_floor_add_one _
  replace re := (mul_lt_mul_of_pos_right h (by positivity)).trans_le re
  grw [l, Complex.tan_arg, im, ← mul_div_assoc, div_lt_iff₀ p]
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left re (by positivity))
  show r * (64 * (r + 1) * (s.v + 1) / s.ε) = _
  field_simp; ring

variable {R : Type} [Ring R] [BigLength R] {j : ℤ} {θ : ℝ}

theorem below_of_box {E : (Axes.lines r).Mod R} (h : BoxCohomologyVanishesAbove s.b₀ j E.obj) (l : j * π + s.ε / 8 ≤ θ := by angles) : (s.lines R).below θ E :=
  h.below (by linarith [s.arg_lt (w := s.point - s.b₀) (by simp [point]) (by simp)])

theorem upper_of_box {X : (Axes.lines r).Large R} (h : BoxCohomologyVanishesBelow s.far j X) (l : θ ≤ j * π - s.ε / 8 := by angles) : (s.lines R).Upper θ X := by
  have := s.arg_lt (w := starRingEnd ℂ (1 + s.far - s.point)) (by simp [point, far]; linarith) (by simp)
  rw [Complex.arg_conj, ite_eq_right (by simp [Complex.arg_eq_pi_iff, s.point.im_ne_zero])] at this
  exact h.upper (by linarith)

theorem turns_twist (R : Type) [Ring R] [BigLength R] {a : Fin r → ℤ} {M : ℕ} (h : ∀ i, |a i| ≤ M) :
    (s.lines R).Turns (s.lines R).toSlicing (FinPart.map ((Axes.lines r).twist R a)).obj (s.ε / 16 * (M / (s.v + 1))) := by
  have e := s.pos
  have l : ∑ i, |(a i : ℝ)| ≤ (r + 1) * M :=
    (Finset.sum_le_sum (g := fun _ => (M : ℝ)) fun i _ => mod_cast h i).trans (by simp [add_mul])
  refine (Lines.turns_twist s.point a).mono ?_
  show _ / (64 * (r + 1) * (s.v + 1) / s.ε) ≤ _
  grw [l]; apply le_of_eq; field_simp; ring

theorem turns_diagonal (R : Type) [Ring R] [BigLength R] {n : ℤ} (h : |n| ≤ s.v) :
    (s.lines R).Turns (s.lines R).toSlicing (FinPart.map ((Axes.lines r).twist R (n • 1))).obj (s.ε / 16) :=
  (s.turns_twist R (M := s.v) (by simp [h])).mono (mul_le_of_le_one_right (by linarith [s.pos]) (div_le_one_of_le₀ (by simp) (by positivity)))

theorem turns_lines (R : Type) [Ring R] [BigLength R] {n : ℤ} (h : |n| ≤ s.v) :
    (s.lines R).Turns (s.lines R).toSlicing (FinPart.map ((Axes.lines r).twist R (n • 1))).obj s.ε :=
  (s.turns_diagonal R h).mono (by linarith [s.pos])

def cost : ℝ := 2 / (1 - cos (s.ε / 8))

theorem cos_lt_one : 0 < 1 - cos (s.ε / 8) := by
  simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl (show s.ε / 8 ≤ π by linarith [s.le, two_le_pi]) (by linarith [s.pos])

theorem cost_one_le_constant : 1 ≤ s.cost := (one_le_div s.cos_lt_one).2 (by linarith [neg_one_le_cos (s.ε / 8)])

variable {A B C : (Axes.lines r).Mod R} {τ : Stability ((Axes.lines r).Mod R)}

theorem mass_lo_ext (t : IsExt A B C) (a b : ℝ) (l : b + s.ε / 8 ≤ a := by angles) :
    τ.mass (τ.lo b B) ≤ s.cost * (τ.mass (τ.lo a A) + τ.mass (τ.lo a C)) := by
  rw [cost, div_mul_eq_mul_div, le_div_iff₀' s.cos_lt_one]
  exact τ.mass_lo_ext t ⟨by linarith [s.pos], by linarith [s.le, two_le_pi]⟩ l

theorem mass_hi_ext (t : IsExt A B C) (a b : ℝ) (l : a + s.ε / 8 ≤ b := by angles) :
    τ.mass (τ.hi b B) ≤ s.cost * (τ.mass (τ.hi a A) + τ.mass (τ.hi a C)) := by
  rw [cost, div_mul_eq_mul_div, le_div_iff₀' s.cos_lt_one]
  exact τ.mass_hi_ext t ⟨by linarith [s.pos], by linarith [s.le, two_le_pi]⟩ l

end Scale
end RamanujanBound
