import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace RankTwoForms.Mass.Volumes
open Finset Real

structure Profile (m D : ℝ) (h h' : ℝ → ℝ) : Prop where
  pos : 0 < m
  lower {Λ} : 0 ≤ Λ → min m Λ ≤ h' Λ
  sub {Λ} : 0 ≤ Λ → h' Λ ≤ h Λ
  le {Λ} : 0 ≤ Λ → h Λ ≤ Λ
  sq {Λ} : 0 ≤ Λ → h Λ ^ 2 ≤ D * Λ
  mono {Λ Λ'} : 0 ≤ Λ → Λ ≤ Λ' → h Λ - h' Λ ≤ h Λ' - h' Λ'

variable {α : Type} [Fintype α] {w μ f : α → ℝ} {h h' : ℝ → ℝ} {m D K c d t δ ν Λ L : ℝ}

structure Concentrated (K : ℝ) (w μ : α → ℝ) : Prop where
  one_lt : 1 < K
  pos (a) : 0 ≤ w a ∧ 0 < μ a
  sum : ∑ a, w a = 1
  log : ∑ a, w a * |log (μ a)| ≤ log K / 100

theorem Concentrated.sum_le (r : Concentrated K w μ) (p : 0 ≤ d) (all : ∀ a, f a ≤ c + d) (most : ∀ a, K⁻¹ ≤ μ a → μ a ≤ K → f a ≤ c) :
    ∑ a, w a * f a ≤ c + d / 100 := by
  have k := log_pos r.one_lt
  have k0 := one_pos.trans r.one_lt
  have this (a) : f a ≤ c + d / Real.log K * |Real.log (μ a)| := by
    obtain l | l := le_total (Real.log K) |Real.log (μ a)|
    · grw [← l, all, div_mul_cancel₀ _ k.ne']
    · rw [abs_le, ← log_inv, log_le_log_iff (r.pos a).2 k0, log_le_log_iff (inv_pos.2 k0) (r.pos a).2] at l
      exact le_add_of_le_of_nonneg (most a l.1 l.2) (by positivity)
  refine (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (this a) (r.pos a).1).trans ?_
  simp only [mul_add, sum_add_distrib, ← sum_mul, mul_left_comm (w _), ← mul_sum, r.sum]
  grw [r.log]; apply le_of_eq; field_simp

namespace Profile
variable (H : Profile m D h h')
include H

theorem nonneg (l : 0 ≤ Λ) : 0 ≤ h' Λ := (le_min H.pos.le l).trans (H.lower l)

theorem mul_le (p : 0 < t) (l : 0 ≤ Λ) (c0 : 0 ≤ c) (b : D * Λ * t ≤ c ^ 2) : t * h (Λ / t) ≤ c := by
  refine le_of_sq_le_sq (le_trans ?_ b) c0
  grw [mul_pow, H.sq (by positivity)]; apply le_of_eq; field_simp

variable (r : Concentrated K w μ)
include r

theorem le_mean (p : 0 ≤ ν) (l : ν ≤ K⁻¹ * m) : 99 / 100 * ν ≤ ∑ a, w a * (μ a * h (ν / μ a)) := by
  have z (a) := div_nonneg p (r.pos a).2.le
  have := r.sum_le (f := fun a => -(μ a * h (ν / μ a))) (c := -ν) p
    (fun a => by simpa using mul_nonneg (r.pos a).2.le ((H.nonneg (z a)).trans (H.sub (z a)))) fun a b _ => by
      rw [neg_le_neg_iff, ← div_le_iff₀' (r.pos a).2]
      refine (le_min ((div_le_iff₀' (r.pos a).2).2 ?_) le_rfl).trans ((H.lower (z a)).trans (H.sub (z a)))
      exact l.trans (mul_le_mul_of_nonneg_right b H.pos.le)
  simp only [mul_neg, sum_neg_distrib] at this
  linarith

theorem mean_le (d : 0 ≤ D) (p : 0 ≤ Λ) (l : 400 * D * K ≤ Λ) : ∑ a, w a * (μ a * h (Λ / μ a)) ≤ Λ / 20 + Λ / 100 :=
  r.sum_le p (fun a => le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀' (r.pos a).2).1 (H.le (div_nonneg p (r.pos a).2.le))))
    fun a _ b => H.mul_le (r.pos a).2 p (by positivity) (by grw [b]; linear_combination Λ / 400 * l)

theorem mean_sub_le (d : 0 ≤ D) (p : 0 ≤ Λ) (e : 0 ≤ δ) (q : 0 < L) (l : D * Λ ^ 2 ≤ δ ^ 2 * L ∨ K * Λ ≤ δ * L ∧ ∀ t ≥ 0, h t ≤ h' t + K) :
    ∑ a, w a * (μ a * h (Λ / μ a)) - ∑ a, w a * (μ a * h' (Λ / μ a)) ≤ Λ / m * (h L - h' L) + δ := by
  have m0 := H.pos
  have g := sub_nonneg.2 (H.sub q.le)
  have this (a) : μ a * (h (Λ / μ a) - h' (Λ / μ a)) ≤ Λ / m * (h L - h' L) + δ := by
    have u := (r.pos a).2
    have z := div_nonneg p u.le
    obtain b | b := le_total (Λ / μ a) m
    · grw [H.le z, ← H.lower z, min_eq_right b, sub_self, mul_zero]; positivity
    obtain c | c := le_total (Λ / μ a) L
    · grw [H.mono z c, (le_div_comm₀ m0 u).1 b]; simpa
    refine le_add_of_nonneg_of_le (by positivity) ?_
    obtain ⟨l, b⟩ | l := l.symm
    · have := one_pos.trans r.one_lt
      grw [b _ z, add_sub_cancel_left, (le_div_comm₀ q u).1 c, div_mul_eq_mul_div, div_le_iff₀ q]; linarith
    · refine le_trans ?_ (H.mul_le u p e ?_)
      · grw [← H.nonneg z, sub_zero]
      · grw [(le_div_comm₀ q u).1 c, ← mul_div_assoc, div_le_iff₀ q]; linarith
  simpa [mul_sub] using r.sum_le le_rfl (fun a => (this a).trans (add_zero _).ge) fun a _ _ => this a

end Profile
end RankTwoForms.Mass.Volumes
