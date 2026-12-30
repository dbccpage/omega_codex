import Gln.Reciprocity.FontaineMazur.Primes.Main

noncomputable section

open Finset Real

namespace FontaineMazurTheory.Fibres

open Primes

structure Spread (ε x₀ : ℝ) : Prop where
  sum_le : ∀ {s : Finset ℕ} {u v : ℝ}, x₀ ≤ u → u ≤ v → (∀ p ∈ s, p.Prime ∧ u ≤ log p ∧ log p ≤ v) →
    ∑ p ∈ s, log p / p ≤ v - u + ε
  le_sum : ∀ {s : Finset ℕ} {u v : ℝ}, x₀ ≤ u → u ≤ v → (∀ p : ℕ, p.Prime → u < log p → log p < v → p ∈ s) →
    v - u - ε ≤ ∑ p ∈ s, log p / p

theorem exists_spread : ∃ C > (0 : ℝ), ∀ {ε x₀ : ℝ}, 0 < ε → (C / ε) ^ 20 ≤ exp x₀ → Spread ε x₀ := by
  obtain ⟨A, hA, up⟩ := hasDensity_one.sum_le
  obtain ⟨B, hB, low⟩ := hasDensity_one.le_sum
  refine ⟨A + B, by positivity, fun {ε x₀} pos le => ?_⟩
  have small : ∀ u ≥ x₀, (A + B) * exp u ^ (-(1 / 20) : ℝ) ≤ ε := fun u hu => by
    have : (A + B) / ε ≤ exp u ^ (1 / 20 : ℝ) := by
      refine le_of_pow_le_pow_left₀ (n := 20) (by norm_num) (by positivity) (le.trans ?_)
      rw [← exp_mul, ← exp_nat_mul, exp_le_exp]
      push_cast
      linarith
    rwa [rpow_neg (exp_pos u).le, ← div_eq_mul_inv, div_le_comm₀ (by positivity) pos]
  constructor <;> intro s u v hu huv hs
  · have := up s (exp u) (exp v) (exp_pos u) (exp_le_exp.2 huv) fun p hp => mem_between_exp.2 (hs p hp)
    simp only [mul_one, one_mul, ← exp_sub, log_exp] at this
    nlinarith [small u hu, rpow_pos_of_pos (exp_pos u) (-(1 / 20))]
  · have := low s (exp u) (exp v) (exp_pos u) (exp_le_exp.2 huv) fun p hp h h' =>
      hs p hp ((lt_log_iff_exp_lt (mod_cast hp.pos)).2 h) ((log_lt_iff_lt_exp (mod_cast hp.pos)).2 h')
    simp only [mul_one, one_mul, ← exp_sub, log_exp] at this
    nlinarith [small u hu, rpow_pos_of_pos (exp_pos u) (-(1 / 20))]

theorem eventually_spread {ε : ℝ} (pos : 0 < ε) : ∀ᶠ x₀ in Filter.atTop, Spread ε x₀ := by
  obtain ⟨C, -, h⟩ := exists_spread
  exact (tendsto_exp_atTop.eventually_ge_atTop _).mono fun _ => h pos

namespace Spread

variable {ε x₀ : ℝ} (h : Spread ε x₀) {s : Finset ℕ}
include h

theorem nonneg : 0 ≤ ε := by simpa using h.sum_le (s := ∅) le_rfl le_rfl (by simp)

theorem mono {ε' x₁ : ℝ} (le : ε ≤ ε') (le' : x₀ ≤ x₁) : Spread ε' x₁ :=
  ⟨fun a b c => by linarith [h.sum_le (le'.trans a) b c], fun a b c => by linarith [h.le_sum (le'.trans a) b c]⟩

theorem sum_near_le {J : Finset ℝ} {r x : ℝ} (hr : 0 ≤ r)
    (hs : ∀ p ∈ s, p.Prime ∧ x₀ ≤ log p ∧ ∃ t ∈ J, |x - log p - t| ≤ r) :
    ∑ p ∈ s, log p / p ≤ #J * (2 * r + ε) := by
  choose! prime far t mem near using hs
  rw [← sum_fiberwise_of_maps_to mem, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun a _ => ?_
  refine (h.sum_le (u := max x₀ (x - a - r)) (v := max x₀ (x - a - r) + 2 * r) (le_max_left _ _)
    (by linarith) fun p hp' => ?_).trans_eq (by ring)
  obtain ⟨hp, rfl⟩ := mem_filter.1 hp'
  have := abs_le.1 (near p hp)
  exact ⟨prime p hp, max_le (far p hp) (by linarith), by linarith [le_max_right x₀ (x - t p - r)]⟩

end Spread

end FontaineMazurTheory.Fibres
