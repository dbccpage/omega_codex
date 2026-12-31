import Gln.Reciprocity.FontaineMazur.Traces.Readings.SmallCarries

open PadicInt Real
open scoped Pointwise

namespace FontaineMazurTheory.Traces.Rep

theorem BoundedConductor.spread_le_half {R : Rep} (h : R.BoundedConductor) :
    ∃ C : ℕ, ∀ Λ : ℕ, C < Λ → ∃ k₀, ∀ {n} (S : Digits R.ℓ n), k₀ ≤ S.k → n = 2 * S.k →
      S.carry S.diff ≤ S.logCardTops / Λ ^ C →
      (∀ p, R.Good p → p ≤ Λ ^ C →
        S.carry (toZModPow n (R.trace p 1) • S.diff) ≤ S.logCardTops / Λ ^ C) →
      ∀ q j, R.Good q → 1 ≤ j → q ^ j ≤ 2 ^ Λ →
        S.spread (toZModPow n (R.trace q j)) S ≤ S.logCardTops / 2 := by
  obtain ⟨γ, levels⟩ := h
  obtain ⟨C, flat⟩ := R.spread_le
  obtain ⟨C', big⟩ : ∃ C', C + ⌈γ⌉₊ + ⌈log R.ℓ⌉₊ + 8 ≤ C' := ⟨_, le_rfl⟩
  refine ⟨C', fun Λ lt => ⟨C + Λ ^ C, fun {n} S hk hn one carries q j hq _ le => ?_⟩⟩
  have eight : (8 : ℝ) ≤ Λ := mod_cast by omega
  have hn' : (n : ℝ) = 2 * S.k := mod_cast hn
  have k0 := S.k.cast_nonneg (α := ℝ)
  have tops : S.logCardTops = S.k * log R.ℓ := by rw [Digits.logCardTops, hn']; ring
  have small : S.logCardTops / Λ ^ C' ≤ n / Λ ^ C := by
    have pow : (Λ : ℝ) ^ (C + 1) ≤ Λ ^ C' := pow_le_pow_right₀ (by linarith) (by omega)
    grw [S.logCardTops_le, show log R.ℓ ≤ Λ from Nat.ceil_le.1 (by omega), ← pow, pow_succ]
    exact le_of_eq (by field_simp)
  have hC : C ≤ S.k := le_of_add_le_left hk
  refine (flat (Λ := Λ) S (levels n) (mod_cast by omega) (Nat.ceil_le.1 (by omega)) hC (by omega)
    (mod_cast (le_of_add_le_right hk).trans S.le) (one.trans small)
    (fun p hp le => (carries p hp ?_).trans small) q j hq ?_).trans ?_
  · exact le_trans (b := Λ ^ C) (mod_cast le) (Nat.pow_le_pow_right (by omega) (by omega))
  · have le : (q : ℝ) ^ j ≤ 2 ^ Λ := mod_cast le
    grw [log_le_log (pow_pos (Nat.cast_pos.2 hq.1.pos) j) le, log_pow, log_two_lt_d9]
    linarith
  · have : (2 : ℝ) ≤ R.ℓ := mod_cast R.prime.out.two_le
    grw [tops, ← eight, ← this, ← log_two_gt_d9]
    linarith

end FontaineMazurTheory.Traces.Rep
