import Gln.Reciprocity.FontaineMazur.Traces.Size.Main
import Gln.Reciprocity.FontaineMazur.Traces.Poles.Shifts
import Gln.Reciprocity.FontaineMazur.Traces.Poles.HiddenShifts

noncomputable section

open Finset Real Filter PadicInt
open scoped Pointwise

namespace FontaineMazurTheory.Traces.Rep

variable {R : Rep} {C D : ℕ} {ε X : ℝ}

theorem RarePoles.eq_zero (P : R.RarePoles D ε X) (hε : ε ≤ 1 / 2) (t : Finset P.primes)
    (many : Fintype.card P.primes < 2 * #t) (c : P.ι → ℤ) (hc : ∀ j, |(c j : ℝ)| ≤ P.B)
    (h : ∀ p ∈ t, R.trace p 1 * ∑ j, c j • P.μ j ∈ P.regular p) : c = 0 := by
  refine independentUpTo P.independent _ c hc (by_contra fun ne => ?_)
  have few : #t ≤ ε * #P.primes := by
    refine le_trans (Nat.cast_le.2 ?_) (P.cancels _ ⟨c, rfl, hc⟩ ne)
    refine card_le_card_of_injOn _ (fun p hp => ?_) Subtype.val_injective.injOn
    simpa only [coe_filter, Set.mem_setOf_eq] using ⟨p.2, h p hp⟩
  rw [Fintype.card_coe] at many
  rify at many
  nlinarith [(#P.primes).cast_nonneg (α := ℝ)]

theorem RarePoles.nonempty_hiddenShifts (P : R.RarePoles D (1 / (22 * C)) X) (pos : 0 < C) (hX : 7 ≤ X)
    (loglog : 1 ≤ log (log X)) (short : 6 * (log X ^ D) ^ C ≤ X) (deep : log (log X ^ D) ^ C ≤ log X)
    (far : C * (2 * D + 1) ≤ log X) : Nonempty (R.HiddenShifts C) := by
  have hC : (1 : ℝ) ≤ C := mod_cast pos
  have hL : 0 < log X := log_pos (by linarith)
  have hN : (0 : ℝ) < #P.primes := hL.trans_le P.le_card
  have nonempty : P.primes.Nonempty := card_pos.1 (mod_cast hN)
  have := nonempty.to_subtype
  have hY : 1 ≤ X ^ D := one_le_pow₀ (by linarith)
  have hℓ : 1 / 2 ≤ log R.ℓ := le_trans (by linarith [log_two_gt_d9])
    (log_le_log two_pos (mod_cast R.prime.out.two_le))
  have hε : 1 / (22 * C : ℝ) ≤ 1 / C := by gcongr; linarith
  have count : 22 * C * #P.primes ≤ log P.B := by
    rw [← le_div_iff₀' (by positivity), ← one_div_mul_eq_div _ (log P.B)]
    exact (le_mul_of_one_le_right hN.le loglog).trans P.card_le
  have shifts := Poles.eventually_exists_shifts (fun p : P.primes => R.trace p 1) (P.regular ·) P.small hY
    (P.log_le.trans (pow_le_pow_left₀ hL.le (log_le_self (by linarith)) _))
    (fun p j => ⟨p, j, (P.mem p p.2).1, by nlinarith [(P.mem p p.2).2.2], rfl⟩)
    (P.eq_zero (by gcongr; linarith))
  obtain ⟨ξ, shifts, ⟨t, -, digits⟩, hm, hm'⟩ := (shifts.and
    ((Digits.eventually_exists_isShort_of_le P.independent P.one_le).and
      ((Multipliers.eventually_le R.ℓ C).and (Multipliers.eventually_le R.ℓ (#P.primes * log R.ℓ))))).exists
  obtain ⟨k, lower, upper⟩ : ∃ k : ℕ, 8 * (X ^ D) ^ 2 * ξ.m ≤ k ∧ k < 8 * (X ^ D) ^ 2 * ξ.m + 1 :=
    ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  obtain ⟨S, hk, isShort⟩ := digits (k + t) (by omega)
  replace hk : S.k = k := by omega
  have tops : S.logCardTops = t * log R.ℓ := by simp [Digits.logCardTops, hk]
  have hd : (ξ.m : ℝ) ≤ Fintype.card P.ι * ξ.m :=
    le_mul_of_one_le_left (by positivity) (mod_cast Fintype.card_pos)
  have ht := isShort.le_logCardTops
  have ht₀ : 2 * ξ.m ≤ S.logCardTops := by nlinarith [log_nonneg P.one_le]
  have carries : 22 * (#P.primes * (Fintype.card P.ι * ξ.m)) ≤ S.logCardTops / C := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨e, enough, few⟩ : ∃ e : ℕ, 2 * S.logCardTops ≤ #P.primes * (e * log R.ℓ) ∧
      #P.primes * (e * log R.ℓ) ≤ 3 * S.logCardTops := by
    have h : 0 < #P.primes * log R.ℓ := by positivity
    have h₁ := Nat.le_ceil (2 * S.logCardTops / (#P.primes * log R.ℓ))
    have h₂ := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg zero_le_two S.logCardTops_nonneg) h.le)
    rw [div_le_iff₀ h] at h₁
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ h] at h₂
    exact ⟨⌈2 * S.logCardTops / (#P.primes * log R.ℓ)⌉₊, by linarith, by linarith⟩
  obtain ⟨u, unseen, collision⟩ := shifts _ S (lower.trans (by simp)) isShort (ZMod (R.ℓ ^ e))
    (by simpa using enough)
  have hY₂ : 1 ≤ (X ^ D) ^ 2 := one_le_pow₀ hY
  have keeps {a} (h : NearlyKeeps P.μ P.B (1 / (22 * C)) a) :=
    (h.mono hε isShort).trans_eq (one_div_mul_eq_div ..)
  refine ⟨{
    n := k + t, S, primes := P.primes, e, u, nonempty
    K := {u | ξ.length P.μ u ≤ 1 / P.B}
    Λ₀ := log X ^ D
    Λ := X * (X ^ D) ^ 2
    card_le := by linarith [P.log_le, log_nonneg P.one_le]
    pow_le := le_trans (by linarith) (le_mul_of_one_le_right (by linarith) hY₂)
    good p hp := (P.mem p hp).1
    large p hp := deep.trans (log_le_log (by linarith) (P.mem p hp).2.1)
    le_k := ?_
    le_logCardTops := by linarith
    level_le := ?_
    carry_one := by simpa using keeps P.keeps_one
    carry_trace q hq le := keeps (P.keeps q hq ?_)
    zero_mem := by simpa using isShort.pos.le
    carry_le := le_trans ?_ carries
    seeds_le := few
    unseen p := ?_
    collision_le := collision.trans (by grw [Fintype.card_coe, carries]) }⟩
  · grw [← hY₂] at lower
    rw [hk, ← Nat.cast_le (α := ℝ)]
    linarith
  · have h₁ := mul_le_mul_of_nonneg_left ht₀ (sq_nonneg (X ^ D))
    have h₂ := le_mul_of_one_le_left S.logCardTops_nonneg hY₂
    have h₃ := mul_le_mul_of_nonneg_left hℓ t.cast_nonneg
    have h₄ := mul_le_mul_of_nonneg_right hX (S.logCardTops_nonneg.trans h₂)
    push_cast
    linarith
  · refine (log_le_log (mod_cast hq.1.pos) le).trans ?_
    rw [← pow_mul, ← pow_succ', log_pow, log_pow]
    push_cast
    linarith [mul_le_mul_of_nonneg_right far hL.le]
  · grw [isShort.carry_le (K := {u | ξ.length P.μ u ≤ 1 / P.B}) zero_le_one fun _ h => h,
      log_le_self (by norm_num)]
    linarith [show (0 : ℝ) ≤ #P.primes * (Fintype.card P.ι * ξ.m) by positivity]
  · obtain ⟨s, light, regular⟩ := P.rare p p.2
    refine ⟨s, ((le_div_iff₀' hN).1 light).trans hε, fun q hq le out x => ?_⟩
    have le' : q ≤ X ^ 2 := by
      grw [le, (P.mem p p.2).2.2]
      linarith [mul_le_mul_of_nonneg_left short (show 0 ≤ X by linarith)]
    exact unseen p x _ (fun j => ⟨q, j, hq, le', rfl⟩) (regular q hq le' out)

variable (R) in
theorem eventually_isEmpty_rarePoles (bounded : R.BoundedConductor) (D : ℕ) :
    ∃ ε > 0, ∀ᶠ X : ℝ in atTop, IsEmpty (R.RarePoles D ε X) := by
  obtain ⟨C, empty, pos⟩ := ((R.eventually_isEmpty_hiddenShifts bounded).and (eventually_gt_atTop 0)).exists
  have slow (a : ℝ) (k : ℕ) : ∀ᶠ X : ℝ in atTop, a * log X ^ k ≤ X := by
    filter_upwards [((isLittleO_pow_log_id_atTop (n := k)).const_mul_left a).eventuallyLE,
      eventually_ge_atTop 0] with X h hX
    exact (le_abs_self _).trans (h.trans_eq (abs_of_nonneg hX))
  refine ⟨1 / (22 * C), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 7, (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1,
    slow 6 (D * C), tendsto_log_atTop.eventually (slow (D ^ C) C),
    tendsto_log_atTop.eventually_ge_atTop (C * (2 * D + 1) : ℝ)] with X h₁ h₂ h₃ h₄ h₅
  exact ⟨fun P => (P.nonempty_hiddenShifts pos h₁ h₂ (by rwa [← pow_mul]) (by rwa [log_pow, mul_pow]) h₅).elim
    empty.false⟩

theorem BoundedConductor.smallTraces (bounded : R.BoundedConductor) : R.SmallTraces := by
  by_contra large
  obtain ⟨D, often⟩ := bounded.frequently_rarePoles large
  obtain ⟨ε, hε, never⟩ := R.eventually_isEmpty_rarePoles bounded D
  exact often ε hε (never.mono fun _ => not_nonempty_iff.2)

end FontaineMazurTheory.Traces.Rep
