import Gln.Reciprocity.FontaineMazur.Traces.Torus.GenericMultipliers
import Gln.Reciprocity.FontaineMazur.Traces.Digits

noncomputable section

open Finset Real Filter PadicInt
open scoped BigOperators Pointwise

namespace FontaineMazurTheory.Traces.Digits

open Torus Multipliers

variable {ℓ n : ℕ} [hℓ : Fact ℓ.Prime] {κ κ' : Type*} [Fintype κ] [Fintype κ'] {μ : κ → ℤ_[ℓ]}
  {B L x : ℝ} {S : Digits ℓ n} {ξ : Multipliers ℓ} {a : ℤ_[ℓ]} {K : Set (ZMod (ℓ ^ n))}

structure IsShort (S : Digits ℓ n) (ξ : Multipliers ℓ) (μ : κ → ℤ_[ℓ]) (B : ℝ) : Prop where
  one_le : 1 ≤ B
  independent : LinearIndependent ℤ μ
  isGeneric : ξ.IsGeneric (boundedSpan μ B) (n - S.k)
  length_le : ∀ u ∈ S.set, ξ.length μ u ≤ 1 / B
  le_logCardTops : Fintype.card κ * ξ.m * (log B + 2) ≤ S.logCardTops
  logCardTops_le : S.logCardTops ≤ Fintype.card κ * ξ.m * (log B + 3)

theorem eventually_exists_isShort_of_le [Nonempty κ] (indep : LinearIndependent ℤ μ) (hB : 1 ≤ B) :
    ∀ᶠ ξ in generic ℓ, ∃ t : ℕ, t * log ℓ ≤ Fintype.card κ * ξ.m * (log B + 3) ∧
      ∀ n ≥ t, ∃ S : Digits ℓ n, S.k + t = n ∧ S.IsShort ξ μ B := by
  filter_upwards [eventually_isGeneric μ hB, eventually_le ℓ (log ℓ)] with ξ gen large
  have pos : 0 < log ℓ := log_pos (mod_cast hℓ.out.one_lt)
  have := log_nonneg hB
  obtain ⟨t, lower, upper⟩ : ∃ t : ℕ, Fintype.card κ * ξ.m * (log B + 2) ≤ t * log ℓ ∧
      t * log ℓ ≤ Fintype.card κ * ξ.m * (log B + 3) := by
    refine ⟨⌈Fintype.card κ * ξ.m * (log B + 2) / log ℓ⌉₊, (div_le_iff₀ pos).1 (Nat.le_ceil _), ?_⟩
    refine (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le pos.le).trans ?_
    have : (1 : ℝ) ≤ Fintype.card κ := mod_cast Fintype.card_pos
    rw [add_mul, div_mul_cancel₀ _ pos.ne']
    nlinarith
  refine ⟨t, upper, fun n le => ?_⟩
  have gen' : ξ.IsGeneric (boundedSpan μ B) (n - (n - t)) := by
    rw [Nat.sub_sub_self le]; exact gen t lower
  obtain ⟨S, hk, sub⟩ := exists_subset (ℓ := ℓ) (Nat.sub_le n t) (T := {u | ξ.length μ u ≤ 1 / B})
    (by simpa using zero_le_one.trans hB) fun u => by
      obtain ⟨z, hz, near⟩ := gen'.exists_near (independentUpTo indep B)
        (Ideal.mem_span_singleton_self _) (by linarith) fun j => ξ.point (toZModPow n (μ j) * u)
      refine ⟨u - z, ?_, by simpa [Ideal.mem_span_singleton] using hz⟩
      rw [Set.mem_setOf_eq, map_sub_rev, length_apply]
      simpa only [mul_sub, map_sub, Pi.sub_apply] using near
  have e : S.logCardTops = t * log ℓ := by simp [logCardTops, hk, le]
  exact ⟨S, by omega, hB, indep, hk ▸ gen', sub, e ▸ lower, e ▸ upper⟩

theorem eventually_exists_isShort [Nonempty κ] (indep : LinearIndependent ℤ μ) (hB : 1 ≤ B) :
    ∀ᶠ ξ in generic ℓ, ∀ n : ℕ, Fintype.card κ * ξ.m * (log B + 3) ≤ n * log ℓ →
      ∃ S : Digits ℓ n, S.IsShort ξ μ B := by
  filter_upwards [eventually_exists_isShort_of_le indep hB] with ξ ⟨t, le, h⟩ n hn
  have : (t : ℝ) ≤ n := le_of_mul_le_mul_right (le.trans hn) (log_pos (mod_cast hℓ.out.one_lt))
  exact (h n (mod_cast this)).imp fun _ h => h.2

namespace IsShort

variable (h : S.IsShort ξ μ B)

include h

theorem pos : 0 < B := zero_lt_one.trans_le h.one_le

theorem length_low_le (u) : ξ.length μ (S.low u) ≤ 1 / B := h.length_le _ (S.low_mem u)

theorem length_diff_le {u} (hu : u ∈ S.diff) : ξ.length μ u ≤ 2 / B := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hu
  exact (map_sub_le_add _ _ _).trans
    ((add_le_add (h.length_le a ha) (h.length_le b hb)).trans_eq (by ring))

theorem length_diff_add_diff_le {u} (hu : u ∈ S.diff + S.diff) : ξ.length μ u ≤ 4 / B := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hu
  exact (map_add_le_add _ _ _).trans
    ((add_le_add (h.length_diff_le ha) (h.length_diff_le hb)).trans_eq (by ring))

theorem length_carries_le (hK : ∀ u ∈ K, ξ.length μ u ≤ x / B) {z} (hz : z ∈ S.carries K) :
    ξ.length μ z ≤ (x + 4) / B := by
  obtain ⟨-, a, ha, b, hb, rfl⟩ := hz
  exact (map_add_le_add _ _ _).trans
    ((add_le_add (h.length_diff_add_diff_le ha) (hK b hb)).trans_eq (by ring))

theorem log_ncard_le (hx : 0 ≤ x) (hK : ∀ z ∈ K, z ∈ S.primePowerIdeal₂ ∧ ξ.length μ z ≤ x / B) :
    log K.ncard ≤ Fintype.card κ * ξ.m * (5 + log (x + 1)) := by
  have := h.isGeneric.log_ncard_le (independentUpTo h.independent B) (S.mem_primePowerIdeal_iff_pow_dvd.2 dvd_rfl) h.pos hx hK
  rw [S.log_card_highDigitSet] at this
  linarith [h.logCardTops_le]

theorem carry_le (hx : 0 ≤ x) (hK : ∀ u ∈ K, ξ.length μ u ≤ x / B) :
    S.carry K ≤ Fintype.card κ * ξ.m * (5 + log (x + 5)) := by
  rw [show x + 5 = x + 4 + 1 by ring]
  exact h.log_ncard_le (by linarith) fun z hz => ⟨hz.1, h.length_carries_le hK hz⟩

theorem carry_diff_le : S.carry S.diff ≤ Fintype.card κ * ξ.m * 7 := by
  refine (h.carry_le zero_le_two fun _ => h.length_diff_le).trans ?_
  gcongr
  linarith [log_le_two (x := 2 + 5) (by norm_num) (by norm_num)]

theorem carry_smul_le [Nonempty κ] {ν : κ' → ℤ_[ℓ]} (indep : LinearIndependent ℤ ν)
    (card : Fintype.card κ' ≤ Fintype.card κ) (hL : 1 ≤ L) (mem : ∀ j, ν j ∈ boundedSpan μ L)
    (mem' : ∀ j, a * ν j ∈ boundedSpan μ L) : S.carry (toZModPow n a • S.diff) ≤
      ξ.m * ((Fintype.card κ - Fintype.card κ') * log B +
        Fintype.card κ * (7 + log (Fintype.card κ * L))) := by
  have one : (1 : ℝ) ≤ Fintype.card κ := mod_cast Fintype.card_pos
  have hB := h.pos
  have gen := h.isGeneric.mono <| (boundedSpan_subset (B := B / (Fintype.card κ * L)) mem).trans <|
    boundedSpan_mono <| by field_simp; exact mod_cast card
  have le := gen.log_ncard_le (independentUpTo indep _) (S.mem_primePowerIdeal_iff_pow_dvd.2 dvd_rfl) (by positivity)
    (x := 6) (by norm_num) (K := S.carries (toZModPow n a • S.diff)) <| by
      rintro _ ⟨top, u, hu, _, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨top, (map_add_le_add _ _ _).trans ?_⟩
      simp only [smul_eq_mul, length_mul, mul_comm _ a]
      grw [ξ.length_le_of_mem (by linarith) mem, ξ.length_le_of_mem (by linarith) mem',
        h.length_diff_add_diff_le hu, h.length_diff_le hv]
      field_simp
      norm_num
  rw [S.log_card_highDigitSet, log_div hB.ne' (by positivity)] at le
  have nonneg := log_nonneg (one_le_mul_of_one_le_of_one_le one hL)
  have : Fintype.card κ' * ξ.m * (2 + log (6 + 1) + log (Fintype.card κ * L)) ≤
      Fintype.card κ * ξ.m * (2 + 2 + log (Fintype.card κ * L)) := by
    gcongr
    exact log_le_two (by norm_num) (by norm_num)
  rw [carry]
  linarith [h.logCardTops_le]

theorem le_spread (ha : ∀ y ∈ boundedSpan μ B, a * y ∈ boundedSpan μ B → y = 0)
    (gen : ξ.IsGeneric (boundedSpan (Sum.elim μ fun i => μ i * a) B) n) :
    Fintype.card κ * ξ.m * (log B - 11) ≤ S.spread (toZModPow n a) S := by
  have hB := h.pos
  have le := IsGeneric.log_ncard_le (n := n) (k := 0) (T := ⊤) gen
    ((independentUpTo h.independent B).sumElim ha) trivial hB zero_le_two
    (K := {z ∈ S.diff | toZModPow n a * z ∈ S.diff}) fun z hz => ⟨trivial, by
      have h1 := mul_le_mul_of_nonneg_left (h.length_diff_le hz.1) (Fintype.card κ).cast_nonneg
      have h2 := mul_le_mul_of_nonneg_left (h.length_diff_le hz.2) (Fintype.card κ).cast_nonneg
      rw [length_mul] at h2
      rw [length_apply, Fintype.card_mul_expect] at h1 h2
      rw [length_apply, Fintype.expect_eq_sum_div_card, Fintype.sum_sum_type]
      refine div_le_of_le_mul₀ (by positivity) (by positivity) ((add_le_add h1 h2).trans_eq ?_)
      rw [Fintype.card_sum, Nat.cast_add]; ring⟩
  rw [Nat.card_congr Submodule.topEquiv.toEquiv, Nat.card_zmod, Nat.cast_pow, log_pow,
    Fintype.card_sum, Nat.cast_add] at le
  grw [log_le_two (x := 2 + 1) (by norm_num) (by norm_num)] at le
  have := h.logCardTops_le
  rw [logCardTops] at this
  rw [spread]
  linarith

end IsShort

theorem eventually_exists_le_spread [Nonempty κ] (indep : LinearIndependent ℤ μ) (hB : 1 ≤ B)
    (ha : ∀ y ∈ boundedSpan μ B, a * y ∈ boundedSpan μ B → y = 0) :
    ∀ᶠ ξ in generic ℓ, ∃ (n : ℕ) (S : Digits ℓ n), n = 2 * S.k ∧ S.logCardTops = S.k * log ℓ ∧
      S.IsShort ξ μ B ∧ Fintype.card κ * ξ.m * (log B - 11) ≤ S.spread (toZModPow n a) S := by
  filter_upwards [eventually_exists_isShort_of_le indep hB,
    eventually_isGeneric (Sum.elim μ fun i => μ i * a) hB] with ξ ⟨t, _, ex⟩ gen
  obtain ⟨S, e, h⟩ := ex (2 * t) (by omega)
  have hk : S.k = t := by omega
  have tops : S.logCardTops = t * log ℓ := by rw [logCardTops, hk]; push_cast; ring
  refine ⟨_, S, by omega, by rw [tops, hk], h, h.le_spread ha (gen _ ?_)⟩
  rw [Fintype.card_sum]
  push_cast
  linarith [h.le_logCardTops]

end FontaineMazurTheory.Traces.Digits
