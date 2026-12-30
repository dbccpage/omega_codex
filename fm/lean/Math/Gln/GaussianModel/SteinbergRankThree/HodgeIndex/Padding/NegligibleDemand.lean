import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

namespace SteinbergRankThree.Hodge.Pads
open Filter Topology

structure IsCutPredicate (P : ℕ → ℕ → ℝ → Prop) : Prop where
  mono {m n n' σ τ} : P m n σ → n ≤ n' → τ ≤ σ → P m n' τ
  zero (m n) : P m n 0
  full (m) : P m m 1
  words {m m' n n' s s' c t} : P m n s → P m (n + n') s' → P m' 0 c → P m' n' t → 0 ≤ c → c ≤ t → P (m + m') (n + n') (s * (t - c) + s' * c)

namespace IsCutPredicate
variable {P : ℕ → ℕ → ℝ → Prop} (h : IsCutPredicate P) {m n : ℕ} {c δ t : ℝ}
include h

theorem blocks (x : P m 0 c) (y : P m n (1 - δ)) (c0 : 0 ≤ c) (d : 0 ≤ δ) (l : c ≤ 1 - δ) (k a : ℕ) :
    P (k * m) (a * n) (1 - k * δ - (2 - c) ^ k / 2 ^ a) := by
  have two : 1 ≤ 2 - c := by linarith
  induction k generalizing a with
  | zero => simpa using h.mono (h.full 0) (Nat.zero_le _) (sub_le_self 1 (by positivity))
  | succ k ih =>
    obtain _ | a := a
    · exact h.mono (h.zero _ _) le_rfl (by grw [← one_le_pow₀ two, ← d]; simp)
    rw [add_one_mul, add_one_mul]
    refine h.mono (h.words (ih a) (add_one_mul a n ▸ ih (a + 1)) x y c0 l) le_rfl ?_
    have : 0 ≤ k * δ ^ 2 + δ * ((2 - c) ^ k / 2 ^ a) := by positivity
    push_cast
    linear_combination this

theorem negligible (c0 : 0 < c) (c1 : c < 1) (x : ∀ᶠ m in atTop, P m 0 c) (t0 : 0 < t) (d : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, t * m ≤ n → P m n (1 - δ) := by
  have two : 0 < 2 - c := by linarith
  obtain ⟨l, small⟩ : ∃ l : ℕ, (2 - c) ^ (l + 1) / 2 ^ l < 1 := (exists_pow_lt_of_lt_one (one_div_pos.2 two) (y := (2 - c) / 2) (by linarith)).imp
    fun l h => by rwa [lt_div_iff₀ two, div_pow, div_mul_eq_mul_div] at h
  obtain ⟨i, lt⟩ := exists_pow_lt_of_lt_one t0 (y := (l / (l + 1) : ℝ)) ((div_lt_one (by positivity)).2 (lt_add_one _))
  induction i generalizing t δ with
  | zero => exact .of_forall fun m n le => h.mono (h.full m) (Nat.cast_le.1 ((le_mul_of_one_le_left m.cast_nonneg lt.le).trans le)) (by linarith)
  | succ i ih =>
    obtain ⟨u, lo, hi⟩ := ((continuous_mul_const (l / (l + 1) : ℝ)).continuousAt.eventually_lt_const (pow_succ (l / (l + 1) : ℝ) i ▸ lt)).exists_gt
    have u0 : 0 < u := lo.trans_le' (by positivity)
    obtain ⟨s, few, s0⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) small).eventually_le_const (half_pos d)).and (eventually_gt_atTop 0)).exists
    obtain ⟨k, e⟩ : ∃ k, k = (l + 1) * s := ⟨_, rfl⟩
    have k0 : 0 < k := by rw [e]; positivity
    obtain ⟨ε, e0, e1⟩ := exists_between (lt_min (sub_pos.2 c1) (by positivity : 0 < δ / 2 / k))
    rw [lt_min_iff, lt_div_iff₀ (by positivity)] at e1
    filter_upwards [(Nat.tendsto_div_const_atTop k0.ne').eventually (x.and (ih u0 e0 lo)),
      (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.2 hi)).eventually_ge_atTop (l * s + k : ℝ)] with m ⟨x, y⟩ big n le
    have := h.words (h.blocks x (y _ (Nat.le_ceil _)) c0.le e0.le (by linarith) k (l * s)) (h.zero _ _) (h.zero _ _) (h.full (m % k)) le_rfl zero_le_one
    rw [Nat.div_add_mod] at this
    refine h.mono this (Nat.cast_le (α := ℝ).1 ?_) (by rw [div_pow, ← pow_mul, ← pow_mul, ← e] at few; linarith)
    push_cast
    grw [Nat.ceil_lt_add_one (by positivity), Nat.cast_div_le, (Nat.mod_lt m k0).le]
    have : l * s * (u * (m / k)) = u * (l / (l + 1)) * m := by push_cast [e]; field_simp
    linarith

end IsCutPredicate
end SteinbergRankThree.Hodge.Pads
