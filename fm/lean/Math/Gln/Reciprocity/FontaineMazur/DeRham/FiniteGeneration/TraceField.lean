import Gln.Reciprocity.FontaineMazur.DeRham.FiniteGeneration.ReadingsAndNoises
import Gln.Reciprocity.FontaineMazur.DeRham.FiniteGeneration.RatioDoubling
import Gln.Reciprocity.FontaineMazur.Traces.Size.TraceField

noncomputable section

open Finset Function Real Filter Topology CatZeroCone EuclideanCone PadicInt
open scoped RealInnerProductSpace Pointwise

namespace FontaineMazurTheory.Traces.Rep

open Size

variable (R : Rep)

structure Curved (n : ℕ) (M : Model) (φ : ∀ p, M.Place p → R.Γ) (e e' θ P : ℝ) : Prop where
  isConj : ∀ {p}, R.Good p → ∀ v, IsConj (R.frob p) (φ p v)
  chebotarev : ∀ {w}, 0 < w → ∀ c, Tendsto (fun X => M.integral (window w X) fun p v =>
    if R.copy (φ p v) = c then 1 else 0) atTop (𝓝 (w / Fintype.card R.Copy))
  bezout : ∀ {α β : Type} {Z : R.Sample n → α} {Z' : R.Sample n → β}, IsUniform Z → IsUniform Z' →
    M.drift (M.info Z) ^ 2 ≤ e' → M.drift (M.info Z') ^ 2 ≤ e' →
    M.Bezout (fun p v => R.left n (φ p v)) e θ P (M.noise Z) (M.info Z')
  cancels : ∀ {q j : ℕ} (v) {x x' : M.Point (R.Sample n)}, R.Good q → 1 ≤ j → M.IsMark x → M.IsMark x' →
    ‖M.relabel (R.left n (φ q v) ^ j) x ∔ x'‖ ^ 2 ≤ e' →
    M.Cancels (fun p v => R.left n (φ p v)) e (q ^ j) x x'

def HasCurves : Prop :=
  ∀ ε > (0 : ℝ), ∃ ε' > (0 : ℝ), ∃ θ > 0, ∃ P, ∀ᶠ n : ℕ in atTop, ∃ M φ, R.Curved n M φ (ε * n) (ε' * n) θ P

variable {R}

theorem Curved.le_of_spread {n L q j : ℕ} {M φ} {e e' θ θ' P P' t Λ : ℝ} (h : R.Curved n M φ e e' θ' P')
    (S : Digits R.ℓ n) (level : R.copyLevel ≤ S.k) (hn : n = 2 * S.k) (ht : Fintype.card R.Index * S.logCardTops = t)
    (he : 0 < e) (hθ : 0 < θ) (hθ' : θ ≤ min θ' 1) (hP : max P' (2 * R.first + 1) ≤ P) (hL : 0 < L)
    (long : t ≤ L * e * θ ^ 2) (hq : R.Good q) (hj : 1 ≤ j) (far : P ≤ √(q ^ j)) (hΛ : 1 ≤ Λ)
    (one : 4 * (Fintype.card R.Index * S.carry S.diff) ≤ e')
    (known : ∀ p, R.Good p → p ≤ 2 * (√(q ^ j) * (P * exp (L / 4))) →
      2 * (Fintype.card R.Index * S.carry (toZModPow n (R.trace p 1) • S.diff)) ≤ e)
    (new : 2 * (t - Fintype.card R.Index * S.spread (toZModPow n (R.trace q j)) S + Hash.error R.ℓ t Λ) ≤ e') :
    t ≤ 12000 * (Fintype.card R.Copy : ℝ) ^ 2 * e := by
  obtain ⟨hθ', hθ₁⟩ := le_min_iff.1 hθ'
  obtain ⟨hP, first⟩ := max_le_iff.1 hP
  have hn' : (n : ℝ) = 2 * S.k := mod_cast hn
  have tops : S.k * log R.ℓ = S.logCardTops := by rw [Digits.logCardTops, hn']; ring
  obtain ⟨v⟩ := M.nonemptyPlace q
  have inj (g : R.Γ) : Injective fun i => R.copy g * (R.base i)⁻¹ :=
    (mul_right_injective _).comp R.inv_base_injective
  have noise := M.isMark_infoSubWhole_for_noise (R.isUniform_kept S R.inv_base_injective 1)
  have bezout {𝒞 : R.Index → R.Copy} (h𝒞 : Injective 𝒞) :=
    (h.bezout (R.isUniform_kept S R.inv_base_injective 1) (R.isUniform_sampleReading S h𝒞 1)
      ((R.drift_kept_sq_le _ S R.inv_base_injective 1).trans one)
      ((R.drift_reading_sq_le _ S h𝒞 1).trans one)).mono hθ hθ' hP
  have light {w m : ℝ} (hw : 0 < w) (lt : w / Fintype.card R.Copy < m) := (eventually_gt_atTop (0 : ℝ)).and
    (eventually_all.2 fun c => (h.chebotarev hw c).eventually (ge_mem_nhds lt))
  refine Model.le_of_cancels (mod_cast Fintype.card_pos) he hθ hθ₁ (by linarith [R.first.cast_nonneg (α := ℝ)])
    far hL long ?_ ?_ ?_ ?_ ?_ (fun w m hw lt => ?_) (fun w m hw lt => ?_) (bezout R.base_injective)
    (bezout (inj (φ q v ^ j))) ?_ fun p hp ge le v => ?_
  · grw [← M.norm_whole_sq, R.norm_whole_sq_le, ← ht, ← tops, hn', dim, Nat.cast_mul]
    linarith
  · rw [R.norm_noise_sq _ S R.inv_base_injective, tops, ht]
  · rw [R.norm_info_reading_sq _ S (inj _), ht]
  · rw [R.mass_noise _ S R.inv_base_injective, tops, ht]
  · rw [R.mass_info_reading _ S R.base_injective, ht]
  · refine (light hw lt).mono fun X hX b hb =>
      (R.noise_norm_eta_left_fibrePoint_sq_le S M φ hX.2 (by omega) hb hX.1).trans_eq ?_
    rw [tops, ← ht, dim, Nat.cast_mul]; ring
  · refine (light hw lt).mono fun X hX b hb =>
      (R.norm_eta_left_reading_sq_le S M φ hX.2 level hb hX.1).trans_eq ?_
    rw [← ht, dim, Nat.cast_mul]; ring
  · rw [sq_sqrt (by positivity)]
    refine h.cancels v hq hj noise (M.isMark_info (R.isUniform_sampleReading S (inj _) 1)) ?_
    have opposite := R.inner_le_neg_mul_spread M.toPoints S (inj (φ q v ^ j)) (φ q v ^ j) hΛ
    rw [ht, trMod, tr, R.trace_pow_of_isConj (h.isConj hq v), EuclideanCone.inner_comm] at opposite
    rw [← map_pow, relabel_left_noise, mul_one, norm_coneAdd_sq, R.norm_noise_sq _ S (inj _),
      R.norm_info_reading_sq _ S (inj _), tops, ht]
    linarith
  · have good : R.Good p := ⟨hp, Nat.cast_le (α := ℝ).1 (by linarith)⟩
    have acute {𝒞 : R.Index → R.Copy} (h𝒞 : Injective 𝒞) :=
      R.neg_carry_le_inner M.toPoints (S := S) le_rfl h𝒞 (inj (φ p v)) 1 (φ p v)
    rw [mul_one, trMod, tr, R.trace_of_isConj (h.isConj good v)] at acute
    rw [relabel_left_noise, mul_one]
    have := neg_le_neg (known p good le)
    exact ⟨this.trans (acute R.base_injective), this.trans (acute (inj _))⟩

theorem HasCurves.exists_spread_le (h : R.HasCurves) : ∃ N Q k₀ : ℕ, 0 < N ∧ ∀ {n} (S : Digits R.ℓ n),
    k₀ ≤ S.k → n = 2 * S.k → S.carry S.diff ≤ (N : ℝ)⁻¹ * S.logCardTops → ∀ q j, R.Good q → 1 ≤ j → Q ≤ q ^ j →
    (∀ p, R.Good p → p ^ 2 ≤ Q * q ^ j → S.carry (toZModPow n (R.trace p 1) • S.diff) ≤ (N : ℝ)⁻¹ * S.logCardTops) →
    S.spread (toZModPow n (R.trace q j)) S ≤ (1 - (N : ℝ)⁻¹) * S.logCardTops := by
  have s0 : 0 < Fintype.card R.Index := Nat.pos_of_mul_pos_left R.dim_pos
  have ℓ0 : 0 < log R.ℓ := by linarith [R.half_le_log_ℓ]
  obtain ⟨A, A0, hA⟩ : ∃ A > (0 : ℝ), A = Fintype.card R.Index * log R.ℓ / 2 := ⟨_, by positivity, rfl⟩
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt A0 (12000 * (Fintype.card R.Copy : ℝ) ^ 2)
  obtain ⟨ε', pos', θ', hθ', P', curveThetaIntegral⟩ := h ε pos
  have hθ : 0 < min θ' 1 := by positivity
  have decay := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const A
  rw [zero_mul] at decay
  obtain ⟨N, N0, hN, hN', long⟩ : ∃ N : ℕ, 0 < N ∧ (N : ℝ)⁻¹ * A ≤ ε / 2 ∧ (N : ℝ)⁻¹ * A ≤ ε' / 20 ∧
      (N : ℝ)⁻¹ * A ≤ ε * min θ' 1 ^ 2 := by
    refine ((eventually_gt_atTop 0).and (.and ?_ (.and ?_ ?_))).exists <;>
      exact decay.eventually (ge_mem_nhds (by positivity))
  obtain ⟨P, hP⟩ : ∃ P, max P' (2 * R.first + 1) ≤ P := ⟨_, le_rfl⟩
  obtain ⟨Q, hQ⟩ := exists_nat_ge (max (P ^ 2) ((2 * (P * exp (N / 4))) ^ 2))
  obtain ⟨k₀, large⟩ := eventually_atTop.1 (curveThetaIntegral.and
    ((tendsto_natCast_atTop_atTop.const_mul_atTop pos').eventually_ge_atTop (4 * (2 * N + 4 + log R.ℓ))))
  refine ⟨N, Q, k₀ + R.copyLevel + 1, N0, fun {n} S hk hn one q j hq hj far known => le_of_not_gt fun new => ?_⟩
  obtain ⟨⟨M, φ, curveThetaIntegral⟩, large⟩ := large n (by omega)
  have n0 : (0 : ℝ) < n := mod_cast by omega
  have ht : Fintype.card R.Index * S.logCardTops = A * n := by
    rw [Digits.logCardTops, hA, show (n : ℝ) = 2 * S.k from mod_cast hn]; ring
  have hN := mul_le_mul_of_nonneg_right hN n0.le
  have hN' := mul_le_mul_of_nonneg_right hN' n0.le
  refine (mul_lt_mul_of_pos_right small n0).not_ge ((curveThetaIntegral.le_of_spread (Λ := N) S (by omega) hn ht (by positivity)
    hθ le_rfl hP N0 ?_ hq hj ?_ (mod_cast N0) ?_ (fun p hp le => ?_) ?_).trans_eq (by ring))
  · rw [inv_mul_le_iff₀ (by positivity)] at long
    linear_combination (n : ℝ) * long
  · exact le_sqrt_of_sq_le ((le_of_max_le_left hQ).trans (mod_cast far))
  · grw [one, mul_left_comm _ _ S.logCardTops, ht]
    linarith [mul_pos pos' n0]
  · have : (p : ℝ) ^ 2 ≤ Q * q ^ j := by
      grw [le, ← le_of_max_le_right hQ, mul_left_comm, mul_pow, sq_sqrt (by positivity), mul_comm]
    grw [known p hp (mod_cast this), mul_left_comm _ _ S.logCardTops, ht]
    linarith
  · grw [← new, mul_left_comm _ _ S.logCardTops, ht, Hash.error, div_eq_inv_mul]
    linarith

theorem HasCurves.exists_hasSize (h : R.HasCurves) : ∃ Q : ℕ, ∀ O : Size.Order ℤ_[R.ℓ], ∃ c > 0, ∀ D₀ q j, 0 < D₀ →
    R.Good q → 1 ≤ j → Q ≤ q ^ j → (∀ p, R.Good p → p ^ 2 ≤ Q * q ^ j → O.HasSize (R.trace p 1) D₀) →
    O.HasSize (R.trace q j) (c * D₀) := by
  obtain ⟨N, Q, k₀, hN, flat⟩ := h.exists_spread_le
  refine ⟨Q, fun O => ?_⟩
  obtain ⟨c, keeps⟩ := O.exists_nearlyKeeps
  obtain ⟨c', quotient⟩ := O.exists_hasSize_quotient
  set d := Fintype.card O.σ
  obtain ⟨H, hH⟩ : ∃ H, H = c * N * (c * N + 1) + 60 * N := ⟨_, rfl⟩
  refine ⟨c' * (c * N + (H + d * (c * N)) + 1) + 1, by positivity, fun D₀ q j pos hq hj far sizes => ?_⟩
  have room : c * N * (c * N * D₀ + 1) + 60 * N ≤ H * D₀ := by
    rw [hH]
    linarith [Nat.le_mul_of_pos_right (c * N + 60 * N) pos]
  have N1 : (1 : ℝ) ≤ N := mod_cast hN
  have large : 26 * N ≤ log (2 ^ (H * D₀)) := by
    grw [log_pow, ← log_two_gt_d9, ← le_of_add_le_right room]
    push_cast
    linarith
  obtain ⟨y, hy, hx, ne⟩ : ∃ y ∈ boundedSpan (O.monomials (c * N * D₀)) (2 ^ (H * D₀)),
      R.trace q j * y ∈ boundedSpan (O.monomials (c * N * D₀)) (2 ^ (H * D₀)) ∧ y ≠ 0 := by
    by_contra! none
    obtain ⟨ξ, ⟨n, S, hn, tops, short, spread⟩, many⟩ :=
      ((Digits.eventually_exists_le_spread (O.linearIndependent_monomials _) (one_le_pow₀ one_le_two) none).and
        (Multipliers.eventually_le R.ℓ (k₀ * log R.ℓ))).exists
    have lower := short.le_logCardTops
    have upper := short.logCardTops_le
    generalize hm : (_ : ℝ) * (ξ.m : ℝ) = m at spread lower upper
    have ξm : (ξ.m : ℝ) ≤ m := hm ▸ le_mul_of_one_le_left (by positivity) (mod_cast Fintype.card_pos)
    have m0 : 0 < m := lt_of_lt_of_le (mod_cast ξ.pos) ξm
    have wide : N * (20 * m) ≤ S.logCardTops := by nlinarith
    have hk : (k₀ : ℝ) ≤ S.k :=
      le_of_mul_le_mul_right (by nlinarith) (log_pos (x := R.ℓ) (mod_cast R.prime.out.one_lt))
    have := flat S (mod_cast hk) hn
      (by simpa [← Set.image_smul] using keeps (O.hasSize_one (D := D₀)) hN le_rfl (le_of_add_le_left room) short)
      q j hq hj far fun p hp le => keeps (sizes p hp le) hN le_rfl (le_of_add_le_left room) short
    rw [← le_inv_mul_iff₀ (by positivity)] at wide
    linarith
  exact (quotient (D := c * N * D₀ + (H * D₀ + d * (c * N * D₀)))
    ((O.holds_of_mem hy).mono (Nat.le_add_right ..) (Nat.le_add_left ..)) ne
    ((O.holds_of_mem hx).mono (Nat.le_add_right ..) (Nat.le_add_left ..))).mono
      (by linarith [Nat.le_mul_of_pos_right c' pos])

theorem HasCurves.exists_sizesLE (h : R.HasCurves) :
    ∃ (O : Size.Order ℤ_[R.ℓ]) (C : ℕ), ∀ x, R.SizesLE O x ((x + 2) ^ C) := by
  classical
  obtain ⟨Q, step⟩ := h.exists_hasSize
  obtain ⟨O, D, first⟩ := Size.Order.exists_hasSize (image₂ R.trace (Iic (2 ^ (Q + 1))) (Iic (2 ^ (Q + 1))))
  obtain ⟨c, pos, step⟩ := step O
  have hQ : Q ≤ 2 ^ Q := Nat.lt_two_pow_self.le
  have all (i : ℕ) : R.SizesLE O (Q + 2 ^ i) (c ^ i * (D + 1)) := by
    induction i with
    | zero =>
      refine fun q j hq hj le => (first _ (mem_image₂_of_mem (mem_Iic.2 ?_) (mem_Iic.2 ?_))).mono (by simp)
      · exact (Nat.le_self_pow (by omega) q).trans le
      · exact (Nat.lt_pow_self hq.1.one_lt).le.trans le
    | succ i ih =>
      intro q j hq hj le
      rw [pow_succ', mul_assoc]
      rcases le_total Q (q ^ j) with far | near
      · refine step _ q j (by positivity) hq hj far fun p hp small => ih.prime hp ?_
        exact (Nat.pow_le_pow_iff_left two_ne_zero).1 ((small.trans (Nat.mul_le_mul hQ le)).trans_eq (by ring))
      · exact (ih q j hq hj ((near.trans hQ).trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right ..)))).mono
          (Nat.le_mul_of_pos_left _ pos)
  obtain ⟨C, hC⟩ : IsModerate fun x => ((x + 1) * 2) ^ c * (D + 1) := by moderate
  refine ⟨O, C, fun x => (all (Nat.log 2 x + 1)).mono
    ((Nat.lt_pow_succ_log_self one_lt_two x).le.trans (Nat.le_add_left ..)) (le_trans ?_ (hC x))⟩
  refine Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left c.lt_two_pow_self.le _).trans ?_)
  grw [pow_right_comm, pow_succ, Nat.pow_log_le_add_one]

end FontaineMazurTheory.Traces.Rep
