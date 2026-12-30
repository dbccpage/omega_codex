import Gln.Reciprocity.FontaineMazur.Traces.Integrality.TraceCountBound

noncomputable section

open Finset Real Filter

namespace FontaineMazurTheory.Traces

theorem Integers.eventually_log_pow_le (c : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, c * log X ^ k ≤ X ^ ε := by
  filter_upwards [((isLittleO_log_rpow_rpow_atTop k hε).const_mul_left c).bound one_pos,
    eventually_ge_atTop 0] with X h nonneg
  rw [rpow_natCast, one_mul, norm_of_nonneg (rpow_nonneg nonneg _)] at h
  exact (le_abs_self _).trans h

namespace Rep

variable {R : Rep}

theorem SmallTraces.exists_isSmall (h : R.SmallTraces) : ∃ C : ℕ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    ∀ q j, R.Good q → 1 ≤ j → (q : ℝ) ^ j ≤ X → ∃ s : Set ℚ_[R.ℓ], IsSmall (log X ^ C) s ∧
      ↑(R.trace q j) ∈ s ∧ ∀ p, R.Good p → p ≤ X → ↑(R.trace p 1) ∈ s := by
  obtain ⟨C, h⟩ := h 1
  refine ⟨C + 1, C.succ_pos, ?_⟩
  filter_upwards [h, tendsto_log_atTop.eventually_ge_atTop 1] with X h one q j good hj le
  have mono := pow_le_pow_right₀ one C.le_succ
  obtain ⟨d, μ, hd, indep, mem⟩ := h {(q, j)} le_rfl
  exact ⟨boundedSpan μ (exp (log X ^ C)), ⟨d, μ, hd.trans mono, indep, fun a ha =>
    boundedSpan_mono (exp_le_exp.2 mono) ha⟩, mem _ ⟨q, j, good, hj, le, by simp, rfl⟩,
    fun p good le => mem _ ⟨p, 1, good, le_rfl, by simpa, .inl rfl, rfl⟩⟩

variable (R) in
open Classical in
def outside (A : Submodule ℤ ℚ_[R.ℓ]) (X : ℝ) : Finset ℕ :=
  {q ∈ Iic ⌊X⌋₊ | R.Good q ∧ ∃ j, 1 ≤ j ∧ (q : ℝ) ^ j ≤ X ∧ ↑(R.trace q j) ∉ A}

theorem mem_outside {A : Submodule ℤ ℚ_[R.ℓ]} {X : ℝ} {q : ℕ} :
    q ∈ R.outside A X ↔ R.Good q ∧ ∃ j, 1 ≤ j ∧ (q : ℝ) ^ j ≤ X ∧ ↑(R.trace q j) ∉ A := by
  simp only [outside, mem_filter, and_iff_right_iff_imp, mem_Iic]
  exact fun ⟨good, j, hj, le, _⟩ =>
    Nat.le_floor ((le_self_pow₀ (mod_cast good.1.one_le) (by omega)).trans le)

variable (R) in
theorem exists_outside_eq_empty (X₀ : ℝ) :
    ∃ A : Submodule ℤ ℚ_[R.ℓ], A.FG ∧ ∀ X ≤ X₀, R.outside A X = ∅ := by
  refine ⟨_, Submodule.fg_span ((Set.finite_Iic ⌊X₀⌋₊).image2 (fun q j => (R.trace q j : ℚ_[R.ℓ]))
    (Set.finite_Iic ⌊X₀⌋₊)), fun X hX => eq_empty_of_forall_notMem fun q hq => ?_⟩
  obtain ⟨good, j, hj, le, notMem⟩ := mem_outside.1 hq
  have : q ^ j ≤ ⌊X₀⌋₊ := Nat.le_floor (by simpa using le.trans hX)
  exact notMem (Submodule.subset_span ⟨q, (Nat.le_self_pow (by omega) q).trans this, j,
    (Nat.lt_pow_self good.1.one_lt).le.trans this, rfl⟩)

theorem exists_card_outside_le (bounded : R.BoundedConductor) (small : R.SmallTraces) :
    ∃ (A : Submodule ℤ ℚ_[R.ℓ]) (k : ℕ), A.FG ∧ ∀ X ≥ 1, #(R.outside A X) ≤ 2 * log X ^ k := by
  obtain ⟨C, hC, small⟩ := small.exists_isSmall
  obtain ⟨D, hD, few⟩ := bounded.card_hasNewTrace_le
  replace few := ((tendsto_pow_atTop hC.ne').comp tendsto_log_atTop).eventually few
  simp only [Function.comp_apply, ← pow_mul] at few
  have hk := Nat.mul_pos hC hD
  generalize C * D = k at few hk
  obtain ⟨X₀, large⟩ := eventually_atTop.1 <| (eventually_ge_atTop 4).and <| small.and <| few.and <|
    Integers.eventually_log_pow_le (2 * exp 1) (2 * k + 1) one_half_pos
  obtain ⟨A, fg, start⟩ := R.exists_outside_eq_empty X₀
  refine ⟨A, k, fg, fun X one => ?_⟩
  obtain ⟨N, le⟩ := exists_nat_ge X
  induction N generalizing X with
  | zero => push_cast at le; linarith
  | succ N ih =>
  rcases le_total X X₀ with low | high
  · simpa [start X low] using pow_nonneg (log_nonneg one) k
  obtain ⟨four, small, few, root⟩ := large X high
  rw [← sqrt_eq_rpow] at root
  push_cast at le
  have pos : 0 < log X := log_pos (by linarith)
  have two : 2 ≤ √X := le_sqrt_of_sq_le (by linarith)
  have early : #(R.outside A √X) ≤ log X ^ k := by
    refine (ih _ (by linarith) (by nlinarith [sq_sqrt (zero_le_one.trans one)])).trans ?_
    rw [log_sqrt (by linarith), div_pow]
    field_simp
    exact le_self_pow₀ one_le_two hk.ne'
  set ignored := (R.outside A (X - 1)).filter fun p : ℕ => √X / exp 1 ≤ p ∧ p ≤ X
  have card : #ignored ≤ 2 * log X ^ k := by
    refine (Nat.cast_le.2 (card_filter_le _ _)).trans ((ih _ (by linarith) (by linarith)).trans ?_)
    have := log_nonneg (x := X - 1) (by linarith)
    gcongr <;> linarith
  have light : weight ignored ≤ (log X ^ k)⁻¹ := by
    refine (sum_le_card_nsmul _ _ (log X / (√X / exp 1)) fun p hp => ?_).trans ?_
    · obtain ⟨-, lower, upper⟩ := mem_filter.1 hp
      have : (0 : ℝ) < p := lt_of_lt_of_le (by positivity) lower
      gcongr
    grw [nsmul_eq_mul, card]
    field_simp
    exact le_trans (le_of_eq (by ring)) root
  have late := few (R.outside A X \ R.outside A √X) fun q hq => by
    simp only [Finset.mem_sdiff, mem_outside] at hq
    obtain ⟨⟨good, j, hj, upper, notMem⟩, not⟩ := hq
    have lower : √X ≤ (q : ℝ) ^ j := le_of_not_ge fun le => not ⟨good, j, hj, le, notMem⟩
    obtain ⟨s, hs, mem, mem'⟩ := small q j good hj upper
    refine ⟨good.1, s, hs, j, A.toAddSubgroup, ignored, hj, light, ⟨mem, notMem⟩,
      fun p good kept above below => ?_⟩
    have : (p : ℝ) + 1 ≤ (q : ℝ) ^ j := mod_cast below
    exact ⟨mem' p good (by linarith), by_contra fun h => kept (mem_filter.2
      ⟨mem_outside.2 ⟨good, 1, le_rfl, by linarith, h⟩, le_trans (by gcongr) above, by linarith⟩)⟩
  have : (#(R.outside A X) : ℝ) ≤ #(R.outside A X \ R.outside A √X) + #(R.outside A √X) :=
    mod_cast card_le_card_sdiff_add_card
  linarith

end Rep

end FontaineMazurTheory.Traces
