import Gln.GaussianModel.Foundations.Motives.GaloisMarks.Asymptotics

namespace GaussianFoundations.Motives
open Filter Real

theorem Tiny.levels {f : ℕ → ℝ} (h : Tiny f) : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ n ≥ j, ∀ Q : ℕ → ℝ → Prop, (∀ x ≥ 0, Q n x) →
    (∀ l ≥ j, ∀ m ≥ l, m ≤ 2 * l → m ≤ n → ∀ x y, Q m x → f l + x ≤ y → Q l y) → Q j (ε j) := by
  obtain ⟨ε, hε, k⟩ := h.exists_tail
  refine ⟨ε, hε, ?_⟩
  filter_upwards [eventually_forall_ge_atTop.2 k, eventually_gt_atTop 0] with j k hj n hn Q top step
  suffices ∀ d l, j ≤ l → n ≤ l + d → Q (min l n) (ε l) by simpa [hn] using this n j le_rfl (by omega)
  intro d
  induction d with
  | zero => exact fun l a b => by simpa [show n ≤ l from b] using top _ (k l a).1
  | succ d ih =>
    intro l a b
    obtain c | c := le_total n l
    · simpa [c] using top _ (k l a).1
    · rw [min_eq_left c]
      exact step l a _ (by omega) (by omega) (by omega) _ _ (ih (2 * l) (by omega) (by omega)) (by linarith [(k l a).2, le_abs_self (f l)])

theorem log_sq_mono {j n : ℕ} (h : j ≤ n) : log j ^ 2 ≤ log n ^ 2 := by
  obtain rfl | hj := j.eq_zero_or_pos
  · simpa using sq_nonneg (log n)
  · gcongr

theorem eventually_log_pow_le (C : ℕ) {c : ℝ} (hc : 0 < c) : ∀ᶠ j : ℕ in atTop, (log j ^ 2 + 2) ^ C ≤ c * √j := by
  filter_upwards [((isLittleO_log_rpow_rpow_atTop (3 * C : ℕ) one_half_pos).comp_tendsto tendsto_natCast_atTop_atTop).bound hc,
    eventually_log_ge 2] with j h k
  simp only [Function.comp, rpow_natCast, ← sqrt_eq_rpow, norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), pow_mul] at h
  exact le_trans (by gcongr; nlinarith) ((le_abs_self _).trans h)

end GaussianFoundations.Motives
