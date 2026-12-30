import Gln.Reciprocity.FontaineMazur.Cover.Quadratic.Lipschitz
import Gln.Reciprocity.FontaineMazur.Cover.Quadratic.Multiplication

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {G : Ground Λ}

theorem HasBoundedSlopes.two_steps (bounded : HasBoundedSlopes G V) (R : ℝ) : ∃ C > 0, ∀ {E E' : Bundle Λ} {d d'}
    {S : (Pt K → ℝ) → E.Sub} {S' : (Pt K → ℝ) → E'.Sub}, IsWeakCurveIn G V d S → IsWeakCurveIn G V d' S' →
    ∀ {u τ Ψ c D₁ D₂}, 0 < τ → IsSmall u R τ Ψ → IsSmall u R τ (base c : Pt K → ℝ) → Ψ ≤ base c →
    IsSmall u R τ D₁ → IsSmall u R τ D₂ → C * τ < d' → 2 * d' ≤ d → ∀ ε > 0, ∀ᶠ Δ in thin K, IsTest Δ →
      halfSquare d S (Ψ + D₁) - halfSquare d S D₁ + (halfSquare d S (base c + D₂) - halfSquare d S (Ψ + D₂)) ≤
        Weil.form c c / 2 + (∫ x, probe d' S' D₁ Δ x * Ψ x) + (∫ x, probe d' S' D₂ Δ x * (c x.u - Ψ x)) + ε := by
  obtain ⟨C, ctl, shifts⟩ := ((bounded.eventually_controls (R + 1)).and (bounded.exists_shifts R)).exists
  have pos := ctl.pos
  have ctl₀ := ctl.mono (R' := R) (by linarith)
  refine ⟨3 * C, by positivity, fun {E E' d d' S S'} hS hS' u τ Ψ c D₁ D₂ hτ hΨ hc le h₁ h₂ lt two ε hε => ?_⟩
  have hCτ := mul_pos pos hτ
  obtain ⟨F, T, hT, mul⟩ := shifts hS hS' (by linarith) (sub_add_cancel d d')
  have step : ∀ {A B D : Pt K → ℝ}, IsSmall u R τ A → IsSmall u R τ B → IsSmall u R τ D → A ≤ B → ∀ᶠ v in atBot,
      ∀ᶠ Δ in thin K, IsTest Δ → halfSquare d S (B + D) - halfSquare d S (A + D) ≤
        halfSquare (d - d') (T v) B - halfSquare (d - d') (T v) A + (∫ x, probe d' S' D Δ x * (B x - A x)) + ε / 2 := by
    intro A B D hA hB hD le
    obtain ⟨η, hη, small⟩ := exists_pos_mul_lt (by positivity : 0 < ε / 4) (deg B - deg A)
    refine (mul (τ := 2 * τ) (a := C * (d - d') * exp u) (.zero le_rfl) hA hB hD le (by linarith) hτ (by linarith) (by linarith)
      one_pos (fun v L L' hL hL' _ le _ => ?_) (C * d' * exp u) (C * (d - d') * exp u + C * d' * exp u - log η) (ε / 4)
      (by positivity)).mono fun v h => ?_
    · rw [zero_add, zero_add]
      exact .of_slopesLE ((ctl₀.isControlled (hT v) hL (by linarith)).jets (ctl₀.isControlled (hT v) hL' (by linarith))
        (hT v).toIsPrecurve le).2.1 one_pos
    · filter_upwards [h, ctl.eventually_jets hS' hD (by linarith)] with Δ h jets test
      have := (le_add_of_nonneg_left (mul_nonneg hS.pos.le slopeExcess_nonneg)).trans
        (h test fun x hx _ => .of_slopesLE (jets test x hx).2.1 one_pos)
      simp only [zero_add, sub_sub_cancel, one_mul, div_one, exp_log hη] at this
      linarith
  obtain ⟨v, first, second⟩ := ((step (.zero hτ.le) hΨ h₁ hΨ.nonneg).and (step hΨ hc h₂ le)).exists
  filter_upwards [first, second] with Δ first second test
  simp only [test, forall_const, zero_add, Pi.zero_apply, sub_zero, base_apply, (hT v).halfSquare_zero,
    (hT v).halfSquare_base hc.toIsTestDivisor (ctl₀.isControlled (hT v) hc (by linarith)).admissible] at first second
  linarith

end FontaineMazurTheory.Cover
