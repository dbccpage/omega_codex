import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.ReadingMatrixCoefficient

noncomputable section

open MeasureTheory Filter Topology Set FontaineMazurTheory.Character
open scoped ENNReal

namespace FontaineMazurTheory.Fine

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsHaarMeasure]

theorem le_of_keeps_density {h d : K → ℝ} (cont : Continuous h) (nonneg : ∀ k, 0 ≤ h k) (pos : h 1 ≠ 0)
    (cont' : Continuous d) {ε c : ℝ} (le : ∫ k, h k * d k ∂μ ≤ ε * ∫ k, h k ∂μ) {κ : K}
    (keeps : ∀ k, h (κ * k) = h k) (far : ∀ k, c ≤ d k + d (κ * k)) : c ≤ 2 * ε := by
  have int {F : K → ℝ} (hF : Continuous F) : Integrable F μ := hF.integrable_of_hasCompactSupport (.of_compactSpace F)
  refine le_of_mul_le_mul_right ?_
    (cont.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) (.of_compactSpace h) nonneg pos)
  have : ∫ k, c * h k ∂μ ≤ ∫ k, h k * d k + h (κ * k) * d (κ * k) ∂μ :=
    integral_mono (int (by fun_prop)) (int (by fun_prop)) fun k => by
      dsimp only; rw [keeps]; nlinarith [nonneg k, far k]
  rw [integral_const_mul, integral_add (int (by fun_prop)) (int (by fun_prop)),
    integral_mul_left_eq_self (fun k => h k * d k)] at this
  linarith

end FontaineMazurTheory.Fine
