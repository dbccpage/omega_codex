import Mathlib

noncomputable section
namespace QuaternionForms.Zeros
open Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

theorem exists_cluster {μ : ℕ → Measure X} {m : ℕ → ℝ≥0} {M : ℝ≥0} (e : ∀ k, μ k univ = m k) (t : Tendsto m atTop (𝓝 M)) :
    ∃ ν : Measure X, ν.Regular ∧ ν univ = M ∧ (∀ U, IsOpen U → (∀ᶠ k in atTop, μ k U = 0) → ν U = 0) ∧
      ∀ (f : X → ℝ) (r), Continuous f → Tendsto (fun k => ∫⁻ x, .ofReal (f x) ∂μ k) atTop (𝓝 r) → ∫⁻ x, .ofReal (f x) ∂ν = r := by
  obtain ⟨C, b⟩ := t.bddAbove_range
  let μ' (k) : FiniteMeasure X := ⟨μ k, ⟨by simp [e]⟩⟩
  obtain ⟨ρ, -, c⟩ := (isCompact_setOfPred_finiteMeasure_le_of_compactSpace X C).exists_mapClusterPt (f := atTop) (u := μ') <|
    tendsto_principal.2 <| .of_forall fun k => show (μ k univ).toNNReal ≤ C by simpa [e] using b (mem_range_self k)
  obtain ⟨U, l, c⟩ := mapClusterPt_iff_ultrafilter.1 c
  obtain ⟨ν, r, _, q⟩ := (ρ : Measure X).exists_regular_eq_of_compactSpace
  have main (f : X → ℝ) (r) (k : Continuous f) (h : Tendsto (fun k => ∫⁻ x, .ofReal (f x) ∂μ k) atTop (𝓝 r)) : ∫⁻ x, .ofReal (f x) ∂ν = r := by
    let g : X →ᵇ ℝ≥0 := .mkOfCompact ⟨fun x => (f x).toNNReal, by fun_prop⟩
    refine .trans ?_ (tendsto_nhds_unique (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.1 c g) (h.mono_left l))
    change ∫⁻ x, g x ∂ν = _
    rw [lintegral_coe_eq_integral _ (g.integrable_of_nnreal _), lintegral_coe_eq_integral _ (g.integrable_of_nnreal _)]
    exact congrArg _ (q (.mkOfCompact ⟨fun x => g x, by fun_prop⟩)).symm
  refine ⟨ν, r, by simpa using main 1 M continuous_const (by simpa [e] using t), fun V o z => ?_, main⟩
  simp only [o.measure_eq_iSup_isCompact, ENNReal.iSup_eq_zero]
  intro K s k
  obtain ⟨f, one, zero, -, i⟩ := exists_continuous_one_zero_of_isCompact k o.isClosed_compl (disjoint_compl_right_iff_subset.2 s)
  have := main f 0 f.continuous <| tendsto_const_nhds.congr' <| z.mono fun k h =>
    (lintegral_eq_zero_of_ae_eq_zero ((measure_eq_zero_iff_ae_notMem.1 h).mono fun x n => by simp [zero n])).symm
  exact measure_mono_null (fun x h => by simp [one h]) ((lintegral_eq_zero_iff (by fun_prop)).1 this)

end QuaternionForms.Zeros
