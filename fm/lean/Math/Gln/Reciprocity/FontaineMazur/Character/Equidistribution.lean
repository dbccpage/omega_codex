import Gln.Reciprocity.FontaineMazur.Character.Defs
import Gln.Reciprocity.FontaineMazur.Cover.FrobeniusElements

open MeasureTheory Filter Topology

namespace FontaineMazurTheory.Character

variable {K : Type} [Group K] [SheetGroup K] (law : Cover.FrobeniusLaw K)

theorem integral_law_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {p : ℕ} (good : law.Good p)
    {F : K → E} {a : E} (eq : ∀ᵐ k ∂law.measure p, F k = a) : ∫ k, F k ∂law.measure p = a := by
  have := law.isProbabilityMeasure good
  simp [integral_congr_ae eq]

theorem integral_eq_of_hasMean {F : K → ℂ} (hF : Continuous F) {a : ℕ → ℂ} {m : ℂ}
    (eq : ∀ p, ∀ᵐ k ∂law.measure p, F k = a p) (mean : HasMean a m) : ∫ k, F k = m := by
  obtain ⟨X, hX, lim⟩ := law.equidistributed
  obtain ⟨D, cont, supp, one, zero⟩ : ∃ D : ℝ → ℝ, Continuous D ∧ HasCompactSupport D ∧ ∫ u, D u = 1 ∧
      ∀ u, 2 ≤ |u| → D u = 0 := by
    let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
    refine ⟨b.normed volume, b.continuous_normed, b.hasCompactSupport_normed, b.integral_normed, fun u h => ?_⟩
    rw [b.normed_def, b.zero_of_le_dist (by simpa using h), zero_div]
  suffices ∀ L : ℂ →L[ℝ] ℝ, L (∫ k, F k) = L m from Complex.ext (this Complex.reCLM) (this Complex.imCLM)
  intro L
  have h₁ := lim (fun x => D x.u * L (F x.sheet⁻¹)) (by fun_prop) <|
    .intro ((supp.prod isCompact_univ).image (f := fun x : ℝ × K => Pt.mk x.1 x.2) (by fun_prop)) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (f := D) fun h => hx ⟨(x.u, x.sheet), ⟨h, trivial⟩, rfl⟩, zero_mul]
  rw [Cover.deg, Pt.integral_mul D fun k => L (F k⁻¹), one, one_mul, integral_inv_eq_self fun k => L (F k),
    L.integral_comp_comm (hF.integrable_of_hasCompactSupport (.of_compactSpace _))] at h₁
  have h₂ := (L.continuous.tendsto _).comp ((mean D cont supp).comp hX)
  rw [one, one_smul] at h₂
  refine tendsto_nhds_unique_of_eventuallyEq h₁ h₂ ?_
  filter_upwards [(eventually_all_finset law.bad).2 fun p _ => hX.eventually_ge_atTop (Real.log p + 2)] with n hn
  simp only [Function.comp, Cover.frobeniusSum]
  rw [L.map_tsum]
  · refine tsum_congr fun p => ?_
    by_cases good : law.Good p
    · rw [integral_law_eq law good (a := D (X n - Real.log p) * L (a p)), if_pos good.1, L.map_smul, smul_eq_mul, mul_assoc]
      filter_upwards [eq p] with k hk
      simp [hk, neg_add_eq_sub]
    · rw [law.measure_eq_zero good]
      split_ifs with prime
      · rw [zero _ (le_abs.2 (.inl (by linarith [hn p (by simpa [prime] using good)])))]
        simp
      · simp
  · refine summable_zero.congr_atTop ?_
    filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (X n + 2)] with p hp
    rw [zero _ (le_abs.2 (.inr (by dsimp at hp; linarith)))]
    simp

theorem dense_of_ae {s : Set K} (h : ∀ p, ∀ᵐ k ∂law.measure p, k ∈ s) : Dense s := by
  refine fun x => Metric.mem_closure_iff.2 fun ε pos => ?_
  by_contra! far
  have cont : Continuous fun k => max 0 (ε - dist x k) := by fun_prop
  have := integral_eq_of_hasMean law (Complex.continuous_ofReal.comp cont) (a := 0) (m := 0)
    (fun p => (h p).mono fun k hk => by simp [far k hk]) fun D _ _ => by simp
  refine (cont.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) (.of_compactSpace _)
    (fun _ => le_max_left ..) (x := x) (by simpa using pos)).ne' ?_
  rwa [Function.comp_def, integral_complex_ofReal, Complex.ofReal_eq_zero] at this

end FontaineMazurTheory.Character
