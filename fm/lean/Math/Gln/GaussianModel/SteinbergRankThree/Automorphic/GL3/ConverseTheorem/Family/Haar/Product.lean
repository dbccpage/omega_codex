import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar.QuotientMeasure

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory
open scoped ENNReal NNReal Pointwise

variable {k : Type} [Field k] [NumberField k] {n n' r s : ℕ} {H H' H'' S : Set (G k n)} {μ μ' ν : Measure (G k n)}
  {E : Type*} [NormedAddCommGroup E] {a : G k n}

theorem Unimodular.isHaar_mconv {K : Set (G k n)} (hH : Unimodular H) (hK : IsClosedSub K) (cpt : IsCompact K) (sub : K ⊆ H)
    (hν : IsHaar K ν) (ne : μ ≠ 0) (mem : μ Hᶜ = 0) (fin : IsFiniteMeasureOnCompacts μ)
    (dec : ∀ g ∈ H, ∃ p, ∃ κ ∈ K, g = p * κ ∧ μ.map (p * ·) = μ ∧ ∃ t : ℝ≥0∞, μ.map (· * p) = t • μ) :
    IsHaar H (μ ∗ₘ ν) := by
  have := hν.finite
  have ae : ∀ᵐ p ∂μ, p ∈ H := mem
  have ex (m : Measure (G k n)) (h : m ≠ 0) : ∃ C, IsCompact C ∧ 0 < m C := by
    obtain ⟨i, hi⟩ := exists_measure_pos_of_not_measure_iUnion_null (μ := m) (s := compactCovering (G k n))
      (by simpa [iUnion_compactCovering] using h)
    exact ⟨_, isCompact_compactCovering _ i, hi⟩
  obtain ⟨C, hC, pos⟩ := ex μ ne
  obtain ⟨C', hC', pos'⟩ := ex _ hH.isHaar.ne_zero
  obtain ⟨φ, mφ, left, right, a0, a1, b0, b1⟩ : ∃ φ : G k n → ℝ≥0∞, Measurable φ ∧ (∀ κ ∈ K, ∀ g, φ (κ * g) = φ g) ∧
      (∀ κ ∈ K, ∀ g, φ (g * κ) = φ g) ∧ ∫⁻ g, φ g ∂μ ≠ 0 ∧ ∫⁻ g, φ g ∂μ ≠ ∞ ∧ ∫⁻ g, φ g ∂haarOn H ≠ 0 ∧ ∫⁻ g, φ g ∂haarOn H ≠ ∞ := by
    have hW := (cpt.mul (hC.union hC')).mul cpt
    have le : C ∪ C' ⊆ K * (C ∪ C') * K := fun g hg => ⟨_, ⟨1, hK.one_mem, g, hg, rfl⟩, 1, hK.one_mem, by simp⟩
    have st (a) (ha : a ∈ K) (b) (hb : b ∈ K) (g) : g ∈ K * (C ∪ C') * K → a * g * b ∈ K * (C ∪ C') * K := by
      rintro ⟨_, ⟨x, hx, c, hc, rfl⟩, y, hy, rfl⟩
      exact ⟨_, ⟨_, hK.mul_mem ha hx, c, hc, rfl⟩, _, hK.mul_mem hy hb, by simp only [mul_assoc]⟩
    generalize K * (C ∪ C') * K = W at hW le st
    have e (a) (ha : a ∈ K) (b) (hb : b ∈ K) (g) : W.indicator (1 : G k n → ℝ≥0∞) (a * g * b) = W.indicator 1 g := by
      by_cases m : g ∈ W
      · simp [m, st a ha b hb g m]
      · rw [Set.indicator_of_notMem m, Set.indicator_of_notMem fun h => m ?_]
        simpa [mul_assoc] using st _ (hK.inv_mem ha) _ (hK.inv_mem hb) _ h
    refine ⟨W.indicator 1, measurable_one.indicator hW.measurableSet, fun κ h g => by simpa using e κ h 1 hK.one_mem g,
      fun κ h g => by simpa using e 1 hK.one_mem κ h g, ?_⟩
    simp only [lintegral_indicator_one hW.measurableSet]
    exact ⟨(pos.trans_le (measure_mono fun g h => le (.inl h))).ne', hW.measure_ne_top,
      (pos'.trans_le (measure_mono fun g h => le (.inr h))).ne', hW.measure_ne_top⟩
  have key (F : G k n → ℝ≥0∞) (hF : Measurable F) (inv : ∀ κ ∈ K, ∀ g, F (g * κ) = F g) :
      (∫⁻ g, F g ∂haarOn H) * (∫⁻ g, φ g ∂μ) * ∫⁻ g, φ g ∂μ = (∫⁻ g, φ g⁻¹ * ∫⁻ p, φ (p * g) ∂μ ∂haarOn H) * ∫⁻ g, F g ∂μ := by
    have e : (∫⁻ g, F g ∂haarOn H) * ∫⁻ g, φ g ∂μ = ∫⁻ g, φ g⁻¹ * ∫⁻ p, F (p * g) ∂μ ∂haarOn H := by
      calc _ = ∫⁻ g, ∫⁻ p, F g * φ (g⁻¹ * p) ∂μ ∂haarOn H := ?_
        _ = ∫⁻ p, ∫⁻ g, φ g⁻¹ * F (p * g) ∂haarOn H ∂μ := ?_
        _ = _ := ?_
      · rw [← lintegral_mul_const _ hF]
        refine lintegral_congr_ae ((isHaar_ae_mem hH.isHaar).mono fun g hg => ?_)
        obtain ⟨p, κ, hκ, rfl, l, -⟩ := dec g hg
        beta_reduce
        conv_rhs => rw [← l, (measurableEmbedding_mulLeft p).lintegral_map]
        simp [mul_assoc, left _ (hK.inv_mem hκ), lintegral_const_mul _ mφ]
      · rw [lintegral_lintegral_swap (by fun_prop)]
        refine lintegral_congr_ae (ae.mono fun p hp => (isHaar_lintegral_mul_left hH.isHaar hp _).symm.trans ?_)
        simp [mul_comm]
      · rw [lintegral_lintegral_swap (by fun_prop)]
        exact lintegral_congr fun g => lintegral_const_mul _ (by fun_prop)
    have m : Measurable fun g => ∫⁻ p, φ (p * g) ∂μ := (mφ.comp measurable_mul).lintegral_prod_left'
    rw [e, ← lintegral_mul_const' _ _ a1, ← lintegral_mul_const (∫⁻ g, F g ∂μ) (by exact (mφ.comp measurable_inv).mul m)]
    refine lintegral_congr_ae ((isHaar_ae_mem hH.isHaar).mono fun g hg => ?_)
    obtain ⟨p, κ, hκ, rfl, -, t, ht⟩ := dec g hg
    have (F : G k n → ℝ≥0∞) : ∫⁻ g, F (g * p) ∂μ = t * ∫⁻ g, F g ∂μ := by
      rw [← (measurableEmbedding_mulRight p).lintegral_map, ht, lintegral_smul_measure, smul_eq_mul]
    simp only [← mul_assoc, inv κ hκ, right κ hκ, this]
    ring
  have u := hK.unimodular_of_isCompact cpt
  have c0 := (Measure.measure_univ_pos.2 hν.ne_zero).ne'
  have c1 : ν .univ < ∞ := lt_of_le_of_lt (measure_mono_ae ((isHaar_ae_mem hν).mono fun g hg _ => hg)) cpt.measure_lt_top
  have k0 := key φ mφ right
  generalize ∫⁻ g, φ g⁻¹ * ∫⁻ p, φ (p * g) ∂μ ∂haarOn H = T at key k0
  generalize ∫⁻ g, φ g ∂μ = A at key k0 a0 a1
  generalize ∫⁻ g, φ g ∂haarOn H = B at k0 b0 b1
  have top : ν .univ * A / B ≠ ∞ := ENNReal.div_ne_top (ENNReal.mul_ne_top c1.ne a1) b0
  suffices e : μ ∗ₘ ν = (ν .univ * A / B).toNNReal • haarOn H from
    e.symm ▸ isHaar_smul hH.isHaar (ENNReal.toNNReal_pos (ENNReal.div_pos (mul_ne_zero c0 a0) b1).ne' top)
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have k1 := key (fun g => ∫⁻ κ, F (g * κ) ∂ν) (hF.comp measurable_mul).lintegral_prod_right' fun κ hκ g => by
    simpa only [mul_assoc] using isHaar_lintegral_mul_left hν hκ fun x => F (g * x)
  rw [lintegral_lintegral_swap (by fun_prop), ← Measure.lintegral_mconv hF,
    lintegral_congr_ae ((isHaar_ae_mem hν).mono fun κ hκ => hH.lintegral_mul_right hH.isHaar (sub hκ) F), lintegral_const] at k1
  rw [lintegral_smul_measure, ENNReal.smul_def, ENNReal.coe_toNNReal top, smul_eq_mul]
  refine (ENNReal.mul_left_inj (mul_ne_zero (mul_ne_zero b0 a0) a0) (ENNReal.mul_ne_top (ENNReal.mul_ne_top b1 a1) a1)).1 ?_
  calc _ = (T * ∫⁻ g, F g ∂(μ ∗ₘ ν)) * A := by rw [k0]; ring
    _ = (∫⁻ g, F g ∂haarOn H) * (ν .univ * A / B * B) * A * A := by rw [← k1, ENNReal.div_mul_cancel b0 b1]; ring
    _ = _ := by ring

end AutomorphicGLn.Family
