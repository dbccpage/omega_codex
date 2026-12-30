import Gln.GaussianModel.RationalPoints.TestFunctions.Main

noncomputable section
namespace GaussianFoundations.Points
open Rules Filter Topology MeasureTheory
variable {Z : Flow} {S : Zeros.Spectrum Z} [S.Growth] {ψ g : Z → ℝ} {a a' δ ε : ℝ}

theorem Smooth.sub_le_integral (s : Smooth ψ) (k : HasCompactSupport ψ) (m : S.Margin ψ a a') (p : 0 < ε) (q : 0 < δ) (c : Continuous g)
    (Λ : (Z → ℝ) → ℝ) (h : ∀ φ β, ∀ z ∈ tsupport ψ, Smooth φ → IsProfile φ → Smooth β → Thin δ z β → φ + β ≤ ψ → S.Margin φ (a + ε) (a' + ε) →
      Λ φ - Λ (φ + β) ≤ mass β * g z) : Λ 0 - Λ ψ ≤ ∫ z, ψ z * g z := by
  classical
  refine le_of_forall_pos_le_add fun η pos => ?_
  obtain ⟨θ, pos, small⟩ := exists_pos_mul_lt pos (mass ψ)
  obtain ⟨T, F, sub, sum, f⟩ := s.exists_partition (Zeros.Spectrum.Growth.lie S) k (U := fun z => Metric.closedBall z δ ∩ {x | g z - θ ≤ g x})
    fun z => inter_mem (Metric.closedBall_mem_nhds z q) ((c.tendsto z).eventually_const_le (sub_lt_self _ pos))
  have r := s.profile.isProfile k
  have r' z := (f z).1.profile.isProfile (f z).2.1
  obtain ⟨M, top⟩ := s.continuous.bddAbove_range_of_hasCompactSupport k
  have zero := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨n, big, thin, margin⟩ := ((eventually_gt_atTop 0).and <| ((zero.mul_const M).eventually_le_const (u := δ) (by simpa)).and <|
    T.powerset.eventually_all.2 fun t _ => S.eventually_margin (F := fun n : ℕ => (n : ℝ)⁻¹ • ∑ z ∈ t, F z)
      (by simpa using (Converges.const (Test.sum (s := t) fun z _ => (f z).1.1)).smul zero) p).exists
  let V φ := Λ φ + (∫ z, g z * φ z) + θ * mass φ
  have round (j : ℕ) (l : j + 1 ≤ n) (t) (le : t ⊆ T) : V ((j / n : ℝ) • ψ) ≤ V ((j / n : ℝ) • ψ + (n : ℝ)⁻¹ • ∑ z ∈ t, F z) := by
    induction t using Finset.induction with
    | empty => simp
    | insert z t new ih =>
      have le' := (Finset.subset_insert ..).trans le
      have x : (0 : ℝ) ≤ j / n := by positivity
      have y : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
      have one : (j / n : ℝ) + (n : ℝ)⁻¹ ≤ 1 := by rw [← one_div, ← add_div]; exact div_le_one_of_le₀ (mod_cast l) n.cast_nonneg
      have u := (r.smul x).add ((IsProfile.sum (s := t) fun z _ => r' z).smul y)
      have v := (r' z).smul y
      have near {w} (h : ((n : ℝ)⁻¹ • F z) w ≠ 0) := (f z).2.2.2 (subset_tsupport _ (right_ne_zero_of_mul h))
      have loss := h _ _ z (sub (le (by simp))) ((s.smul x).add ((Smooth.sum fun z _ => (f z).1).smul y)) u ((f z).1.smul y)
        ⟨v, fun w => (mul_le_mul_of_nonneg_left (((f z).2.2.1 w).trans (top ⟨w, rfl⟩)) y).trans thin, fun h => (near h).1⟩ (by
          grw [add_assoc, ← smul_add, add_comm _ (F z), ← Finset.sum_insert new, Finset.sum_le_sum_of_subset_of_nonneg le fun z _ _ => (f z).1.2, sum,
            ← add_smul, smul_le_of_le_one_left s.2 one])
        (((m.smul x).mono (mul_le_of_le_one_left m.nonneg.1 (by linarith)) (mul_le_of_le_one_left m.nonneg.2 (by linarith))).add (margin t (by simpa)))
      have low : ∫ w, (g z - θ) * ((n : ℝ)⁻¹ • F z) w ≤ ∫ w, g w * ((n : ℝ)⁻¹ • F z) w :=
        integral_mono (v.2.const_mul _) (v.integrable_mul c) fun w => by
          by_cases e : ((n : ℝ)⁻¹ • F z) w = 0
          exacts [by simp only [e, mul_zero, le_rfl], mul_le_mul_of_nonneg_right (near e).2 (v.1 w)]
      refine (ih le').trans ?_
      rw [Finset.sum_insert new, add_comm (F z), smul_add, ← add_assoc]
      generalize (j / n : ℝ) • ψ + (n : ℝ)⁻¹ • ∑ z ∈ t, F z = φ, (n : ℝ)⁻¹ • F z = β at u v loss low ⊢
      rw [integral_const_mul, ← mass] at low
      simp only [V, Pi.add_apply, mul_add, integral_add (u.integrable_mul c) (v.integrable_mul c), mass_add u v]; linarith
  have all (j : ℕ) (l : j ≤ n) : V 0 ≤ V ((j / n : ℝ) • ψ) := by
    induction j with
    | zero => simp
    | succ j ih => exact (ih (by omega)).trans (by simpa [sum, add_div, add_smul] using round j l T le_rfl)
  have e := all n le_rfl
  simp [V, big.ne', mul_comm (g _)] at e; linarith

end GaussianFoundations.Points
