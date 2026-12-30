import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Windows

noncomputable section
namespace RankTwoForms.Integers.Orbits
open GaussianFoundations Filter Topology Finset

variable {α β : Type} {ε ε' M σ : ℝ} {D D' : α →₀ ℝ} {P : (α →₀ ℝ) → Prop}

theorem Thin.nonneg (h : Thin ε D) : 0 ≤ D := fun k => (h k).1

theorem Thin.mono (h : Thin ε D) (l : ε ≤ ε') : Thin ε' D := fun k => ⟨(h k).1, (h k).2.trans l⟩

theorem Thin.add (h : Thin ε D) (h' : Thin ε' D') : Thin (ε + ε') (D + D') := fun k => ⟨add_nonneg (h k).1 (h' k).1, add_le_add (h k).2 (h' k).2⟩

theorem eventually_fine : (∀ᶠ D in fine α M, P D) ↔ ∀ᶠ ε in 𝓝[>] 0, ∀ D, Thin ε D → mass D = M → P D := by simp [fine]

theorem eventually_fineOrdersLargeMass_iff : (∀ᶠ D in heavy α, P D) ↔ ∀ᶠ M in atTop, ∀ᶠ D in fine α M, P D := eventually_bind

theorem eventually_thin_add (h : ∀ᶠ ε in 𝓝[>] 0, ∀ D, Thin ε D → P D) : ∀ᶠ ε in 𝓝[>] 0, ∀ D D', Thin ε D → Thin ε D' → P (D + D') := by
  obtain ⟨ε, h, p⟩ := (h.and self_mem_nhdsWithin).exists
  filter_upwards [Ioc_mem_nhdsGT (half_pos p)] with δ l D D' a b using h _ ((a.add b).mono (by linarith [l.2]))

theorem fine_thin (p : 0 < ε) : ∀ᶠ D in fine α M, Thin ε D ∧ mass D = M :=
  eventually_fine.2 <| by filter_upwards [Ioc_mem_nhdsGT p] with δ l D h e using ⟨h.mono l.2, e⟩

theorem eventually_nonneg_largeMassFilter : ∀ᶠ D in heavy α, 0 ≤ D := eventually_fineOrdersLargeMass_iff.2 (.of_forall fun _ => (fine_thin one_pos).mono fun _ h => h.1.nonneg)

theorem tendsto_mass : Tendsto mass (heavy α) atTop := fun _ h =>
  eventually_fineOrdersLargeMass_iff.2 (Eventually.mono h fun _ h => (fine_thin one_pos).mono fun _ e => by rwa [← e.2] at h)

theorem fine_neBot [Infinite α] (z : 0 ≤ M) : (fine α M).NeBot := by
  refine frequently_true_iff_neBot _ |>.1 fun h => ?_
  obtain ⟨ε, h, p⟩ := ((eventually_fine.1 h).and self_mem_nhdsWithin).exists
  obtain ⟨n, l, o⟩ := (((tendsto_const_div_atTop_nhds_zero_nat M).eventually_le_const p).and (eventually_ne_atTop 0)).exists
  obtain ⟨s, rfl⟩ := Infinite.exists_subset_card_eq α n
  classical
  refine h (.indicator s fun _ _ => M / #s) (fun k => ?_) ?_ trivial
  · rw [Finsupp.indicator_apply]; split; exacts [⟨by positivity, l⟩, ⟨le_rfl, le_of_lt p⟩]
  · rw [mass_eq_sum (Finsupp.support_indicator_subset ..)]; simp [mul_div_cancel₀ M (Nat.cast_ne_zero.2 o)]

instance [Infinite α] : (heavy α).NeBot := frequently_true_iff_neBot _ |>.1 fun h =>
  have ⟨_, h, z⟩ := ((eventually_fineOrdersLargeMass_iff.1 h).and (eventually_ge_atTop 0)).exists
  have := fine_neBot (α := α) z
  h.exists.choose_spec trivial

theorem exists_tendsto_largeMassFilter [Infinite α] [MetricSpace β] [CompleteSpace β] {W : (α →₀ ℝ) → β} (h : ∀ η > 0, ∃ m ≥ 0, ∀ M, ∀ᶠ ε in 𝓝[>] 0,
    ∀ D D', Thin ε D → Thin ε D' → mass D ∈ Set.Icc m M → mass D' = m → dist (W D) (W D') < η) : ∃ J, Tendsto W (heavy α) (𝓝 J) := by
  refine CompleteSpace.complete (Metric.cauchy_iff.2 ⟨inferInstance, fun η p => ?_⟩)
  obtain ⟨m, z, h⟩ := h (η / 4) (by positivity)
  have := fine_neBot (α := α) z
  obtain ⟨δ, k, d⟩ := ((h m).and self_mem_nhdsWithin).exists
  obtain ⟨E, t, e⟩ := (fine_thin (α := α) (M := m) d).exists
  refine ⟨Metric.ball (W E) (η / 2), eventually_fineOrdersLargeMass_iff.2 ((eventually_ge_atTop m).mono fun M l => eventually_fine.2 ?_), fun a u b v =>
    (dist_triangle_right a b (W E)).trans_lt ((add_lt_add u v).trans_eq (add_halves η))⟩
  filter_upwards [h M, self_mem_nhdsWithin] with ε h q D u f
  obtain ⟨F, a, b⟩ := ((fine_thin (α := α) (M := m) d).and (fine_thin q)).exists
  show dist _ _ < _
  linarith [dist_triangle (W D) (W F) (W E), h D F u b.1 (by simp [f, l]) b.2, k F E a.1 t (by simp [a.2]) e]

variable {K : Lin} [Tensor K] {A : α → K.Sub Unit}

theorem misfit_le {s : Finset α} {η} (t : Thin ε D) (z : 0 ≤ η) (p : σ ∈ Set.Icc 0 1) (h : ∀ k ∉ s, dist (rk (A k)) (1 - σ) ≤ η) :
    totalRankDeviation A D σ ≤ mass D * η + #s * ε := by
  classical
  rw [totalRankDeviation, sum_subset (subset_union_left (s₂ := s)) (by simp +contextual), ← sum_sdiff subset_union_right, mass_eq_sum (subset_union_left (s₂ := s)), sum_mul,
    ← nsmul_eq_mul]
  refine add_le_add ((sum_le_sum fun k m => mul_le_mul_of_nonneg_left (h k (mem_sdiff.1 m).2) (t k).1).trans
    (sum_le_sum_of_subset_of_nonneg sdiff_subset fun k _ _ => mul_nonneg (t k).1 z)) (sum_le_card_nsmul _ _ _ fun k _ => ?_)
  exact (mul_le_of_le_one_right (t k).1 (Real.dist_le_of_mem_Icc_01 ⟨rk_nonneg _, rk_le_one _⟩ (Set.Icc.one_sub_mem p))).trans (t k).2

theorem eventually_totalRankDeviation (p : σ ∈ Set.Icc 0 1) (h : Tendsto (fun k => rk (A k)) cofinite (𝓝 (1 - σ))) {η} (q : 0 < η) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ D, Thin ε D → mass D ≤ M → totalRankDeviation A D σ ≤ η := by
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt q M
  have f := eventually_cofinite.1 (Metric.tendsto_nhds.1 h δ d)
  filter_upwards [((Continuous.tendsto' (f := fun ε : ℝ => M * δ + #f.toFinset * ε) (by fun_prop) 0 _ (by simp)).eventually_le_const l).filter_mono
    nhdsWithin_le_nhds] with ε e D t m
  exact (misfit_le (s := f.toFinset) t d.le p fun k n => le_of_lt (by simpa using n)).trans (le_trans (by gcongr) e)

end RankTwoForms.Integers.Orbits
