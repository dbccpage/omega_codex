import Gln.GaussianModel.SteinbergForms.FilledFibre.Ergodic.SpectralGapMixing

noncomputable section
namespace SteinbergForms.Atom
open Filter Topology Set MeasureTheory Filling.Ergodic
variable {Λ G H : Type} [Group Λ] [Countable Λ] [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

structure SpectralGapData (Γ : Subgroup (G × H)) where
  back : G × H → G × H
  back_mem (x) : back x ∈ Γ
  home : Set (G × H)
  compact : IsCompact home
  mem (x) : back x * x ∈ home
  finite {C} : IsCompact C → ((Γ : Set (G × H)) ∩ C).Finite
  Good : Set (G × H) → ℝ → Finset G → (G → ℝ) → Prop
  mono {U V e S p} : Good U e S p → U ⊆ V → Good V e S p
  walk {V e} : V ∈ 𝓝 1 → 0 < e → ∃ S p, 0 ≤ p ∧ ∑ g ∈ S, p g = 1 ∧ Good V e S p
  mean {N} : N ∈ 𝓝 (1 : G × H) → ∃ κ ∈ Ioc (0 : ℝ) 1, ∀ (f : G × H → ℝ) a b δ, ∀ V ∈ 𝓝 1, a < b → (∀ x, f x ∈ Icc a b) →
    (∀ γ ∈ Γ, ∀ x y, (γ * x)⁻¹ * y ∈ V → |f y - f x| ≤ δ) → ∃ m, (∀ e S p, Good V e S p → ∀ x, |∑ g ∈ S, p g * f (x * (g, 1)) - m| ≤ 2 * δ + e * (b - a)) ∧
      ∀ x t, (∀ u ∈ N, t ≤ f (x * u)) → κ * (t - a) ≤ m - a

variable [IsTopologicalGroup G] [IsTopologicalGroup H] [MeasureSpace (G × H)] [BorelSpace (G × H)] [T2Space (G × H)] [SecondCountableTopology (G × H)]
    [LocallyCompactSpace (G × H)] [(volume : Measure (G × H)).IsHaarMeasure] [(volume : Measure (G × H)).IsMulRightInvariant] {d : Λ →* G × H} [IsLattice d]

def SpectralGapData.IsHaar (X : SpectralGapData d.range) : Prop := ∀ V e S p, X.Good V e S p → ∀ (f F : _ → ℝ) δ, Nice d F → (∀ x, ∀ u ∈ interior V, f x ≤ F (x * u) + δ) →
  ∀ x, ∑ g ∈ S, p g * f (x * (g, 1)) ≤ ∫ x, F x ∂IsLattice.prob d + δ + e

theorem exists_spectralGapData (gap : IsLattice.Gap d fun s : G => (s, 1)) : ∃ X : SpectralGapData d.range, X.IsHaar := by
  obtain ⟨C, c, m⟩ := IsLattice.cocompact (d := d)
  choose β m using m
  refine ⟨⟨d ∘ β, fun _ => ⟨_, rfl⟩, C, c, m, fun c => ((IsLattice.finite (d := d) c).image d).subset fun _ ⟨⟨γ, e⟩, h⟩ => ⟨γ, by simpa [e], e⟩,
    fun V e S p => ∑ g ∈ S, p g = 1 ∧ ∀ (f F : _ → ℝ) δ, Nice d F → (∀ x, ∀ u ∈ interior V, f x ≤ F (x * u) + δ) →
      ∀ x, ∑ g ∈ S, p g * f (x * (g, 1)) ≤ ∫ x, F x ∂IsLattice.prob d + δ + e,
    fun h l => ⟨h.1, fun f F δ n k => h.2 f F δ n fun x u m => k x u (interior_mono l m)⟩,
    fun v e => ?_, fun {N} n => ?_⟩, fun _ _ _ _ => And.right⟩
  · obtain ⟨S, p, a, b, c⟩ := exists_walk (ι := .inl G H) gap (π := Prod.fst) (continuous_fst.prodMk continuous_const) rfl (by simp [Commute, SemiconjBy]) isOpen_interior
      (mem_interior_iff_mem_nhds.2 v) e
    exact ⟨S, p, a, b, b, c⟩
  obtain ⟨B, n, sub, c⟩ := local_compact_nhds n
  obtain ⟨C, loc⟩ := exists_local d c
  have vol : 0 < volume.real B := ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ n).ne' c.measure_ne_top
  obtain ⟨κ, (l : C * κ ≤ _), k⟩ := (Eventually.and (nhdsWithin_le_nhds ((tendsto_id.const_mul C).eventually_le_const ((mul_zero C).trans_lt vol))) (Ioc_mem_nhdsGT one_pos)).exists
  refine ⟨κ, k, fun f a b δ V v ab bd st => ?_⟩
  obtain ⟨T, t, rfl⟩ := exists_pos_add_of_lt' ab
  obtain ⟨f, rfl⟩ : ∃ F : _ → ℝ, f = (a + F · * T) := ⟨fun x => (f x - a) / T, by simp [t.ne']⟩
  obtain ⟨δ, rfl⟩ := mul_right_surjective₀ t.ne' δ
  simp only [add_sub_add_left_eq_sub, ← sub_mul, abs_mul, abs_of_pos t, mul_le_mul_iff_left₀ t] at st
  obtain ⟨F, nice, lo, hi⟩ := Steady.exists_nice (d := d) (V := interior V) (fun γ x y h => st _ ⟨γ, rfl⟩ x y (interior_subset h)) isOpen_interior
    (mem_interior_iff_mem_nhds.2 v) fun x => by simpa [t] using bd x
  refine ⟨a + (∫ x, F x ∂IsLattice.prob d) * T, fun e S p ⟨one, h⟩ x => ?_, fun x s h => ?_⟩
  · have A := h f F 0 nice (by simpa only [add_zero] using hi) x
    have B := h (1 - f ·) _ (2 * δ) nice.compl (fun x u m => by linarith [lo (x * u), le_of_abs_le (st 1 (one_mem _) x (x * u) (by simpa using interior_subset m))]) x
    have := (hi x 1 (mem_interior_iff_mem_nhds.2 v)).trans (lo _)
    simp only [mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, one,
      integral_sub (integrable_const _) (nice.integrable (μ := IsLattice.prob d)), integral_const, probReal_univ, one_smul] at B this ⊢
    rw [abs_le]; constructor <;> nlinarith
  obtain ⟨s, rfl⟩ : ∃ u, s = a + u * T := ⟨(s - a) / T, by simp [t.ne']⟩
  simp only [add_sub_cancel_left, add_le_add_iff_left, ← mul_assoc, mul_le_mul_iff_left₀ t] at h ⊢
  have := (setIntegral_ge_of_const_le_real c.measurableSet c.measure_ne_top (fun u m => (h u (sub m)).trans (by simpa using hi (x * u) 1 (mem_interior_iff_mem_nhds.2 v)))
    (Measure.integrableOn_of_bounded c.measure_ne_top (nice.meas.comp (measurable_const_mul x)).aestronglyMeasurable (.of_forall fun _ => nice.abs_le _))).trans (loc F nice x)
  exact le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_left this k.1.le, mul_le_mul_of_nonneg_right l nice.mean_mem.1]) vol

theorem nonempty_spectralGapData (gap : IsLattice.Gap d fun s : G => (s, 1)) : Nonempty (SpectralGapData d.range) := (exists_spectralGapData gap).nonempty

end SteinbergForms.Atom
