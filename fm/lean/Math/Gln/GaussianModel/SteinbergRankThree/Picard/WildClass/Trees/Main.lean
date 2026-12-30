import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Recurrence
import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Invariants.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.Main

noncomputable section

namespace SteinbergRankThree.Picard.Wild

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam Bundles MeasureTheory Filter Topology

variable [Datum] {U : Set G} {k : Gt → ℝ} {μ : ℝ}

structure IsSmall (U : Set G) : Prop where
  bounded : IsCompact (closure (G.toGt '' U))
  sparse : Sparse logSpread (G.toGt '' U)

theorem exists_small : ∃ V ∈ 𝓝 (1 : G), ∀ U ⊆ V, IsSmall U := by
  obtain ⟨C, c, n⟩ := exists_compact_mem_nhds (1 : Gt)
  obtain ⟨V, v, h⟩ := eventually_smallSets.1 ((eventually_smallSets_subset.2 n).and (eventually_sparse logSpread))
  refine ⟨_, G.isOpenEmbedding_toGt.continuous.tendsto' 1 1 (map_one _) v, fun U s => ?_⟩
  have ⟨a, b⟩ := h _ (Set.image_subset_iff.2 s)
  exact ⟨c.closure_of_subset a, b⟩

theorem integral_image_toGt (f : Gt → ℝ) (U : Set G) : ∫ u in G.toGt '' U, f u = (∫ g in U, f (G.toGt g)) / haarRatio := by
  have e := G.isOpenEmbedding_toGt.measurableEmbedding
  rw [eq_div_iff haarRatio_pos.ne', Measure.isMulLeftInvariant_eq_smul (volume : Measure G) (volume.comap G.toGt), Measure.restrict_smul,
    integral_smul_nnreal_measure, ← e.integral_map, e.restrict_comap, e.map_comap, Measure.restrict_restrict e.measurableSet_range,
    Set.inter_eq_right.2 (Set.image_subset_range ..)]
  exact mul_comm ..

theorem IsSmall.integral_eq (s : IsSmall U) (c : Continuous k) (even : ∀ u, k u⁻¹ = k u) (eigen : ∀ u, ∫ a in U, k (G.toGt a * u) = μ * k u) (u) :
    ∫ b in (G.toGt '' U) ×ˢ (G.toGt '' U), k (b.2 * u * b.1⁻¹) = (μ / haarRatio) ^ 2 * k u := by
  refine (setIntegral_prod _ ((ContinuousOn.integrableOn_compact (s.bounded.prod s.bounded) (by fun_prop)).mono_set
    (Set.prod_mono subset_closure subset_closure))).trans ?_
  have e (b) : k (u * b⁻¹) = k (b * u⁻¹) := by rw [← even]; simp
  simp only [integral_image_toGt, mul_assoc, eigen, integral_div, integral_const_mul]
  simp only [e (G.toGt _), eigen, even]; ring

variable [Isogeny.Tate] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

theorem exists_recurs {D : Isogeny.TwistData₂ K (Fin 2) Unit} (h : D.IsStandard) (L : Label K Hs Γ G) {f : RealForm} (s : IsSteinberg f.φ) (l : ∀ h s, |f.φ h s| ≤ 1)
    (e : ∀ u, ∫ y, cochainMul f.φ f.φ u y ∂Γ.prob = k u) (c : Continuous k) (even : ∀ u, k u⁻¹ = k u) (o : IsOpen U) (small : IsSmall U) (n : μ ≠ 0)
    (eigen : ∀ u, ∫ a in U, k (G.toGt a * u) = μ * k u) : ∃ (F : Lin) (_ : Tensor F) (_ : Complete F) (_ : IsRich F) (j : SitedFieldEmbedding K F), Picard.Adic j ∧
      ∃ κ ≠ 0, WideFramesNearlyContain ((·.map j) '' {T ∈ Lam.frames K | T.space = ⊤}) fun u : 𝔾 => κ * k u := by
  obtain ⟨𝒯, models, lattices, d, -, E, a, a0, N⟩ := exists_bundleTestTree h L s l
  obtain ⟨F, _, _, _, j, adic, ⟨𝒱⟩⟩ := models.exists_values
  simp only [e] at N
  have := haarRatio_pos
  refine ⟨F, ‹_›, ‹_›, ‹_›, j, adic, a * (μ / haarRatio) ^ 2 / 4, by positivity, ?_⟩
  convert TestTree.recurs 𝒱 lattices N (by fun_prop) (G.isOpenEmbedding_toGt.isOpenMap _ o).measurableSet small.bounded small.sparse using 2
  rw [integral_const_mul, small.integral_eq c even eigen]; ring

end SteinbergRankThree.Picard.Wild
