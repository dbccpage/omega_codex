import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Real

namespace SteinbergForms.Leaf.Graded
open MeasureTheory Metric Set Filter Topology
open scoped NNReal
variable {J E : Type} [SemilatticeSup J] [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Tiles (Δ : J → Set E) : Prop where
  compact (e) : IsCompact (Δ e)
  convex (e) : Convex ℝ (Δ e)
  sup (e f) : Δ (e ⊔ f) = Δ e ∩ Δ f
  shrink (f) : ∀ a ∈ Δ f, ∀ t ∈ Ioo (0 : ℝ) 1, ∃ e ≥ f, Δ e = AffineMap.homothety a t '' Δ f

theorem Tiles.measure_le [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Δ : J → Set E} (T : Tiles Δ) {μ : Measure E} [μ.IsAddHaarMeasure]
    {s : Finset J} {p : J → Prop} {c : ℝ} (h : ∀ f ∈ s, ∀ a, ∃ δ > 0, ∀ e ≥ f, Δ e ⊆ closedBall a δ → p e)
    (l : ∀ F : Finset J, (∀ e ∈ F, p e) → (F : Set J).PairwiseDisjoint Δ → ∑ e ∈ F, μ.real (Δ e) ≤ c) : μ.real (⋃ f ∈ s, Δ f) ≤ c := by
  obtain ⟨R, o, d⟩ := ((eventually_gt_atTop 0).and (s.eventually_all.2 fun f _ => isBounded_iff_eventually.1 (T.compact f).isBounded)).exists
  obtain ⟨C, b⟩ := (s.eventually_all (l := atTop) (p := fun f (C : ℝ≥0) => μ (Δ f) ≠ 0 → μ (closedBall 0 (3 * R)) ≤ C * μ (Δ f)) |>.2 fun f _ =>
    eventually_imp_distrib_left.2 fun z => by
      obtain ⟨N, h⟩ := ENNReal.exists_nat_mul_gt z (measure_closedBall_lt_top (μ := μ) (x := 0) (r := 3 * R)).ne
      exact (eventually_ge_atTop (N : ℝ≥0)).mono fun C l => h.le.trans (by gcongr; exact_mod_cast l)).exists
  obtain ⟨u, m, k, j, z⟩ := Vitali.exists_disjoint_covering_ae μ {a | ∃ f ∈ s, μ (Δ f) ≠ 0 ∧ a ∈ Δ f}
    {x : J × E × ℝ | p x.1 ∧ Δ x.1 ⊆ closedBall x.2.1 x.2.2 ∧ μ (closedBall x.2.1 (3 * x.2.2)) ≤ C * μ (Δ x.1) ∧ μ (Δ x.1) ≠ 0} C (·.2.2) (·.2.1) (Δ ·.1)
    (fun _ h => h.2.1) (fun _ h => h.2.2.1) (fun x h => nonempty_of_measure_ne_zero (μ := μ) <| by
      rw [measure_interior_of_null_frontier ((T.convex _).addHaar_frontier μ)]; exact h.2.2.2) (fun _ _ => (T.compact _).isClosed) (by
      rintro a ⟨f, m, z, i⟩ ε q
      obtain ⟨δ, q', h⟩ := h f m a
      obtain ⟨t, u, v⟩ := (Eventually.and (Ioo_mem_nhdsGT (one_pos (α := ℝ))) (Ioo_mem_nhdsGT (div_pos (lt_min q q') o))).exists
      obtain ⟨e, l, k⟩ := T.shrink f a i t u
      replace v := lt_min_iff.1 ((lt_div_iff₀ o).1 v.2)
      have w : Δ e ⊆ closedBall a (t * R) := k ▸ image_subset_iff.2 fun b j => by
        simpa [abs_of_pos u.1] using mul_le_mul_of_nonneg_left (d f m i j) u.1.le
      refine ⟨(e, a, t * R), ⟨h e l (w.trans (closedBall_subset_closedBall v.2.le)), w, ?_, by simp [k, z, u.1.ne']⟩, v.1.le, rfl⟩
      rw [k, μ.addHaar_image_homothety, mul_left_comm, μ.addHaar_closedBall_mul_of_pos _ u.1, mul_left_comm, abs_of_pos (pow_pos u.1 _)]
      exact mul_le_mul_right (b f m z) _)
  have : μ (⋃ f ∈ s, Δ f) ≤ μ (⋃ e ∈ Prod.fst '' u, Δ e) := measure_mono_ae <| by
    rw [ae_le_set, biUnion_image]
    simp only [iUnion_sdiff]
    refine (measure_biUnion_null_iff s.countable_toSet).2 fun f m => ?_
    by_cases h : μ (Δ f) = 0
    exacts [measure_mono_null (fun _ => And.left) h, measure_mono_null (fun _ i => by exact ⟨⟨f, m, h, i.1⟩, i.2⟩) z]
  refine ENNReal.toReal_le_of_le_ofReal (by simpa using l ∅) (this.trans ((measure_biUnion_le _ (k.image _) _).trans (ENNReal.summable.tsum_le_of_sum_le fun F => ?_)))
  have i : ↑(F.map (.subtype _)) ⊆ Prod.fst '' u := Finset.map_subtype_subset F
  grw [← l (F.map (.subtype _)) (fun e h => let ⟨_, h, e⟩ := i h; e ▸ (m h).1) (.subset (Set.Pairwise.image j) i), ENNReal.ofReal_sum_of_nonneg (by simp)]
  simp [ofReal_measureReal (T.compact _).measure_ne_top]

end SteinbergForms.Leaf.Graded
