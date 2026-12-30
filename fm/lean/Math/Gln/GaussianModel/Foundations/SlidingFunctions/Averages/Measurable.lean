import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Calculus

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Averages
open GaussianFoundations.Flag GaussianFoundations.Motives MeasureTheory Set Filter Topology Real TopologicalSpace
variable {α Ω X Y : Type*} [MeasurableSpace α] [MeasurableSpace Ω] [PseudoMetricSpace Y] {F : α → Y}

theorem stronglyMeasurable_of_dist [PseudoMetricSpace X] [SecondCountableTopology X] (G : α → X) (m : ∀ a, Measurable fun x => dist (G x) (G a))
    (l : ∀ x x', dist (F x) (F x') ≤ dist (G x) (G x')) : StronglyMeasurable F := by
  let := PseudoMetricSpace.induced G inferInstance
  have : SecondCountableTopology α := secondCountableTopology_induced α X G
  have : OpensMeasurableSpace α := ⟨MeasurableSpace.generateFrom_le fun U (o : IsOpen U) => by
    choose! r p l using Metric.isOpen_iff.1 o
    obtain ⟨S, s, c, e⟩ := countable_cover_nhdsWithin fun x (h : x ∈ U) => mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (p x h))
    rw [e.antisymm (iUnion₂_subset fun x h => l x (s h))]
    exact .biUnion c fun x _ => measurableSet_lt (m x) measurable_const⟩
  exact (LipschitzWith.mk_one l).continuous.stronglyMeasurable

theorem stronglyMeasurable_of_integral [MetricSpace X] [MeasurableSpace.CountablyGenerated Ω] (μ : Measure Ω) [SFinite μ] {f : α × Ω → X}
    (h : StronglyMeasurable f) (o : X) (i : ∀ x, Integrable (fun ω => dist (f (x, ω)) o) μ)
    (l : ∀ x x', dist (F x) (F x') ≤ ∫ ω, dist (f (x, ω)) (f (x', ω)) ∂μ) : StronglyMeasurable F := by
  let S := {o} ∪ range f
  have : SeparableSpace S := ((finite_singleton o).isSeparable.union h.isSeparable_range).separableSpace
  have k := kuratowskiEmbedding.isometry S
  let E := Submodule.span ℝ (range (kuratowskiEmbedding S))
  have : SeparableSpace E := ((isSeparable_range k.continuous).span (R := ℝ)).separableSpace
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  obtain ⟨e, j⟩ : ∃ e : S → E, Isometry e := ⟨fun y => ⟨_, Submodule.subset_span (mem_range_self y)⟩, k⟩
  let g x : S := ⟨f x, .inr (mem_range_self x)⟩
  have G : StronglyMeasurable g := (Embedding.comp_stronglyMeasurable_iff .subtypeVal).1 h
  have I (x) : Integrable (fun ω => e (g (x, ω)) - e ⟨o, .inl rfl⟩) μ := (i x).mono'
    ((j.continuous.comp_stronglyMeasurable (G.comp_measurable measurable_prodMk_left)).sub stronglyMeasurable_const).aestronglyMeasurable
    (.of_forall fun ω => ((dist_eq_norm ..).symm.trans (j.dist_eq ..)).le)
  have d (x x') : dist (I x).toL1 (I x').toL1 = ∫ ω, dist (f (x, ω)) (f (x', ω)) ∂μ := by
    rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]
    simp only [Pi.sub_apply, sub_sub_sub_cancel_right, ← dist_eq_norm, j.dist_eq]; rfl
  refine stronglyMeasurable_of_dist (fun x => (I x).toL1) (fun a => ?_) (by simpa only [d])
  simp only [d]
  exact (h.dist (h.comp_measurable (measurable_const.prodMk measurable_snd))).integral_prod_right'.measurable

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Frobenius D Z)

theorem sqMeasurable_avg {m : α → Z → L.SubspaceFlag} {t : α → ℝ} {z : α → Z} (h : SqMeasurable fun x : α × Z => m x.1 x.2) (k : ∀ x, Marked (m x))
    (a : Measurable t) (b : Measurable z) : SqMeasurable fun x => T.avg (m x) (t x) (z x) := by
  have key {m : α → Z → L.SubspaceFlag} (h : SqMeasurable fun x : α × Z => m x.1 x.2) (k : ∀ x, Marked (m x)) : SqMeasurable fun x => T.avg (m x) 0 1 :=
    have θ : AEMeasurable (T.θ · * 1⁻¹) (weights D) := by fun_prop
    stronglyMeasurable_of_integral ((weights D).map (T.θ · * 1⁻¹)) h ⟨0⟩
      (fun x => (integrable_map_measure ((k x).d2 .zero).measurable.aestronglyMeasurable θ).2 (T.integrable_total ((k x).d2 .zero) 1))
      fun x x' => (d2_avg_le T (k x) (k x') 0 1).trans (integral_map θ ((k x).d2 (k x')).measurable.aestronglyMeasurable).ge
  have j (x) := (k x).translate (z x)⁻¹
  convert (key (m := fun x ζ => exp (Z.pos (z x) - t x) • m x (ζ * (z x)⁻¹)) ((h.comp (g := fun x : α × Z => (x.1, x.2 * (z x.1)⁻¹)) (by fun_prop)).smul (by fun_prop))
    fun x => (j x).smul (.const _)).smul (f := fun x => exp (t x - Z.pos (z x))) (by fun_prop) with x
  rw [avg_smul T (j x) _ _ (exp_pos _), T.avg_translate, Flag.smul_smul _ (exp_nonneg _) (exp_nonneg _), ← exp_add]; simp

end GaussianFoundations.SlidingFunctions.Averages
