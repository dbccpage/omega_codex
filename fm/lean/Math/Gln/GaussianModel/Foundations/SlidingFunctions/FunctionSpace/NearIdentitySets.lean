import Gln.GaussianModel.Foundations.Flow.HaarVolume

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Space
open Filter Topology MeasureTheory Set Metric Function
variable {Z : Flow} {d : ℕ}

theorem exists_disjoint {S : Fin d → Set Z} (p : ∀ i, volume (S i) ≠ 0) : ∃ (x : Fin d → Z) (r : Fin d → ℝ),
    Pairwise (Disjoint on fun i => ball (x i) (r i)) ∧ ∀ i, 0 < volume (ball (x i) (r i) ∩ S i) := by
  classical
  have inf (i : Fin d) : (volume.restrict (S i)).support.Infinite := fun f => p i <| by
    simpa using measure_union_null (f.measure_zero (volume.restrict (S i))) Measure.measure_compl_support
  choose t s c using fun i => (inf i).exists_subset_card_eq d
  obtain ⟨x, inj, m⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 fun I => by
    obtain rfl | ⟨i, m⟩ := I.eq_empty_or_nonempty
    · simp
    · grw [← I.subset_biUnion_of_mem t m, c, I.card_le_univ, Fintype.card_fin]
  obtain ⟨r, h, k⟩ := Pairwise.exists_mem_filter_basis_of_disjoint (l := fun i => 𝓝 (x i))
    (pairwise_disjoint_nhds.comp_of_injective inj) fun _ => nhds_basis_ball
  exact ⟨x, r, k, fun i => Measure.restrict_apply (μ := volume) (measurableSet_ball (x := x i)) ▸
    (Measure.mem_support_iff_forall _).1 (s i (m i)) _ (ball_mem_nhds _ (h i))⟩

theorem exists_sets {ι : Type} {φ : Fin d → ι → Z → ℝ} (m : ∀ k τ, Measurable (φ k τ))
    (h : ∀ a : Fin d → ℝ, (∀ τ, ∀ᵐ ζ, ∑ k, a k * φ k τ ζ = 0) → a = 0) {ε : ℝ} (p : 0 < ε) :
    ∃ (ψ : Fin d → ι → Z → ℝ) (τ : Fin d → ι) (S : Fin d → Set Z), (∀ k, ψ k ∈ Submodule.span ℝ (range φ)) ∧ Pairwise (Disjoint on S) ∧
      ∀ i, MeasurableSet (S i) ∧ Bornology.IsBounded (S i) ∧ 0 < volume (S i) ∧ ∀ ζ ∈ S i, ∑ k, |ψ k (τ i) ζ - if i = k then 1 else 0| ≤ ε := by
  let Φ (τ ζ k) := φ k τ ζ
  have mΦ (τ) : Measurable (Φ τ) := measurable_pi_iff.2 (m · τ)
  have ev (f : (Fin d → ℝ) →ₗ[ℝ] ℝ) : ∃ a : Fin d → ℝ, ∀ v, f v = ∑ k, a k * v k :=
    ⟨_, fun v => (f.pi_apply_eq_sum_univ v).trans (Finset.sum_congr rfl fun _ _ => mul_comm ..)⟩
  have top : ⊤ ≤ Submodule.span ℝ (⋃ τ, (volume.map (Φ τ)).support) := by
    by_contra n
    obtain ⟨f, n, k⟩ := Submodule.exists_le_ker_of_lt_top _ (le_top.lt_of_not_ge n)
    obtain ⟨a, e⟩ := ev f
    obtain rfl := h a fun τ => (ae_of_ae_map (mΦ τ).aemeasurable Measure.support_mem_ae).mono fun ζ m =>
      (e _).symm.trans (k (Submodule.subset_span (mem_iUnion.2 ⟨τ, m⟩)))
    exact n (LinearMap.ext (by simp [e]))
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin d) ℝ (Fin d → ℝ), ∀ i, ∃ τ, b i ∈ (volume.map (Φ τ)).support :=
    let b := Module.Basis.ofSpan top
    ⟨b.reindex (b.indexEquiv (Pi.basisFun ..)), fun i => mem_iUnion.1 (Module.Basis.ofSpan_subset top ⟨_, (b.reindex_apply ..).symm⟩)⟩
  choose τ hτ using hb
  let U (i) := {v | ∑ k, |b.coord k v - if i = k then 1 else 0| < ε}
  have o (i) : IsOpen (U i) :=
    isOpen_lt (continuous_finsetSum _ fun k _ => ((b.coord k).continuous_of_finiteDimensional.sub continuous_const).abs) continuous_const
  obtain ⟨x, r, dis, pos⟩ := exists_disjoint (S := fun i => Φ (τ i) ⁻¹' U i) fun i => by
    rw [← Measure.map_apply (mΦ _) (o i).measurableSet]
    exact ((Measure.mem_support_iff_forall _).1 (hτ i) _ ((o i).mem_nhds (by simpa [U, Finsupp.single_apply]))).ne'
  refine ⟨fun k τ ζ => b.coord k (Φ τ ζ), τ, fun i => ball (x i) (r i) ∩ Φ (τ i) ⁻¹' U i, fun k => ?_,
    fun i j n => (dis n).mono inter_subset_left inter_subset_left,
    fun i => ⟨measurableSet_ball.inter (mΦ _ (o i).measurableSet), isBounded_ball.subset inter_subset_left, pos i, fun ζ m => le_of_lt m.2⟩⟩
  exact (Submodule.mem_span_range_iff_exists_fun _).2 ((ev (b.coord k)).imp fun a e => by ext; simp only [e]; simp [Φ])

end GaussianFoundations.SlidingFunctions.Space
