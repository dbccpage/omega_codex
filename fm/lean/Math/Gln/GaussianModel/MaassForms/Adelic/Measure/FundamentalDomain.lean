import Mathlib

noncomputable section
namespace Maass.Adelic.AdelicHaarMeasure
open Filter Topology MeasureTheory Set
open scoped Pointwise Uniformity
variable {G : Type} [Group G] [MeasurableSpace G] {Λ Λ' : Subgroup G} {s : Set G}

structure Transversal (Λ : Subgroup G) (s : Set G) : Prop where
  measurable : MeasurableSet s
  meets (g) : ∃ γ ∈ Λ, g * γ ∈ s
  unique : ∀ g ∈ s, ∀ h ∈ s, g⁻¹ * h ∈ Λ → g = h

theorem Transversal.fundamental (h : Transversal Λ s) (μ : Measure G) : IsFundamentalDomain Λ.op s μ :=
  .mk' h.measurable.nullMeasurableSet fun g => by
    obtain ⟨γ, a, b⟩ := h.meets g
    refine ⟨⟨.op γ, a⟩, b, fun δ c => Subtype.ext (MulOpposite.unop_injective (mul_left_cancel (h.unique (g * δ.1.unop) c _ b ?_)))⟩
    simpa [mul_assoc] using mul_mem (inv_mem (Subgroup.mem_op.1 δ.2)) a

variable [TopologicalSpace G] [IsTopologicalGroup G]

omit [MeasurableSpace G] in
theorem polish [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] : PolishSpace G := by
  let := IsTopologicalGroup.rightUniformSpace G
  have : IsRightUniformGroup G := ⟨rfl⟩
  have : (𝓤 G).IsCountablyGenerated := comap.isCountablyGenerated _ _
  have := IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace (G := G)
  infer_instance

variable [BorelSpace G]

theorem exists_transversal_nhds [SecondCountableTopology G] (Λ : Subgroup G) [DiscreteTopology Λ] (x : G) : ∃ s ∈ 𝓝 x, Transversal Λ s := by
  classical
  obtain ⟨W, w, e⟩ := nhds_inter_eq_singleton_of_mem_discrete (s := (Λ : Set G)) ⟨‹_›⟩ Λ.one_mem
  have (g : G) : ∃ V, IsOpen V ∧ g ∈ V ∧ ∀ x ∈ V, ∀ y ∈ V, x⁻¹ * y ∈ Λ → x = y := by
    have := (continuous_fst.inv.mul continuous_snd).tendsto' (g, g) 1 (by simp) w
    rw [mem_map, nhds_prod_eq] at this
    obtain ⟨V, a, b⟩ := (nhds_basis_opens g).prod_self.mem_iff.1 this
    exact ⟨V, a.2, a.1, fun x m y n l => inv_mul_eq_one.1 (e.le ⟨b (mk_mem_prod m n), l⟩)⟩
  choose V o m u using this
  obtain ⟨F, c⟩ := isLindelof_univ.indexed_countable_subcover V o fun g _ => mem_iUnion_of_mem g (m g)
  let f (n : ℕ) : G := n.casesOn x F
  have t g : ∃ n, ∃ γ ∈ Λ, g * γ ∈ V (f n) := let ⟨n, h⟩ := mem_iUnion.1 (c (mem_univ g)); ⟨n + 1, 1, by simpa⟩
  refine ⟨{g | ∃ n, g ∈ V (f n) ∧ ∀ k < n, ¬∃ γ ∈ Λ, g * γ ∈ V (f k)}, mem_of_superset ((o x).mem_nhds (m x)) fun g h => ⟨0, h, by simp⟩, ?_, fun g => ?_, ?_⟩
  · refine measurableSet_setOfPred.2 (.exists fun n => (o _).measurableSet.mem.and (.forall fun k => measurable_const.imp (.not ?_)))
    simpa using (isOpen_biUnion fun γ (_ : γ ∈ (Λ : Set G)) => (o (f k)).preimage (continuous_mul_const γ)).measurableSet.mem
  · obtain ⟨γ, a, b⟩ := Nat.find_spec (t g)
    exact ⟨γ, a, _, b, fun k l ⟨δ, c, d⟩ => Nat.find_min _ l ⟨_, mul_mem a c, mul_assoc g γ δ ▸ d⟩⟩
  · rintro g ⟨n, a, b⟩ h ⟨k, c, d⟩ l
    obtain rfl : n = k := le_antisymm (not_lt.1 fun i => b k i ⟨_, l, by simpa⟩) (not_lt.1 fun i => d n i ⟨_, inv_mem l, by simpa⟩)
    exact u _ g a h c l

theorem exists_transversal [SecondCountableTopology G] (Λ : Subgroup G) [DiscreteTopology Λ] : ∃ s, Transversal Λ s :=
  (exists_transversal_nhds Λ 1).imp fun _ => And.right

theorem Transversal.exists_section [Countable Λ] (h : Transversal Λ s) : ∃ σ : G ⧸ Λ → G, Measurable σ ∧ (∀ x, ↑(σ x) = x) ∧ range σ = s := by
  have (x : G ⧸ Λ) : ∃ g ∈ s, ↑g = x := let ⟨γ, a, b⟩ := h.meets x.out; ⟨_, b, by simp [a]⟩
  choose σ m e using this
  have k g (l : g ∈ s) : σ g = g := h.unique _ (m _) g l (QuotientGroup.eq.1 (e g))
  refine ⟨σ, QuotientGroup.measurable_from_quotient.2 fun A a => ?_, e, (range_subset_iff.2 m).antisymm fun g l => ⟨g, k g l⟩⟩
  convert MeasurableSet.iUnion fun γ : Λ => (a.inter h.measurable).preimage (measurable_mul_const γ.1)
  ext g; rw [mem_iUnion]
  exact ⟨fun l => ⟨⟨_, QuotientGroup.eq.1 (e g).symm⟩, by simpa [m] using l⟩, fun ⟨γ, b, c⟩ => by rw [← k _ c] at b; simpa using b⟩

theorem Transversal.preimage (h : Transversal Λ s) (f : G ≃* G) (c : Continuous f) (e : ∀ g, f g ∈ Λ ↔ g ∈ Λ') : Transversal Λ' (f ⁻¹' s) where
  measurable := c.measurable h.measurable
  meets g := let ⟨γ, a, b⟩ := h.meets (f g); ⟨f.symm γ, by simpa [← e], by simpa⟩
  unique g a k b l := f.injective (h.unique _ a _ b (by simpa using (e _).2 l))

theorem Transversal.exists_sub {ι : Type} [Fintype ι] (h : Transversal Λ s) (l : Λ' ≤ Λ) {σ : ι → G} (m : ∀ i, σ i ∈ Λ)
    (u : ∀ γ ∈ Λ, ∃! i, (σ i)⁻¹ * γ ∈ Λ') (μ : Measure G) [μ.IsMulRightInvariant] : ∃ t, Transversal Λ' t ∧
      ∀ A : Set (G ⧸ Λ), MeasurableSet A → μ ((↑) ⁻¹' A ∩ t) = Fintype.card ι * μ ((↑) ⁻¹' A ∩ s) := by
  have k {g g' i j} (a : g * (σ i)⁻¹ ∈ s) (b : g' * (σ j)⁻¹ ∈ s) (c : g⁻¹ * g' ∈ Λ') : i = j ∧ g = g' := by
    have e := h.unique _ a _ b (by simpa [mul_assoc] using mul_mem (m i) (mul_mem (l c) (inv_mem (m j))))
    obtain rfl : i = j := (u _ (m j)).unique (by rw [← mul_eq_of_eq_mul_inv e] at c; simpa [mul_assoc] using c) (by simp)
    simpa using e
  refine ⟨⋃ i, (· * (σ i)⁻¹) ⁻¹' s, ⟨.iUnion fun i => measurable_mul_const _ h.measurable, fun g => ?_, ?_⟩, fun A a => ?_⟩
  · obtain ⟨γ, a, b⟩ := h.meets g
    obtain ⟨i, c, -⟩ := u _ (inv_mem a)
    exact ⟨_, inv_mem c, mem_iUnion_of_mem i (by simpa [mul_assoc] using b)⟩
  · simp only [mem_iUnion]; exact fun g ⟨i, a⟩ g' ⟨j, b⟩ c => (k a b c).2
  · have e i : μ ((↑) ⁻¹' A ∩ (· * (σ i)⁻¹) ⁻¹' s) = μ ((↑) ⁻¹' A ∩ s) := by
      rw [← measure_preimage_mul_right μ (σ i)⁻¹ (_ ∩ s)]; congr 1; ext; simp [m]
    rw [inter_iUnion, measure_iUnion (fun i j n => disjoint_left.2 fun g a b => n (k a.2 b.2 (by simp)).1)
      fun i => (QuotientGroup.measurable_coe a).inter (measurable_mul_const _ h.measurable)]
    simp only [e, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem invInvariant [SecondCountableTopology G] [LocallyCompactSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] : μ.IsInvInvariant := by
  have e := Measure.isMulLeftInvariant_eq_smul μ.inv μ
  generalize μ.inv.haarScalarFactor μ = c at e
  obtain ⟨K, k, n⟩ := exists_compact_mem_nhds (1 : G)
  have : μ (K ∪ K⁻¹) = c * μ (K ∪ K⁻¹) := by simpa [union_comm] using congr($e (K ∪ K⁻¹))
  obtain rfl : c = 1 := mod_cast (ENNReal.mul_eq_right (μ.measure_pos_of_mem_nhds (mem_of_superset n subset_union_left)).ne'
    (k.union k.inv).measure_ne_top).1 this.symm
  exact ⟨by simpa using e⟩

end Maass.Adelic.AdelicHaarMeasure
