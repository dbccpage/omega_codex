import Gln.GaussianModel.MaassForms.Curve.Divisor

noncomputable section

namespace Maass.Morphisms

open MeasureTheory Filter Topology Function Pointwise

variable {G G' : HaarGroup}

section

variable {H : OpenSubgroup G'} (f : H.toSubgroup →* G) (c : Continuous f) (s : Surjective f)
include c s

theorem isOpenMap : IsOpenMap f :=
  have : LocallyCompactSpace H.toSubgroup := H.isOpen.locallyCompactSpace
  have : SecondCountableTopology H.toSubgroup := TopologicalSpace.Subtype.secondCountableTopology (H : Set G')
  f.isOpenMap_of_sigmaCompact s c

theorem isCompact_preimage (k : IsCompact (f ⁻¹' {1})) {K : Set G} (h : IsCompact K) : IsCompact (f ⁻¹' K) := by
  have : LocallyCompactSpace H.toSubgroup := H.isOpen.locallyCompactSpace
  choose N a n using fun g => exists_compact_mem_nhds (surjInv s g)
  obtain ⟨t, -, l⟩ := h.elim_nhds_subcover (f '' N ·) fun g _ => by simpa only [surjInv_eq] using (isOpenMap f c s).image_mem_nhds (n g)
  refine ((t.isCompact_biUnion fun g _ => a g).mul k).of_isClosed_subset (h.isClosed.preimage c) fun x m => ?_
  obtain ⟨g, i, u, j, e⟩ := Set.mem_iUnion₂.1 (l m)
  exact ⟨u, Set.mem_biUnion i j, u⁻¹ * x, by simp [e], by simp⟩

theorem exists_integral (k : IsCompact (f ⁻¹' {1})) :
    ∃ r : ℝ, 0 < r ∧ ∀ φ : G → ℝ, Continuous φ → ∫ x, φ (f x) ∂(volume.comap Subtype.val) = r * ∫ g, φ g := by
  have : BorelSpace H.toSubgroup := Subtype.borelSpace (H : Set G')
  have := Measure.IsHaarMeasure.comap (mH := inferInstance) (volume : Measure G') (f := H.toSubgroup.subtype) H.isOpen.isOpenEmbedding_subtypeVal
  let μ := (volume : Measure G').comap H.toSubgroup.subtype
  have := Measure.isHaarMeasure_map μ f c s (CocompactMap.tendsto_of_forall_preimage fun _ => isCompact_preimage f c s k)
  refine ⟨(μ.map f).haarScalarFactor volume, Measure.haarScalarFactor_pos_of_isHaarMeasure _ _, fun φ h => ?_⟩
  refine (integral_map (μ := μ) c.aemeasurable h.aestronglyMeasurable).symm.trans ?_
  conv_lhs => rw [Measure.isMulLeftInvariant_eq_smul (μ.map f) volume]
  exact integral_smul_nnreal_measure _ _

end

theorem tendsto_integral_sq : Tendsto (fun α : Profile G => (∫ g, α g ^ 2) / α.mass) (thin G) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a h => .of_forall fun α => h.trans_le (div_nonneg (by positivity) α.mass_nonneg), fun ε p => ?_⟩
  filter_upwards [thin_le (half_pos p), thin_mass_pos] with α l m
  refine lt_of_le_of_lt ((div_le_iff₀ m).2 ?_) (half_lt_self p)
  rw [α.mass_eq_integral, ← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall fun g => sq_nonneg _) (α.integrable.const_mul _) (.of_forall fun g => by nlinarith [l g, α.nonneg g])

variable {P : Type} [MulAction G P] [LocallyFree G P]

theorem tendsto_far {I : Type} {z : I → P} {f : Filter I} {ψ : Profile G} (p : 0 < ψ 1)
    (h : ∀ i, ∀ᶠ j in f, Disjoint (ψ.about (z j)) (ψ.about (z i))) : Tendsto z f (far G P) := fun s m => by
  obtain ⟨t, l, n⟩ := exists_net (s := .range z \ s) (mem_of_superset m fun _ a b => b.2 a) ((ψ.continuous.tendsto 1).eventually_const_lt p)
  have : ∀ᶠ j in f, ∀ x ∈ t, Disjoint (ψ.about (z j)) (ψ.about x) := t.eventually_all.2 fun x m => (l m).1.elim fun i e => e ▸ h i
  refine this.mono fun j d => by_contra fun o => ?_
  obtain ⟨x, m, u, q, e⟩ := n (z j) ⟨⟨j, rfl⟩, o⟩
  exact (Divisor.disjoint_def.1 (d x m) (z j)).elim (Divisor.about_pos.2 ⟨1, p, one_smul ..⟩).ne' (Divisor.about_pos.2 ⟨u, q, e⟩).ne'

variable (G) in
theorem exists_pos : ∃ ψ : Profile G, 0 < ψ 1 :=
  let ⟨ψ, h, _⟩ := exists_profile_nhds (G := G) univ_mem; ⟨ψ, h.self_of_nhds ▸ one_pos⟩

end Maass.Morphisms
