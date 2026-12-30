import Gln.GaussianModel.FormsAsCovers.Period.Measure

namespace FormsAsCovers.Period

open GaussianFoundations Filter Topology TopologicalSpace

variable {Z : Flow} {𝒯 : AddSubmonoid (Z → ℝ)} {E : Set (Z → ℝ)}

theorem IsDenseProfileMonoid.exists_countable (h : IsDenseProfileMonoid 𝒯) (count : E.Countable) (le : E ⊆ 𝒯) : ∃ 𝒮 ≤ 𝒯, E ⊆ 𝒮 ∧ Countable 𝒮 ∧ IsDenseProfileMonoid 𝒮 := by
  choose D sub c dense using fun I : Finset (countableBasis Z) =>
    (IsSeparable.of_separableSpace {χ : C(Z, ℝ) | ⇑χ ∈ 𝒯 ∧ Function.support χ ⊆ ⋃ V ∈ I, V.1}).exists_countable_dense_subset
  let G := E ∪ ⋃ I, (⇑) '' D I
  have l : AddSubmonoid.closure G ≤ 𝒯 := AddSubmonoid.closure_le.2 (Set.union_subset le (Set.iUnion_subset fun I => Set.forall_mem_image.2 fun _ m => (sub I m).1))
  refine ⟨_, l, fun _ m => AddSubmonoid.subset_closure (.inl m), ?_, fun m => h.profile (l m), fun {φ ψ} a b i => ?_⟩
  · have : Countable G := (count.union (Set.countable_iUnion fun I => (c I).image _)).to_subtype
    have : Countable (FreeAddMonoid G) := inferInstanceAs (Countable (List G))
    rw [AddSubmonoid.closure_eq_mrange]; exact (Set.countable_range _).to_subtype
  obtain ⟨η, pos, gap⟩ := a.compact.exists_forall_le' (b.2.sub a.2).continuousOn (a := 0) fun σ m => sub_pos.2 (i σ m)
  obtain ⟨χ, m, u, v⟩ := h.exists_below (δ := η / 3) b (by positivity)
  have k : IsCompact {σ | η / 3 ≤ ψ σ} := b.3.of_isClosed_subset (isClosed_le continuous_const b.2) fun _ m => subset_closure (lt_of_lt_of_le (by positivity) m).ne'
  obtain ⟨I, small, fin, cover⟩ := k.elim_finite_subcover_image (b := {V : countableBasis Z | ∀ σ ∈ V.1, η / 6 < ψ σ}) (c := (↑))
    (fun V _ => isOpen_of_mem_countableBasis V.2) fun σ (m : η / 3 ≤ ψ σ) =>
      let ⟨V, x, y, z⟩ := (isBasis_countableBasis Z).exists_subset_of_mem_open (show σ ∈ {σ | η / 6 < ψ σ} from lt_of_lt_of_le (by linarith) m)
        (isOpen_lt continuous_const b.2)
      Set.mem_biUnion (x := ⟨V, x⟩) z y
  obtain ⟨χ', n, near⟩ := ((mem_closure_iff_frequently.1 (dense fin.toFinset (a := ⟨χ, (h.profile m).2⟩) ⟨m, fun σ z => by
    simpa only [fin.mem_toFinset] using cover (a := σ) (le_of_lt (by simpa using (h.profile m).support_le v z))⟩)).and_eventually
      (Metric.tendstoUniformlyOn_iff.1 (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 tendsto_id _ b.3) (η / 6) (by positivity))).exists
  refine ⟨χ', AddSubmonoid.subset_closure (.inr (Set.mem_iUnion.2 ⟨_, _, n, rfl⟩)), fun σ => ?_, fun σ => ?_⟩
  · obtain z | z := eq_or_ne (φ σ) 0
    · exact z.trans_le ((h.profile (sub _ n).1).1 σ)
    have : |χ σ - χ' σ| < _ := near σ (subset_closure ((a.1 σ).trans_lt (i σ (subset_closure z))).ne')
    linarith [abs_lt.1 this, u σ, show η ≤ ψ σ - φ σ from gap σ (subset_closure z)]
  obtain z | z := eq_or_ne (χ' σ) 0
  · exact z.trans_le (b.1 σ)
  obtain ⟨V, x, y⟩ := Set.mem_iUnion₂.1 ((sub _ n).2 z)
  have p := small (fin.mem_toFinset.1 x) σ y
  have : |χ σ - χ' σ| < _ := near σ (subset_closure (p.trans' (by positivity)).ne')
  obtain l | l := le_max_iff.1 (v σ) <;> linarith [abs_lt.1 this]

end FormsAsCovers.Period
