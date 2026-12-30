import Gln.GaussianModel.Foundations.Nullstellensatz.Imaginaries.CompactInvariants

namespace RankTwoForms.Algebraicity₂.BlindNearClassOrthogonality
open Filter Topology MeasureTheory Set

variable {I J : Type} {μ : Measure (I → ℝ)} {x : I → ℝ} {U : Set (I → ℝ)}

instance instIsMeasurablyGeneratedForallRealNhds : (𝓝 x).IsMeasurablyGenerated := ⟨fun U h => by
  obtain ⟨s, u, o, l⟩ := isOpen_pi_iff.1 isOpen_interior x (mem_interior_iff_mem_nhds.2 h)
  exact ⟨_, set_pi_mem_nhds s.finite_toSet fun e m => (o e m).1.mem_nhds (o e m).2,
    .pi s.countable_toSet fun e m => (o e m).1.measurableSet, l.trans interior_subset⟩⟩

theorem mem_support : x ∈ μ.support ↔ ClusterPt x (ae μ) := by
  simp [Measure.mem_support_iff_forall, clusterPt_iff_frequently, frequently_ae_mem_iff, pos_iff_ne_zero]

class Boxed (μ : Measure (I → ℝ)) : Prop where
  out (i) : ∃ a b, ∀ᵐ t ∂μ, t i ∈ Icc a b

variable [Boxed μ]

theorem exists_limit {𝒰 : Ultrafilter (I → ℝ)} (l : 𝒰 ≤ ae μ) : ∃ x ∈ μ.support, 𝒰 ≤ 𝓝 x := by
  choose a b h using Boxed.out (μ := μ)
  choose x _ t using fun i => (isCompact_Icc (a := a i) (b := b i)).ultrafilter_le_nhds' (𝒰.map fun t : I → ℝ => t i) (by exact l (h i))
  have t : 𝒰 ≤ 𝓝 x := tendsto_id'.1 (tendsto_pi_nhds.2 t)
  exact ⟨x, mem_support.2 ((ClusterPt.of_le_nhds t).mono l), t⟩

theorem ae_of_support {p : (I → ℝ) → Prop} (o : IsOpen {t | p t}) (h : ∀ t ∈ μ.support, p t) : ∀ᵐ t ∂μ, p t :=
  mem_iff_ultrafilter.2 fun _ l => let ⟨x, m, t⟩ := exists_limit l; t (o.mem_nhds (h x m))

theorem exists_support (c : IsClosed U) (h : μ U ≠ 0) : ∃ x ∈ μ.support, x ∈ U := by
  contrapose! h; exact measure_eq_zero_iff_ae_notMem.2 (ae_of_support c.isOpen_compl h)

theorem ae_le_of_support {f g : (I → ℝ) → ℝ} (cf : Continuous f) (cg : Continuous g) (h : ∀ t ∈ μ.support, f t ≤ g t) : f ≤ᵐ[μ] g := by
  filter_upwards [ae_all_iff.2 fun n : ℕ => ae_of_support (μ := μ) (isOpen_lt cf (cg.add_const _)) fun t m =>
    lt_add_of_le_of_pos (h t m) n.one_div_pos_of_nat] with t h
  exact le_of_forall_pos_lt_add fun ε e => let ⟨n, l⟩ := exists_nat_one_div_lt e; by linarith [h n]

theorem support_map {π : (I → ℝ) → J → ℝ} (c : Continuous π) (m : Measurable π) : (μ.map π).support = π '' μ.support := by
  refine subset_antisymm (fun y h => ?_) (image_subset_iff.2 fun x h =>
    mem_support.2 ((mem_support.1 h).map c.continuousAt (Measure.tendsto_ae_map m.aemeasurable)))
  obtain ⟨𝒰, l, t⟩ := (mapClusterPt_iff_ultrafilter (F := ae μ) (u := π) (x := y)).1 <| mapClusterPt_iff_frequently.2 fun U u => by
    obtain ⟨V, v, w, l⟩ := IsMeasurablyGenerated.exists_measurable_subset u
    exact (frequently_ae_mem_iff.2 (Measure.map_apply m w ▸ ((Measure.mem_support_iff_forall y).1 h V v).ne')).mono fun _ h => l h
  obtain ⟨x, s, k⟩ := exists_limit l
  exact ⟨x, s, tendsto_nhds_unique ((c.tendsto x).mono_left k) t⟩

theorem exists_extension {F : (I → ℝ) → ℝ} {r : ℝ} (c : IsCompact U) (h : ContinuousOn F U) (r0 : 0 ≤ r) (b : ∀ t ∈ U, |F t| ≤ r) :
    ∃ G, Continuous G ∧ Measurable G ∧ (∀ t, |G t| ≤ r) ∧ EqOn G F U := by
  choose R l using fun i => (c.image (continuous_apply i)).isBounded.exists_pos_norm_le
  let v (t : ∀ i, Icc (-R i) (R i)) (i) : ℝ := t i
  let π (t : I → ℝ) (i) := projIcc _ _ (neg_le_self (l i).1.le) (t i)
  have cv : Continuous v := by fun_prop
  have cπ : Continuous π := by fun_prop
  obtain ⟨G, k, e⟩ := ContinuousMap.exists_restrict_eq_forall_mem_of_closed ⟨_, (h.comp cv.continuousOn (mapsTo_preimage ..)).domRestrict⟩
    (t := Icc (-r) r) (fun t => abs_le.1 (b _ t.2)) (by simpa) (c.isClosed.preimage cv)
  obtain ⟨D, m, d⟩ := GaussianFoundations.Nullstellensatz.Imaginaries.exists_measurable (isCompact_range cv) (G.continuous.comp cπ).continuousOn
  refine ⟨_, G.continuous.comp cπ, ?_, fun t => abs_le.2 (k _), fun t u => ?_⟩
  · rw [show G ∘ π = D ∘ v ∘ π from funext fun t => by simp [d (mem_range_self _), π, v]]
    exact m.comp (show Measurable fun (t : I → ℝ) i => max (-R i) (min (R i) (t i)) by fun_prop)
  have : v (π t) = t := funext fun i => congrArg Subtype.val (projIcc_of_mem _ (abs_le.1 ((l i).2 _ ⟨t, u, rfl⟩)))
  exact (congrArg (· ⟨π t, by simpa [this]⟩) e).trans (congrArg F this)

end RankTwoForms.Algebraicity₂.BlindNearClassOrthogonality
