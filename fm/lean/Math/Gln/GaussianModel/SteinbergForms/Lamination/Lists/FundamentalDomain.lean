import Gln.GaussianModel.SteinbergForms.Lamination.Lists.BuildingVertices
import Gln.GaussianModel.SteinbergForms.Variety.Cell.Basic

noncomputable section

namespace SteinbergForms.Lam.Lists

open SteinbergRankThree.Half SteinbergRankThree.Lam Set MeasureTheory Filter Topology Function
open SteinbergRankThree (AdicField)
open scoped Pointwise ENNReal

variable [Datum] {F : Set Gd}

scoped instance : (volume : Measure Gd).IsInvInvariant := SteinbergRankThree.Haar.isInvInvariant _

theorem toQuotientGroup_injective : Injective toTranslationGroup := (injective_iff_map_eq_one _).2 fun δ h => by
  obtain ⟨γ, rfl, e⟩ := exists_gamma (h.trans (map_one LeafGroup.toTranslationGroup).symm)
  rw [(map_eq_one_iff _ Γ.toGc_injective).1 e]; rfl

theorem groupInclusion_smul (γ : Γ) (g : LeafGroup) : LeafGroup.toTranslationGroup (γ • g) = toTranslationGroup γ * LeafGroup.toTranslationGroup g := by simp [smul_G]

theorem vertexGroup_cocompact : ∃ C : Set Gd, IsCompact C ∧ ∀ h, ∃ δ ∈ vertexGroup, toTranslationGroup δ * h ∈ C := by
  obtain ⟨C, c, n⟩ := exists_compact_mem_nhds (1 : LeafGroup)
  obtain ⟨R, k⟩ := IsLamination.cocompact (P := Hs₂) (Γ := Γ) isOpen_interior ⟨1, mem_interior_iff_mem_nhds.2 n⟩
  obtain ⟨⟨Δ, v⟩, z, m⟩ := And.intro (exists_finset_units R) exists_vertices
  refine ⟨toTranslationGroup '' Δ * LeafGroup.toTranslationGroup '' C, (Δ.finite_toSet.image _).isCompact.mul (c.image LeafGroup.isOpenEmbedding_groupInclusion.continuous), fun h => ?_⟩
  obtain ⟨δ, g, rfl⟩ := exists_mul_groupInclusion_eq h
  obtain ⟨γ, a, b⟩ := k g (unitMat δ⁻¹ • z)
  obtain ⟨ε, e, r⟩ := v _ b (by rw [smul_eq_unitMat, smul_smul]; exact isVertex_smul m _)
  exact ⟨ε * γ * δ⁻¹, (mem_vertexGroup m).2 (by simpa only [mul_smul, map_mul, smul_eq_unitMat] using r), _, ⟨ε, e, rfl⟩, _, ⟨_, interior_subset a, rfl⟩, by
    simp [groupInclusion_smul, mul_assoc]⟩

structure IsDomain (F : Set Gd) : Prop where
  measurable : MeasurableSet F
  bounded : IsCompact (closure F)
  covers (h) : ∃ δ ∈ vertexGroup, toTranslationGroup δ * h ∈ F
  packs {h δ} : h ∈ F → δ ∈ vertexGroup → toTranslationGroup δ * h ∈ F → δ = 1

theorem exists_isDomain : ∃ F, IsDomain F := by
  classical
  obtain ⟨C, c, k⟩ := vertexGroup_cocompact
  have (x : Gd) : ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ h ∈ U, ∀ δ ∈ vertexGroup, toTranslationGroup δ * h ∈ U → δ = 1 := by
    obtain ⟨B, b, n⟩ := exists_compact_mem_nhds (1 : Gd)
    have := inter_mem n (((vertexGroup_finite b).sdiff (t := {1})).image toTranslationGroup |>.isClosed.compl_mem_nhds (x := 1)
      fun ⟨δ, a, e⟩ => a.2 (toQuotientGroup_injective (by simpa)))
    obtain ⟨U, o, m, s⟩ := exists_nhds_square ((continuous_div' (G := Gd)).tendsto' (x, x) 1 (by simp) this)
    refine ⟨U, o, m, fun h a δ v b => by_contra fun n => ?_⟩
    have := @s (_, _) ⟨b, a⟩
    rw [mem_preimage, mul_div_cancel_right] at this; exact this.2 ⟨δ, ⟨⟨v, this.1⟩, n⟩, rfl⟩
  choose U o m u using this
  obtain ⟨x, s⟩ := isLindelof_univ.indexed_countable_subcover U o fun x _ => mem_iUnion.2 ⟨x, m x⟩
  let S (n) : Set Gd := ⋃ δ ∈ vertexGroup, (toTranslationGroup δ * ·) ⁻¹' (U (x n) ∩ C)
  have e {n h δ} (v : δ ∈ vertexGroup) (a : toTranslationGroup δ * h ∈ S n) : h ∈ S n :=
    let ⟨ε, w, b⟩ := mem_iUnion₂.1 a; mem_iUnion₂.2 ⟨ε * δ, mul_mem w v, by simpa [mul_assoc] using b⟩
  have i {n h} (a : h ∈ U (x n) ∩ C) : h ∈ S n := mem_iUnion₂.2 ⟨1, one_mem _, by simpa using a⟩
  have w (n) := (o (x n)).measurableSet.inter c.measurableSet
  refine ⟨⋃ n, (U (x n) ∩ C) \ ⋃ j < n, S j, .iUnion fun n => (w n).diff (.iUnion fun j => .iUnion fun _ => .iUnion fun δ => .iUnion fun _ =>
    measurable_const_mul _ (w j)), c.closure_of_subset (iUnion_subset fun _ _ a => a.1.2), fun h => ?_, fun {h δ} a v b => ?_⟩
  · have : ∃ n, h ∈ S n := let ⟨δ, v, a⟩ := k h; let ⟨n, b⟩ := mem_iUnion.1 (s (mem_univ (toTranslationGroup δ * h))); ⟨n, mem_iUnion₂.2 ⟨δ, v, b, a⟩⟩
    obtain ⟨δ, v, a⟩ := mem_iUnion₂.1 (Nat.find_spec this)
    exact ⟨δ, v, mem_iUnion.2 ⟨_, a, fun b => let ⟨j, l, b⟩ := mem_iUnion₂.1 b; Nat.find_min this l (e v b)⟩⟩
  · obtain ⟨⟨n, a, a'⟩, j, b, b'⟩ := And.intro (mem_iUnion.1 a) (mem_iUnion.1 b)
    obtain l | rfl | l := lt_trichotomy n j
    · exact (b' (mem_iUnion₂.2 ⟨n, l, e (inv_mem v) (by simpa using i a)⟩)).elim
    · exact u _ _ a.1 _ v b.1
    · exact (a' (mem_iUnion₂.2 ⟨j, l, e v (i b)⟩)).elim

instance : Countable (vertexGroup.map toTranslationGroup) := (toTranslationGroup.subgroupMap_surjective vertexGroup).countable

theorem IsDomain.fundamental (d : IsDomain F) : IsFundamentalDomain (vertexGroup.map toTranslationGroup) F := by
  refine .mk' d.measurable.nullMeasurableSet fun h => ?_
  obtain ⟨δ, v, a⟩ := d.covers h
  refine ⟨⟨_, δ, v, rfl⟩, a, ?_⟩
  rintro ⟨_, ε, w, rfl⟩ (b : toTranslationGroup ε * h ∈ F)
  obtain rfl := mul_inv_eq_one.1 (d.packs a (mul_mem w (inv_mem v)) (by simpa [mul_assoc]))
  rfl

theorem IsDomain.ne_top (d : IsDomain F) : volume F ≠ ⊤ := measure_ne_top_of_subset subset_closure d.bounded.measure_ne_top

theorem IsDomain.volume_eq (d : IsDomain F) : volume.real F = vertexVolume := by rw [vertexVolume, d.fundamental.covolume_eq_volume]; rfl

theorem vertexVolume_pos : 0 < vertexVolume :=
  let ⟨_, d⟩ := exists_isDomain; d.volume_eq ▸ ENNReal.toReal_pos (d.fundamental.measure_ne_zero (NeZero.ne _)) d.ne_top

theorem chi_pos : 0 < chi := (exists_volume m).choose_spec.1
theorem spans_chi : Spans m chi := (exists_volume m).choose_spec.2.1
theorem packs_chi : Packs m chi := (exists_volume m).choose_spec.2.2

theorem vol_rate (w : Width) : 𝔾.vol (rate • w) = (m.factorial * chi) ^ 2 * vertexVolume * 𝔾.vol w := by
  have := chi_pos; have := vertexVolume_pos
  rw [𝔾.vol_smul, rate, Real.rpow_inv_natCast_pow (by positivity) (NeZero.ne _)]

theorem _root_.SteinbergForms.Lam.rate_pos : 0 < rate := by
  have := chi_pos; have := vertexVolume_pos
  rw [rate]; positivity

variable {I : Type} [Fintype I]

def onChart (δ : I → D'ˣ) (g : I → LeafGroup) : I → Gd := fun a => (toTranslationGroup (δ a))⁻¹ * LeafGroup.toTranslationGroup (g a)

omit [Fintype I] in
theorem place_onChart (δ : I → D'ˣ) (g : I → LeafGroup) (a z) : place (g a) (unitMat (δ a) • z) = (onChart δ g a)⁻¹ • point z := by
  simp [place, onChart, point_smul, mul_smul]

theorem isOpenEmbedding_onChart (δ : I → D'ˣ) : IsOpenEmbedding (onChart δ) :=
  .piMap fun a => (Homeomorph.mulLeft (toTranslationGroup (δ a))⁻¹).isOpenEmbedding.comp LeafGroup.isOpenEmbedding_groupInclusion

theorem measurable_onChart (δ : I → D'ˣ) : Measurable (onChart δ) := (isOpenEmbedding_onChart δ).continuous.measurable

theorem volume_onChart (δ : I → D'ˣ) (Z : Set (I → LeafGroup)) : volume.real Z = haarRatio ^ Fintype.card I * volume.real (onChart δ '' Z) := by
  have m := (isOpenEmbedding_onChart δ).measurableEmbedding
  have : volume = ((volume : Measure LeafGroup).haarScalarFactor (volume.comap LeafGroup.toTranslationGroup) : ℝ≥0∞) ^ Fintype.card I • volume.comap (onChart δ) := by
    refine Measure.pi_eq fun s _ => ?_
    rw [Measure.smul_apply, m.comap_apply, show onChart δ = Pi.map fun a g => (toTranslationGroup (δ a))⁻¹ * LeafGroup.toTranslationGroup g from rfl, piMap_image_univ_pi,
      volume_pi_pi, smul_eq_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    conv_rhs => rw [Measure.isMulLeftInvariant_eq_smul volume (volume.comap LeafGroup.toTranslationGroup)]
    rw [← image_image ((toTranslationGroup (δ a))⁻¹ * ·), image_mul_left, measure_preimage_mul, ← LeafGroup.isOpenEmbedding_groupInclusion.measurableEmbedding.comap_apply]; rfl
  rw [Measure.real, this]; simp [m.comap_apply, haarRatio, Measure.real]

theorem exists_onChart {W : Set (I → LeafGroup)} (o : IsOpen W) (n : W.Nonempty) (h : I → Gd) : ∃ δ, h ∈ onChart δ '' W := by
  choose δ g e using fun a => exists_mul_groupInclusion_eq (h a)
  obtain ⟨γ, m⟩ := (DenseRange.piMap fun _ : I => denseRange_toGc).exists_mem_open (o.preimage (continuous_mul_const g))
    (n.preimage (mul_right_surjective g))
  exact ⟨fun a => γ a * (δ a)⁻¹, fun a => γ a • g a, m, funext fun a => by simp [onChart, groupInclusion_smul, ← e, mul_assoc]⟩

structure Charts (W : Set (I → LeafGroup)) (S : Set (I → Gd)) {κ : Type} (δ : κ → I → D'ˣ) (Z : κ → Set (I → LeafGroup)) : Prop where
  measurable (k) : MeasurableSet (Z k)
  nonempty (k) : (Z k).Nonempty
  subset (k) : Z k ⊆ W
  disjoint : Pairwise (Disjoint on fun k => onChart (δ k) '' Z k)
  union : ⋃ k, onChart (δ k) '' Z k = S

theorem exists_charts {W : Set (I → LeafGroup)} (o : IsOpen W) (n : W.Nonempty) {S : Set (I → Gd)} (m : MeasurableSet S) (c : IsCompact (closure S))
    {X : Type} {f : (I → Gd) → X} (r : (f '' S).Finite) (p : ∀ x, MeasurableSet (f ⁻¹' {x})) :
    ∃ (κ : Type) (_ : Fintype κ) (δ : κ → I → D'ˣ) (Z : κ → Set (I → LeafGroup)) (x : κ → X), Charts W S δ Z ∧ (∀ k, ∀ g ∈ Z k, f (onChart (δ k) g) = x k) ∧
      ∀ φ : X → ℝ, ∑ k, volume.real (Z k) * φ (x k) = haarRatio ^ Fintype.card I * ∫ h in S, φ (f h) := by
  classical
  obtain ⟨t, s⟩ := c.elim_finite_subcover (onChart · '' W) (fun δ => (isOpenEmbedding_onChart δ).isOpenMap _ o)
    fun h _ => mem_iUnion.2 (exists_onChart o n h)
  let δ (j : Fin t.card) : I → D'ˣ := t.equivFin.symm j
  have := r.to_subtype
  let Y (k : Fin t.card × f '' S) := disjointed (fun j => onChart (δ j) '' W) k.1 ∩ (S ∩ f ⁻¹' {k.2.1})
  have w (j) : MeasurableSet (onChart (δ j) '' W) := ((isOpenEmbedding_onChart _).isOpenMap _ o).measurableSet
  have y (k) : MeasurableSet (Y k) := (disjointedRec (f := fun j => onChart (δ j) '' W) (p := MeasurableSet) (fun _ j a => a.diff (w j)) (w _)).inter (m.inter (p _))
  have e (k) : onChart (δ k.1) '' (onChart (δ k.1) ⁻¹' Y k) = Y k :=
    image_preimage_eq_of_subset fun _ a => image_subset_range _ _ (disjointed_subset _ _ a.1 :)
  let κ := {k // (Y k).Nonempty}
  have : Fintype κ := .ofFinite _
  have d : Pairwise (Disjoint on fun k : κ => Y k) := fun k l n => disjoint_left.2 fun h a b => n <| Subtype.ext <|
    Prod.ext ((disjoint_disjointed _).eq (not_disjoint_iff.2 ⟨h, a.1, b.1⟩)) (Subtype.ext (a.2.2.symm.trans b.2.2))
  have u : ⋃ k : κ, Y k = S := by
    refine subset_antisymm (iUnion_subset fun _ _ a => a.2.1) fun h a => ?_
    obtain ⟨ε, i, b⟩ := mem_iUnion₂.1 (s (subset_closure a))
    obtain ⟨j, b⟩ := mem_iUnion.1 ((iUnion_disjointed (f := fun j => onChart (δ j) '' W)).ge
      (mem_iUnion.2 ⟨t.equivFin ⟨ε, i⟩, by simpa only [δ, Equiv.symm_apply_apply] using b⟩))
    exact mem_iUnion.2 ⟨⟨(j, ⟨_, h, a, rfl⟩), h, b, a, rfl⟩, b, a, rfl⟩
  refine ⟨κ, this, fun k => δ k.1.1, fun k => onChart (δ k.1.1) ⁻¹' Y k, fun k => k.1.2, ⟨fun k => measurable_onChart _ (y k),
    fun k => .of_image ((e k).symm ▸ k.2), fun k g a => (isOpenEmbedding_onChart _).injective.mem_set_image.1 (disjointed_subset _ _ a.1 :),
    by simpa only [e], by simpa only [e]⟩, fun k g a => a.2.2, fun φ => ?_⟩
  have q (k) : EqOn (fun _ => φ k.2) (fun h => φ (f h)) (Y k) := fun h a => congrArg φ a.2.2.symm
  conv_rhs => rw [← u, integral_iUnion_fintype (fun k : κ => y k) d fun k => (integrableOn_const (measure_ne_top_of_subset
    (fun _ a => subset_closure a.2.1) c.measure_ne_top)).congr_fun (q k) (y k), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [volume_onChart (δ k.1.1), e, ← setIntegral_congr_fun (y k) (q k), setIntegral_const, smul_eq_mul, mul_assoc]

end SteinbergForms.Lam.Lists
