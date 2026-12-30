import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.PeriodicPoints.FixedVertex

noncomputable section
namespace SteinbergRankThree.Gauss.Count.Points
open Maass Filter Topology MeasureTheory
open scoped MatrixGroups Pointwise

theorem exists_null_frontier {X : Type} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [SFinite μ] {x : X} {V} (h : V ∈ 𝓝 x) : ∃ U ⊆ V, IsOpen U ∧ x ∈ U ∧ μ (frontier U) = 0 := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  obtain ⟨ε, p, l⟩ := Metric.mem_nhds_iff.1 h
  obtain ⟨r, m, z⟩ := exists_null_frontier_thickening μ {x} p
  exact ⟨_, (Metric.ball_subset_ball m.2.le).trans l, Metric.isOpen_ball, Metric.mem_ball_self m.1, by simpa using z⟩

theorem exists_small {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] {V W : Set H} (v : V ∈ 𝓝 1) (w : W ∈ 𝓝 1) :
    ∃ B, (B ∈ 𝓝 1 ∧ IsCompact B) ∧ ∀ x : H × H, x ∈ B ×ˢ B → x.1⁻¹ * x.2 ∈ V ∧ x.2 * x.1⁻¹ ∈ W := by
  refine (compact_basis_nhds (1 : H)).prod_self.eventually_iff.1 ?_
  rw [← nhds_prod_eq]
  exact .and (ContinuousAt.eventually_mem (by fun_prop) (by simpa)) (ContinuousAt.eventually_mem (by fun_prop) (by simpa))

theorem exists_tile {H : HaarGroup} {O : Set H} (o : IsOpen O) (p : 0 < volume.real O) {t : ℝ} (l : t < 1) : ∃ (χ : Profile H) (B : Set H),
    0 < χ 1 ∧ (∀ u, χ u ≤ 1) ∧ t * volume.real O ≤ χ.area ∧ IsOpen B ∧ B.Nonempty ∧ ∀ᶠ g in 𝓝 1, ∀ h ∈ B, ∀ u ∈ tsupport χ, g * (u * h) ∈ O := by
  obtain ⟨z, f⟩ := ENNReal.toReal_pos_iff.1 p
  obtain ⟨h, m⟩ := nonempty_of_measure_ne_zero z.ne'
  have w := o.preimage (continuous_mul_const h)
  obtain ⟨C, s, c, v⟩ := w.exists_lt_isCompact (μ := volume) (r := .ofReal (t * volume.real O)) (by
    rw [measure_preimage_mul_right, ← ofReal_measureReal f.ne, ENNReal.ofReal_lt_ofReal_iff p]; exact mul_lt_of_lt_one_left p l)
  obtain ⟨U, u, a, b, -⟩ := exists_open_between_and_isCompact_closure (c.insert 1) w (Set.insert_subset (by simpa) s)
  obtain ⟨χ, one, r, le⟩ := exists_profile (c.insert 1) u a
  have : ∀ᶠ x : H × H in 𝓝 (1, h), ∀ u ∈ tsupport χ, x.1 * (u * x.2) ∈ O := χ.hasCompactSupport.eventually_forall_of_forall_eventually fun u m =>
    (o.preimage (f := fun x : (H × H) × H => x.1.1 * (x.2 * x.1.2)) (by fun_prop)).mem_nhds (by simpa using b (closure_mono r m))
  obtain ⟨V, B, i, j, k, n, e⟩ := mem_nhds_prod_iff'.1 this
  refine ⟨χ, B, by simp [one], le, ?_, k, ⟨h, n⟩, mem_of_superset (i.mem_nhds j) fun g a h b => @e (g, h) ⟨a, b⟩⟩
  refine ((ENNReal.ofReal_le_iff_le_toReal c.measure_ne_top).1 v.le).trans (.trans ?_ (setIntegral_le_integral (s := C) ?_ (.of_forall fun _ => sq_nonneg _)))
  · rw [setIntegral_congr_fun c.measurableSet (g := 1) fun u m => by simp [one u (.inr m)]]; simp [Measure.real]
  · simp only [sq]
    exact (χ.continuous.mul χ.continuous).integrable_of_hasCompactSupport χ.hasCompactSupport.mul_right

variable [Datum]

theorem exists_packing {K : OpenSubgroup SL(3, ℚ_[ℓ])} (c : IsCompact (K : Set SL(3, ℚ_[ℓ]))) {V : Set G} (h : V ∈ 𝓝 1) :
    ∃ (n : ℕ) (O : Fin n → Set G), (∀ a, IsOpen (O a) ∧ ∀ g ∈ O a, ∀ g' ∈ O a, g⁻¹ * g' ∈ V) ∧
      (∀ a b δ, Γ.toSL δ ∈ K → ∀ g ∈ O a, Γ.toG δ * g ∈ O b → a = b ∧ δ = 1) ∧
      volume.real Γ.domain ≤ (∑ a, volume.real (O a)) * volume.real (K : Set SL(3, ℚ_[ℓ])) := by
  obtain ⟨W, w, free⟩ := Γ.exists_nhds_free c
  obtain ⟨B, ⟨b, k⟩, small⟩ := exists_small h w
  obtain ⟨U, s, o, one, null⟩ := exists_null_frontier volume b
  have u := k.closure_of_subset s
  obtain ⟨C, k, cover⟩ := Γ.exists_compact_G K.mem_nhds_one
  obtain ⟨t, -, l⟩ := k.elim_nhds_subcover (· • closure U) fun g _ => by simpa using mem_of_superset (o.mem_nhds one) subset_closure
  obtain ⟨n, g, e⟩ := t.finite_toSet.fin_embedding
  let A a := {x | ∃ δ, Γ.toSL δ ∈ K ∧ Γ.toG δ * x ∈ g a • closure U}
  have closed (a) : IsClosed (A a) := by
    rw [show A a = ⋃ δ, {x | Γ.toSL δ ∈ K ∧ Γ.toG δ * x ∈ g a • closure U} by ext; rw [Set.mem_iUnion]; rfl]
    refine LocallyFinite.isClosed_iUnion (fun x => ?_) fun δ => isClosed_const.inter ((isClosed_closure.smul _).preimage (continuous_const_mul _))
    obtain ⟨N, k, m⟩ := exists_compact_mem_nhds x
    exact ⟨N, m, (Γ.finite ((u.smul (g a)).mul k.inv) c).subset fun δ ⟨y, i, j⟩ => ⟨⟨_, i.2, _, Set.inv_mem_inv.2 j, mul_inv_cancel_right ..⟩, i.1⟩⟩
  have inv {a δ x} (m : Γ.toSL δ ∈ K) : Γ.toG δ * x ∈ A a → x ∈ A a := fun ⟨ε, i, j⟩ =>
    ⟨ε * δ, map_mul Γ.toSL ε δ ▸ mul_mem i m, by rwa [map_mul, mul_assoc]⟩
  let R a := ⋂ b < a, (A b)ᶜ
  refine ⟨n, fun a => g a • U ∩ R a, fun a => ⟨(o.smul _).inter ((Set.finite_Iio a).isOpen_biInter fun b _ => (closed b).1), ?_⟩, fun a b δ m x i j => ?_, ?_⟩
  · rintro _ ⟨⟨x, i, rfl⟩, -⟩ _ ⟨⟨y, j, rfl⟩, -⟩
    simpa [mul_assoc] using (@small (x, y) ⟨s i, s j⟩).1
  · obtain rfl : a = b := le_antisymm (not_lt.1 fun l => Set.mem_iInter₂.1 i.2 b l ⟨δ, m, Set.smul_set_mono subset_closure j.1⟩)
      (not_lt.1 fun l => Set.mem_iInter₂.1 j.2 a l ⟨δ⁻¹, by simpa, by simpa using Set.smul_set_mono subset_closure i.1⟩)
    refine ⟨rfl, free δ (g a) 1 ?_ (by simpa)⟩
    simpa [mul_assoc] using (@small (_, _) ⟨s (Set.mem_smul_set_iff_inv_smul_mem.1 i.1), s (Set.mem_smul_set_iff_inv_smul_mem.1 j.1)⟩).2
  let S := ⋃ a, g a • closure U ∩ R a
  have : volume Γ.domain ≤ volume (S ×ˢ (K : Set SL(3, ℚ_[ℓ]))) := by
    rw [Γ.isFundamentalDomain.measure_eq_tsum (S ×ˢ _)]
    refine (measure_mono fun x m => ?_).trans (measure_iUnion_le _)
    obtain ⟨δ, i, j⟩ := cover x.1 x.2
    obtain ⟨y, z, i⟩ := Set.mem_iUnion₂.1 (l i)
    obtain ⟨a, rfl⟩ := e.ge z
    obtain ⟨a, ⟨ε, k, r⟩, min⟩ := wellFounded_lt.has_min {a | Γ.toG δ * x.1 ∈ A a} ⟨a, 1, by simp, by simpa using i⟩
    exact Set.mem_iUnion.2 ⟨(⟨_, ε * δ, rfl⟩ : Γ.diag.range)⁻¹, Set.mem_inv_smul_set_iff.2 (by
      show Γ.diag (ε * δ) * x ∈ _
      rw [map_mul, mul_assoc]
      exact ⟨Set.mem_iUnion.2 ⟨a, r, Set.mem_iInter₂.2 fun b l h => min b (inv k h) l⟩, K.mul_mem k j⟩), m⟩
  have f : volume S ≠ ⊤ := measure_ne_top_of_subset (Set.iUnion_mono fun _ => Set.inter_subset_left) (isCompact_iUnion fun a => u.smul (g a)).measure_ne_top
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top f c.measure_ne_top) (this.trans (Measure.prod_prod _ _).le)).trans ?_
  rw [ENNReal.toReal_mul]
  refine mul_le_mul_of_nonneg_right ((measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun a _ => ?_)) measureReal_nonneg
  exact (measureReal_congr (((smul_set_ae_eq _).2 (closure_ae_eq_of_null_frontier null)).inter .rfl)).le

theorem exists_opens {V : Set Gt} (h : V ∈ 𝓝 1) : ∃ (α : Type) (_ : Fintype α) (O : α → Set Gt) (I : α → Set SL(3, ℚ_[ℓ])),
    (∀ a, IsOpen (O a) ∧ IsInertCompactOpen (I a) ∧ O a ⊆ Set.range G.toGt ∧ ∀ g ∈ O a, ∀ g' ∈ O a, g * g'⁻¹ ∈ V) ∧
    3 / 4 * (scale * volume.real Γ.domain) < ∑ a, volume.real (O a) * volume.real (I a) ∧
    ∀ a b, ∀ x ∈ fixedBy (I a), ∀ x' ∈ fixedBy (I b), ∀ h ∈ O a, ∀ h' ∈ O b, h • x.point = h' • x'.point → a = b ∧ x = x' := by
  obtain ⟨K, I, k, apart⟩ := exists_vertices
  have E := G.isOpenEmbedding_toGt
  choose n O o free le using fun i => exists_packing (k i).1 (E.continuous.tendsto' 1 1 (map_one _) h)
  refine ⟨Σ i, Fin (n i), inferInstance, fun a => G.toGt '' (O a.1 a.2)⁻¹, fun a => I a.1,
    fun a => ⟨E.isOpenMap _ (o ..).1.inv, (k _).2.1, Set.image_subset_range .., ?_⟩, ?_, ?_⟩
  · rintro _ ⟨g, i, rfl⟩ _ ⟨g', j, rfl⟩
    simpa using (o ..).2 _ i _ j
  · have p : 0 < volume.real Γ.domain := ENNReal.toReal_pos (Γ.isFundamentalDomain.measure_ne_zero (NeZero.ne _))
      (measure_ne_top_of_subset subset_closure Γ.exists_domain.choose_spec.2.1.measure_ne_top)
    have v (S : Set G) : volume.real (G.toGt '' S⁻¹) = scale * volume.real S := by
      rw [Measure.real, ← E.measurableEmbedding.comap_apply, comap_toGt]; simp [Measure.real]
    have l (i) := mul_lt_mul_of_pos_left ((le i).trans_lt (mul_lt_mul_of_pos_left (k i).2.2 (pos_of_mul_pos_left (p.trans_le (le i)) measureReal_nonneg)))
      (NNReal.coe_pos.2 scale_pos)
    simp only [Fintype.sum_sigma, v, ← Finset.sum_mul, ← Finset.mul_sum, Fin.sum_univ_three]
    linarith [l 0, l 1, l 2]
  rintro ⟨i, a⟩ ⟨j, b⟩ x ⟨δ, d, f⟩ x' ⟨δ', d', f'⟩ _ ⟨g, m, rfl⟩ _ ⟨g', m', rfl⟩ e
  obtain ⟨ε, r, rfl⟩ := CMPoint.eq_iff.1 e
  replace r : unitAddr ε = (g'⁻¹ * g).1 := congrArg Subtype.val (eq_inv_mul_of_mul_eq r.symm)
  lift ε to Γ using unitAddr_mem_G.1 (r ▸ Subtype.prop _)
  have c : Commute (ε * δ * ε⁻¹) δ' := Subtype.ext (Units.ext ((Special.mem_field_iff _ f' ((k j).2.1.inert d').1).1 (Half.Hs.conj_mem_field f ε.1)))
  obtain ⟨rfl, s⟩ := apart i j _ d _ d' (Γ.toSL ε) (by simpa only [map_mul, map_inv] using c.map Γ.toSL)
  obtain ⟨rfl, rfl⟩ := free i a b ε s _ m (by simpa [show Γ.toG ε = g'⁻¹ * g from Subtype.ext r] using m')
  exact ⟨rfl, (one_smul ..).symm⟩

theorem exists_tiles {V₀ : Set 𝔾} (h : V₀ ∈ 𝓝 1) : ∃ (α : Type) (_ : Fintype α) (χ : α → Profile 𝔾) (O : α → Set G) (I : α → Set SL(3, ℚ_[ℓ])),
    (∀ a, tsupport (χ a) ⊆ V₀ ∧ 0 < χ a 1 ∧ ∀ u, χ a u ≤ 1) ∧ (∀ a, IsOpen (O a) ∧ (O a).Nonempty ∧ IsInertCompactOpen (I a)) ∧
    3 / 4 * (scale * volume.real Γ.domain) < ∑ a, (χ a).area * volume.real (I a) ∧
    ∃ V ∈ 𝓝 (1 : Gt), ∀ a b, ∀ x ∈ fixedBy (I a), ∀ x' ∈ fixedBy (I b), ∀ h ∈ O a, ∀ h' ∈ O b, ∀ u u' : Gt, u ∈ tsupport (χ a) → u' ∈ tsupport (χ b) →
      ∀ g ∈ V, g • u • G.toGt h • x.point = u' • G.toGt h' • x'.point → a = b ∧ x = x' := by
  obtain ⟨α, _, O, I, o, l, apart⟩ := exists_opens h
  obtain ⟨t, lt, l⟩ := (((continuous_mul_const _).tendsto' (1 : ℝ) _ (one_mul _)).eventually_const_lt l).exists_lt
  choose χ B one le area b n m using fun a : {a // 0 < volume.real (O a)} => exists_tile (H := 𝔾) (o a).1 a.2 lt
  have sub (a) : B a ⊆ O a := fun h j => by simpa using (m a).self_of_nhds h j 1 (subset_tsupport _ (one a).ne')
  refine ⟨_, inferInstance, χ, (G.toGt ⁻¹' B ·), (I ·), fun a => ⟨fun u k => ?_, one a, le a⟩,
    fun a => ⟨(b a).preimage G.isOpenEmbedding_toGt.continuous, (n a).preimage' ((sub a).trans (o a).2.2.1), (o a).2.1⟩, l.trans_le ?_, _,
    eventually_all.2 m, fun a b x i x' i' h j h' j' u u' k k' g v e => ?_⟩
  · obtain ⟨h, j⟩ := n a
    simpa using (o a).2.2.2 _ ((m a).self_of_nhds h j u k) _ (sub a j)
  · rw [← Fintype.sum_subtype_add_sum_subtype fun a => 0 < volume.real (O a), add_eq_left.2, Finset.mul_sum]
    · exact Finset.sum_le_sum fun a _ => (mul_assoc ..).ge.trans (mul_le_mul_of_nonneg_right (area a) measureReal_nonneg)
    · exact Finset.sum_eq_zero fun a _ => mul_eq_zero_of_left (measureReal_nonneg.eq_of_not_lt a.2).symm _
  · exact (apart a b x i x' i' _ (v a _ j u k) _ ((m b).self_of_nhds _ j' u' k') (by simpa only [mul_smul, one_smul] using e)).imp_left Subtype.ext

end SteinbergRankThree.Gauss.Count.Points
