import Gln.GaussianModel.SteinbergForms.Leaf.LabelledFunctions.Data

namespace SteinbergForms.Leaf.Setting

open GaussianFoundations Maass RankTwoForms Filter Topology MeasureTheory Set
open SteinbergRankThree (AdicField)
open SteinbergRankThree.Datum (ℓ)
open scoped Pointwise MatrixGroups

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] (L : Setting K n Γ G)

structure Domain (H : Subgroup SL(n, ℚ_[ℓ])) where
  J : Type
  [fintype : Fintype J]
  leaves : J → Set G
  point : J → G
  shift : J → SL(n, ℚ_[ℓ])
  point_mem (j) : point j ∈ leaves j
  measurable (j) : MeasurableSet (leaves j)
  subset (j) : leaves j ⊆ L.window
  unique (g b) : ∃! p : Γ × J, L.toG p.1 * g ∈ leaves p.2 ∧ (shift p.2)⁻¹ * (L.toSL p.1 * b) ∈ H

attribute [instance] Domain.fintype

theorem Domain.volume_pos {L : Setting K n Γ G} {H} (D : L.Domain H) : 0 < ∑ j, volume.real (D.leaves j) := by
  have := L.topGroup; have := L.borel; have := L.haar; have := L.countableLattice
  refine (Finset.sum_nonneg fun _ _ => measureReal_nonneg).lt_of_ne' fun h => NeZero.ne (volume (univ : Set G)) ?_
  refine measure_mono_null (fun g _ => mem_iUnion.2 ((D.unique g 1).exists.imp fun _ => And.left))
    (measure_iUnion_null (s := fun p : Γ × D.J => (L.toG p.1 * ·) ⁻¹' D.leaves p.2) fun p => ?_)
  rw [measure_preimage_mul, ← measureReal_eq_zero_iff (measure_ne_top_of_subset ((D.subset _).trans subset_closure) L.isCompact_window.measure_ne_top)]
  exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => measureReal_nonneg).1 h _ (by simp)

theorem exists_fine {O : Set G} (s : O ⊆ L.window) (o : IsOpen O) (e : O.Nonempty) : ∃ C, IsCompact C ∧ ∀ H : Subgroup SL(n, ℚ_[ℓ]),
    IsOpen (H : Set SL(n, ℚ_[ℓ])) → IsCompact (H : Set SL(n, ℚ_[ℓ])) → ∀ U ∈ 𝓝 (1 : G), ∃ D : L.Domain H, ∀ j, D.shift j ∈ C ∧ D.leaves j ⊆ O ∩ D.point j • U := by
  have := L.topGroup; have := L.borel; have := L.t2; have := L.locallyCompact; have := L.countableLattice
  obtain ⟨A, a, i, l⟩ := exists_compact_subset o e.some_mem
  obtain ⟨C, c, h⟩ := L.cocompact isOpen_interior ⟨_, i⟩
  refine ⟨C, c, fun H oH cH U u => ?_⟩
  have (x : A ×ˢ C) : ∃ B, (x.1.1 ∈ B ∧ IsOpen B) ∧ ∀ p ∈ B ×ˢ B, p.1 ∈ O ∧ p.1⁻¹ * p.2 ∈ U ∧ ∀ γ, x.1.2⁻¹ * (L.toSL γ * x.1.2) ∈ H → L.toG γ * p.1 = p.2 → γ = 1 := by
    refine (nhds_basis_opens x.1.1).prod_self.eventually_iff.1 ?_
    obtain ⟨N, k, m⟩ := exists_compact_mem_nhds (1 : G)
    have f := ((L.proper k (cH.image (f := (x.1.2 * · * x.1.2⁻¹)) (by fun_prop))).sdiff (t := {1})).image L.toG
    rw [← nhds_prod_eq]
    filter_upwards [continuousAt_fst (o.mem_nhds (l x.2.1)), Continuous.tendsto' (f := fun p : G × G => p.1⁻¹ * p.2) (by fun_prop) (x.1.1, x.1.1) 1 (by simp) u,
      Continuous.tendsto' (f := fun p : G × G => p.2 * p.1⁻¹) (by fun_prop) (x.1.1, x.1.1) 1 (by simp)
        (inter_mem m (f.isClosed.compl_mem_nhds fun ⟨γ, a, b⟩ => a.2 (L.injective (by simpa))))] with p a b d
    exact ⟨a, b, fun γ m e => by_contra fun z => d.2 ⟨γ, ⟨⟨by simpa [← e] using d.1, _, m, by simp⟩, z⟩, by simp [← e]⟩⟩
  choose B b k using this
  obtain ⟨t, cover⟩ := (a.prod c).elim_finite_subcover (fun x : A ×ˢ C => B x ×ˢ ((x.1.2⁻¹ * ·) ⁻¹' H)) (fun x => (b x).2.prod (oH.preimage (by fun_prop)))
    fun x m => mem_iUnion.2 ⟨⟨x, m⟩, (b ⟨x, m⟩).1, by simp⟩
  obtain ⟨r, inj⟩ := Countable.exists_injective_nat t
  let R (x : t) (g b) := ∃ γ, L.toG γ * g ∈ B x ∧ x.1.1.2⁻¹ * (L.toSL γ * b) ∈ H
  have move {x g b b'} (γ) (m : b'⁻¹ * (L.toSL γ * b) ∈ H) : R x (L.toG γ * g) b' ↔ R x g b :=
    ⟨fun ⟨δ, p, q⟩ => ⟨δ * γ, by simpa [mul_assoc] using p, by simpa [mul_assoc] using mul_mem q m⟩,
      fun ⟨δ, p, q⟩ => ⟨δ * γ⁻¹, by simpa [mul_assoc] using p, by simpa [mul_assoc] using mul_mem q (inv_mem m)⟩⟩
  let Z (x : t) := {g ∈ B x | ∀ y, R y g x.1.1.2 → r x ≤ r y}
  have := Fintype.ofFinite {x // (Z x).Nonempty}
  have sub (x) : Z x ⊆ O := fun g m => (k _ (g, g) ⟨m.1, m.1⟩).1
  refine ⟨⟨{x // (Z x).Nonempty}, (Z ·), (·.2.some), (·.1.1.1.2), (·.2.some_mem), fun x => ?_, fun x => (sub x).trans s, fun g β => ?_⟩,
    fun x => ⟨x.1.1.2.2, fun g m => ⟨sub x m, mem_smul_set_iff_inv_smul_mem.2 (k _ (_, g) ⟨x.2.some_mem.1, m.1⟩).2.1⟩⟩⟩
  · exact (b _).2.measurableSet.inter (Measurable.setOf <| .forall fun y =>
      .imp (.exists fun γ => .and ((b _).2.preimage (continuous_const_mul _)).measurableSet.mem measurable_const) measurable_const)
  obtain ⟨x, ⟨γ, p, q⟩, least⟩ := exists_min_image {x | R x g β} r (toFinite _) (by
    obtain ⟨γ, p, q⟩ := h g β
    obtain ⟨x, m, z⟩ := mem_iUnion₂.1 (cover (mk_mem_prod (interior_subset p) q))
    exact ⟨⟨x, m⟩, γ, z⟩)
  have m : L.toG γ * g ∈ Z x := ⟨p, fun y z => least y ((move γ q).1 z)⟩
  refine ⟨(γ, ⟨x, _, m⟩), ⟨m, q⟩, fun ⟨δ, y, _⟩ ⟨p', q'⟩ => ?_⟩
  obtain rfl : x = y := inj ((least y ⟨δ, p'.1, q'⟩).antisymm (p'.2 x ((move δ q').2 ⟨γ, p, q⟩)))
  exact Prod.ext (mul_inv_eq_one.1 ((k _ (_, _) ⟨p, p'.1⟩).2.2 (δ * γ⁻¹) (by simpa [mul_assoc] using mul_mem q' (inv_mem q)) (by simp [mul_assoc]))) rfl

end SteinbergForms.Leaf.Setting
