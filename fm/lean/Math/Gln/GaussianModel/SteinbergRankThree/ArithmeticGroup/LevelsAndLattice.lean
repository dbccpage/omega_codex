import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.FullAdeles
import Gln.GaussianModel.Foundations.Ideles.SiteEquidistribution

namespace SteinbergRankThree

open NumberField Filter Topology MeasureTheory Function
open scoped MatrixGroups Pointwise

theorem isCompact_units_inv {A : Type*} [Monoid A] [TopologicalSpace A] [T1Space A] [ContinuousMul A] {C C' : Set A}
    (h : IsCompact C) (h' : IsCompact C') : IsCompact {x : Aˣ | x.1 ∈ C ∧ x⁻¹.1 ∈ C'} :=
  Units.isClosedEmbedding_embedProduct.isCompact_preimage (h.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.2 h'))

variable [Datum] {N : ℕ} {r : ℝ}

theorem Alg.exists_nhds_coords {R : Type} [CommRing R] [Algebra E R] [TopologicalSpace R] [IsTopologicalRing R] {V : Set (Alg R)}
    (h : V ∈ 𝓝 0) : ∃ W ∈ 𝓝 (0 : R), ∀ x, (∀ i, coords x i ∈ W) → x ∈ V := by
  have k := (coords (R := R)).symm.continuous.tendsto' 0 0 (map_zero _) h
  rw [mem_map, nhds_pi] at k
  obtain ⟨⟨I, W⟩, ⟨-, m⟩, s⟩ := (𝓝 (0 : R)).basis_sets.pi_self.mem_iff.1 k
  exact ⟨W, m, fun x p => by simpa using s (a := coords x) fun i _ => p i⟩

theorem Addr.isClosedEmbedding_adeles : IsClosedEmbedding fun (x : Addr) i => Away.adele (Alg.coords x i) :=
  (IsClosedEmbedding.piMap fun _ => Away.isClosedEmbedding_adele).comp Alg.coords.toHomeomorph.isClosedEmbedding

theorem Addr.small_mem_nhds (h : N ≠ 0) (p : 0 < r) : small N r ∈ 𝓝 0 := eventually_all.2 fun i =>
  ((continuous_apply i).comp isClosedEmbedding_adeles.continuous).tendsto' 0 0 (by simp) (GaussianFoundations.Ideles.small_mem_nhds h p)

theorem Addr.hasBasis_small : (𝓝 (0 : Addr)).HasBasis (· ≠ 0) fun N : ℕ => small N (N : ℝ)⁻¹ := by
  refine ⟨fun V => ⟨fun h => ?_, fun ⟨N, n, s⟩ => mem_of_superset (small_mem_nhds n (by positivity)) s⟩⟩
  obtain ⟨W, m, s⟩ := Alg.exists_nhds_coords h
  obtain ⟨N, n, k⟩ := GaussianFoundations.Ideles.exists_small_subset (Away.continuous_proj.tendsto' 0 0 (map_zero _) m)
  exact ⟨N, n, fun x p => s x fun i => by simpa using k (p i)⟩

theorem Addr.isCompact_small : IsCompact (small N r) :=
  isClosedEmbedding_adeles.isCompact_preimage (isCompact_pi_infinite fun _ => GaussianFoundations.Ideles.isCompact_small)

theorem Addr.isOpen_multiples (h : N ≠ 0) : IsOpen (multiples N : Set Addr) := isOpen_iff_eventually.2 fun _ m => eventually_all.2 fun i =>
  ((continuous_apply i).comp isClosedEmbedding_adeles.continuous).continuousAt ((GaussianFoundations.Ideles.isOpen_multiples h).mem_nhds (m i))

theorem Addr.lattice_eq_small : (lattice N : Set Addr) = small N 0 := by
  classical
  ext x
  have := realUnit_smul_eq_iff (x := x) (y := 0)
  simp only [smul_zero, map_zero, Pi.zero_apply] at this
  exact ⟨fun h i => ⟨norm_le_zero_iff.2 (this.1 h.1 i), h.2 i⟩, fun h => ⟨this.2 fun i => norm_le_zero_iff.1 (h i).1, fun i => (h i).2⟩⟩

theorem Addr.isCompact_lattice : IsCompact (lattice N : Set Addr) := lattice_eq_small ▸ isCompact_small

theorem isCompact_level : IsCompact (level N : Set Addrˣ) :=
  have c := (Homeomorph.subRight (1 : Addr)).isCompact_preimage.2 (Addr.isCompact_lattice (N := N))
  isCompact_units_inv c c

theorem level_le {M : ℕ} (h : N ∣ M) : level M ≤ level N := fun _ m => ⟨⟨m.1.1, Addr.multiples_le h m.1.2⟩, m.2.1, Addr.multiples_le h m.2.2⟩

theorem exists_level_subset {V : Set Addrˣ} (h : V ∈ 𝓝 1) : ∃ N ≠ 0, (level N : Set Addrˣ) ⊆ V := by
  rw [Units.isInducing_embedProduct.nhds_eq_comap] at h
  obtain ⟨W, m, s⟩ := h
  have c : Continuous fun p : Addr × Addr => (p.1 + 1, MulOpposite.op (p.2 + 1)) := by fun_prop
  have k := c.tendsto' (0, 0) _ (by simp) m
  rw [mem_map, nhds_prod_eq] at k
  obtain ⟨N, n, k⟩ := Addr.hasBasis_small.prod_self.mem_iff.1 k
  have l {x} (m : x ∈ Addr.lattice N) : x ∈ Addr.small N (N : ℝ)⁻¹ := fun i =>
    GaussianFoundations.Ideles.small_mono dvd_rfl (by positivity) (Addr.lattice_eq_small.subset m i)
  exact ⟨N, n, fun x m => s (by simpa using k (Set.mk_mem_prod (l m.1) (l m.2)))⟩

theorem G.isCompact_level : IsCompact (G.level N : Set G) := isClosed_G.isClosedEmbedding_subtypeVal.isCompact_preimage SteinbergRankThree.isCompact_level

theorem G.exists_level_subset {V : Set G} (h : V ∈ 𝓝 1) : ∃ N ≠ 0, (G.level N : Set G) ⊆ V := by
  obtain ⟨W, m, s⟩ := (mem_nhds_subtype _ _ _).1 h
  obtain ⟨N, n, k⟩ := SteinbergRankThree.exists_level_subset m
  exact ⟨N, n, fun _ m => s (k m)⟩

theorem Away.continuous_idele_lam : Continuous (Away.idele (v := lam)) :=
  (Full.ideles.symm.continuous.comp (.prodMk_left 1)).congr Full.ideles_symm_one

@[fun_prop] theorem continuous_modulus : Continuous modulus := GaussianFoundations.Ideles.continuous_inorm.comp (Away.continuous_idele_lam.comp continuous_unitNrd)

theorem modulus_unitAddr (δ : Dˣ) : modulus (unitAddr δ) = ‖(matL δ).det‖⁻¹ := by
  have h := Full.inorm_map_reducedNorm (Full.unitOf δ)
  rw [show Units.map reducedNorm₂ (Full.unitOf δ) = GaussianFoundations.Ideles.diag (Units.map divisionReducedNorm δ) from Units.ext (reducedNorm_of _),
    GaussianFoundations.Ideles.inorm_diag, Full.units_unitOf, Full.val_unitOf, Full.mat_of] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem finite_scal {C : Set Scal} {C' : Set ℚ_[ℓ]} (h : IsCompact C) (h' : IsCompact C') : {a : E | algebraMap E Scal a ∈ C ∧ embL a ∈ C'}.Finite :=
  (GaussianFoundations.Ideles.finite_of_isCompact ((h.prod h').image continuous_scalEquiv_symm)).subset fun a m =>
    ⟨(_, _), m, scalEquiv.symm_apply_eq.2 (scalEquiv_algebraMap a).symm⟩

theorem Scal.eventually_eq {C : Set ℚ_[ℓ]} (h : IsCompact C) (b : E) :
    ∀ᶠ x in 𝓝 (algebraMap E Scal b), ∀ a, algebraMap E Scal a = x → embL a ∈ C → a = b := by
  obtain ⟨V, c, m⟩ := exists_compact_mem_nhds (algebraMap E Scal b)
  have := ((finite_scal c h).inter_of_left {a | a ≠ b}).eventually_all.2 fun a k =>
    eventually_ne_nhds ((algebraMap E Scal).injective.ne (Ne.symm k.2))
  filter_upwards [m, this]
  rintro _ p q a rfl k
  by_contra n
  exact q a ⟨⟨p, k⟩, n⟩ rfl

theorem G.isOpenEmbedding_toGt : IsOpenEmbedding G.toGt := by
  refine ⟨IsEmbedding.inclusion G_le_Gt, G.toGt.range.isOpen_of_mem_nhds (g := 1) ?_⟩
  have c : Continuous fun h : Gt => SteinbergRankThree.reducedNorm₂ h.1.1 := continuous_reducedNorm₂.comp (Units.continuous_val.comp continuous_subtype_val)
  have d : Continuous fun h : Gt => SteinbergRankThree.modulus h.1⁻¹ := continuous_modulus.comp continuous_subtype_val.inv
  filter_upwards [(c.tendsto' 1 _ (by simp)).eventually (Scal.eventually_eq (isCompact_closedBall 0 2) 1),
    (d.tendsto' 1 1 (by simp)).eventually_le_const one_lt_two] with h p q
  obtain ⟨δ, g, e⟩ := mem_Gt.1 h.2
  have n : algebraMap E Scal (divisionReducedNorm δ) = SteinbergRankThree.reducedNorm₂ h.1.1 := by simp [← e]
  refine ⟨⟨h, mem_G.2 ?_⟩, rfl⟩
  rw [← n, p _ n (by simpa [← e, modulus_unitAddr] using q), map_one]

theorem finite_addr {C : Set Addr} {C' : Set (M3 ℚ_[ℓ])} (h : IsCompact C) (h' : IsCompact C') : {a : D | addr a ∈ C ∧ matL a ∈ C'}.Finite :=
  ((Set.Finite.pi' fun i => finite_scal (h.image ((continuous_apply i).comp Alg.coords.continuous))
    (h'.image ((continuous_apply i).comp coordsL.continuous))).preimage basisD.equivFun.injective.injOn).subset
      fun a m i => ⟨⟨_, m.1, Alg.coord_of a i⟩, _, m.2, coordsL_matL a i⟩

theorem Full.eventually_round {V : Set Addr} {V' : Set (M3 ℚ_[ℓ])} (h : V ∈ 𝓝 0) (h' : V' ∈ 𝓝 0) :
    ∀ᶠ x in GaussianFoundations.Ideles.fine E, ∀ u m, ∃ a : D, (ideles x).1 • (SteinbergRankThree.addr a + u) ∈ V ∧ (ideles x).2 • (matL a + m) ∈ V' := by
  obtain ⟨W, w, s⟩ := Alg.exists_nhds_coords (continuous_equiv.tendsto' 0 0 (map_zero _) (prod_mem_nhds h h'))
  filter_upwards [GaussianFoundations.Ideles.exists_round w] with x k u m
  obtain ⟨g, k, -⟩ := k 0
  obtain ⟨a, e⟩ := basisD.equivFun.surjective fun i => -g (x.1 * Alg.coords (equiv.symm (u, m)) i)
  have := s (x.1 • (Alg.of _ a + equiv.symm (u, m))) fun i => by
    convert k (x.1 * Alg.coords (equiv.symm (u, m)) i) using 1
    rw [map_smul, map_add, Pi.smul_apply, Pi.add_apply, Alg.coord_of, ← basisD.equivFun_apply, e, map_neg, GaussianFoundations.Ideles.site, smul_eq_mul]
    ring
  exact ⟨a, by simpa [Units.smul_def] using this⟩

theorem exists_compact_addr {V : Set (M3 ℚ_[ℓ])} (h : V ∈ 𝓝 0) : ∃ C : Set Addr, IsCompact C ∧ ∀ u m, ∃ a : D, addr a + u ∈ C ∧ matL a + m ∈ V := by
  obtain ⟨C, c, n⟩ := exists_compact_mem_nhds (0 : Addr)
  obtain ⟨i, k⟩ := ((GaussianFoundations.Ideles.tendsto_shrink 1).eventually (Full.eventually_round n h)).exists
  have e : (Full.ideles (GaussianFoundations.Ideles.shrink 1 i)).2 = 1 := by ext; simp [GaussianFoundations.Ideles.shrink]
  simp only [e, one_smul] at k
  exact ⟨_, (Homeomorph.smul (Full.ideles (GaussianFoundations.Ideles.shrink 1 i)).1).isCompact_preimage.2 c, k⟩

theorem exists_compact_matL {V : Set Addr} (h : V ∈ 𝓝 0) : ∃ C : Set (M3 ℚ_[ℓ]), IsCompact C ∧ ∀ u m, ∃ a : D, addr a + u ∈ V ∧ matL a + m ∈ C := by
  have : LocallyCompactSpace (M3 ℚ_[ℓ]) := inferInstanceAs (LocallyCompactSpace (Fin 3 → Fin 3 → ℚ_[ℓ]))
  obtain ⟨C, c, n⟩ := exists_compact_mem_nhds (0 : M3 ℚ_[ℓ])
  obtain ⟨ε, p, k⟩ := GaussianFoundations.Ideles.eventually_fine.1 (Full.eventually_round h n)
  obtain ⟨t, z, l⟩ := NormedField.exists_norm_lt ℚ_[ℓ] p
  specialize k (Full.ideles.symm (1, .mk0 t (norm_pos_iff.1 z))) (by simpa [Full.inorm_ideles_symm] using l.le)
  simp only [ContinuousMulEquiv.apply_symm_apply, one_smul] at k
  exact ⟨_, (Homeomorph.smul (Units.mk0 t (norm_pos_iff.1 z))).isCompact_preimage.2 c, k⟩

theorem denseRange_addr : DenseRange addr := fun x => mem_closure_iff_nhds.2 fun _ h => by
  obtain ⟨_, -, k⟩ := exists_compact_matL ((continuous_add_const x).tendsto' 0 x (zero_add x) h)
  obtain ⟨a, k, -⟩ := k (-x) 0
  exact ⟨_, by simpa using k, a, rfl⟩

theorem denseRange_matL : DenseRange matL := fun x => mem_closure_iff_nhds.2 fun _ h => by
  obtain ⟨_, -, k⟩ := exists_compact_addr ((continuous_add_const x).tendsto' 0 x (zero_add x) h)
  obtain ⟨a, -, k⟩ := k 0 (-x)
  exact ⟨_, by simpa using k, a, rfl⟩

end SteinbergRankThree
