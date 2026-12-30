import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.FullAdeles
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.LevelsAndLattice

namespace SteinbergForms

open NumberField Filter Topology MeasureTheory Function
open scoped MatrixGroups Pointwise

export SteinbergRankThree (isCompact_units_inv)

set_option linter.unusedSectionVars false

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {S : Finset (GaussianFoundations.Ideles.Place F)} {N : ℕ} {r : ℝ}

theorem Alg.exists_nhds_coords {R : Type} [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R] {V : Set (Alg B R)}
    (h : V ∈ 𝓝 0) : ∃ W ∈ 𝓝 (0 : R), ∀ x, (∀ i, coords x i ∈ W) → x ∈ V := by
  have k := (coords (B := B) (R := R)).symm.continuous.tendsto' 0 0 (map_zero _) h
  rw [mem_map, nhds_pi] at k
  obtain ⟨⟨I, W⟩, ⟨-, m⟩, s⟩ := (𝓝 (0 : R)).basis_sets.pi_self.mem_iff.1 k
  exact ⟨W, m, fun x p => by simpa using s (a := coords x) fun i _ => p i⟩

theorem Addr.isClosedEmbedding_adeles : IsClosedEmbedding fun (x : (Alg B (Away S))) i => Away.adele (Alg.coords x i) :=
  (IsClosedEmbedding.piMap fun _ => Away.isClosedEmbedding_adele).comp Alg.coords.toHomeomorph.isClosedEmbedding

theorem Addr.small_mem_nhds (h : N ≠ 0) (p : 0 < r) : Adelic.small B S N r ∈ 𝓝 0 := eventually_all.2 fun i =>
  ((continuous_apply i).comp isClosedEmbedding_adeles.continuous).tendsto' 0 0 (by simp) (GaussianFoundations.Ideles.small_mem_nhds h p)

theorem Addr.hasBasis_small : (𝓝 (0 : (Alg B (Away S)))).HasBasis (· ≠ 0) fun N : ℕ => Adelic.small B S N (N : ℝ)⁻¹ := by
  refine ⟨fun V => ⟨fun h => ?_, fun ⟨N, n, s⟩ => mem_of_superset (small_mem_nhds n (by positivity)) s⟩⟩
  obtain ⟨W, m, s⟩ := Alg.exists_nhds_coords h
  obtain ⟨N, n, k⟩ := GaussianFoundations.Ideles.exists_small_subset (Away.continuous_proj.tendsto' 0 0 (map_zero _) m)
  exact ⟨N, n, fun x p => s x fun i => by simpa using k (p i)⟩

theorem Addr.isCompact_small : IsCompact (Adelic.small B S N r) :=
  isClosedEmbedding_adeles.isCompact_preimage (isCompact_pi_infinite fun _ => GaussianFoundations.Ideles.isCompact_small)

theorem Addr.isOpen_multiples (h : N ≠ 0) : IsOpen (Adelic.multiples B S N : Set (Alg B (Away S))) := isOpen_iff_eventually.2 fun _ m => eventually_all.2 fun i =>
  ((continuous_apply i).comp isClosedEmbedding_adeles.continuous).continuousAt ((GaussianFoundations.Ideles.isOpen_multiples h).mem_nhds (m i))

theorem Addr.lattice_eq_small : (Adelic.lattice B S N : Set (Alg B (Away S))) = Adelic.small B S N 0 := by
  classical
  ext x
  have := realUnit_smul_eq_iff (x := x) (y := 0)
  simp only [smul_zero, map_zero, Pi.zero_apply] at this
  exact ⟨fun h i => ⟨norm_le_zero_iff.2 (this.1 h.1 i), h.2 i⟩, fun h => ⟨this.2 fun i => norm_le_zero_iff.1 (h i).1, fun i => (h i).2⟩⟩

theorem Addr.isCompact_lattice : IsCompact (Adelic.lattice B S N : Set (Alg B (Away S))) := by rw [lattice_eq_small]; exact isCompact_small

theorem isCompact_level : IsCompact (Adelic.level B S N : Set (Alg B (Away S))ˣ) :=
  have c := (Homeomorph.subRight (1 : (Alg B (Away S)))).isCompact_preimage.2 (Addr.isCompact_lattice (B := B) (S := S) (N := N))
  isCompact_units_inv c c

theorem level_le {N' : ℕ} (h : N ∣ N') : Adelic.level B S N' ≤ Adelic.level B S N := fun _ m => ⟨⟨m.1.1, Addr.multiples_le h m.1.2⟩, m.2.1, Addr.multiples_le h m.2.2⟩

theorem exists_level_subset {V : Set (Alg B (Away S))ˣ} (h : V ∈ 𝓝 1) : ∃ N ≠ 0, (Adelic.level B S N : Set (Alg B (Away S))ˣ) ⊆ V := by
  rw [Units.isInducing_embedProduct.nhds_eq_comap] at h
  obtain ⟨W, m, s⟩ := h
  have c : Continuous fun p : (Alg B (Away S)) × (Alg B (Away S)) => (p.1 + 1, MulOpposite.op (p.2 + 1)) := by fun_prop
  have k := c.tendsto' (0, 0) _ (by simp) m
  rw [mem_map, nhds_prod_eq] at k
  obtain ⟨N, n, k⟩ := Addr.hasBasis_small.prod_self.mem_iff.1 k
  have l {x} (m : x ∈ Adelic.lattice B S N) : x ∈ Adelic.small B S N (N : ℝ)⁻¹ := fun i =>
    GaussianFoundations.Ideles.small_mono dvd_rfl (by positivity) (Addr.lattice_eq_small.subset m i)
  exact ⟨N, n, fun x m => s (by simpa using k (Set.mk_mem_prod (l m.1) (l m.2)))⟩

theorem G.isCompact_level : IsCompact (NormOneGroup.level B S N : Set (NormOneGroup B (Away S))) := isClosed_G.isClosedEmbedding_subtypeVal.isCompact_preimage SteinbergForms.isCompact_level

theorem G.exists_level_subset {V : Set (NormOneGroup B (Away S))} (h : V ∈ 𝓝 1) : ∃ N ≠ 0, (NormOneGroup.level B S N : Set (NormOneGroup B (Away S))) ⊆ V := by
  obtain ⟨W, m, s⟩ := (mem_nhds_subtype _ _ _).1 h
  obtain ⟨N, n, k⟩ := SteinbergForms.exists_level_subset m
  exact ⟨N, n, fun _ m => s (k m)⟩

theorem FullAdeleRing.idem : Away.idem (K := F) ∅ = 1 := by simp [Away.idem]
@[simp] theorem FullAdeleRing.adele_proj (z) : Away.adele (Away.proj ∅ z : FullAdeleRing) = z := by rw [Away.adele_proj, Away.adele_one, idem, one_mul]

@[simp] theorem Full.modulus_unitOf (δ : Bˣ) : modulus (Alg.unitOf FullAdeleRing δ) = 1 := by
  have : Away.idele (unitReducedNorm (Alg.unitOf FullAdeleRing δ)) = GaussianFoundations.Ideles.diag (Units.map baseReducedNorm δ) := Units.ext <| by
    rw [Away.val_idele, val_unitNrd, val_unitAddr, reducedNorm_of₂, ← Away.proj_algebraMap, FullAdeleRing.adele_proj, FullAdeleRing.idem, sub_self, add_zero]; rfl
  rw [modulus, MonoidHom.comp_apply, MonoidHom.comp_apply, this, GaussianFoundations.Ideles.inorm_diag]

theorem FullAdeleRing.finite {C : Set FullAdeleRing} (h : IsCompact C) : (algebraMap F FullAdeleRing ⁻¹' C).Finite :=
  (GaussianFoundations.Ideles.finite_of_isCompact (h.image Away.continuous_adele)).subset fun a m =>
    ⟨_, m, FullAdeleRing.adele_proj _⟩

theorem Full.finite {C : Set (Full B)} (h : IsCompact C) : (Alg.of FullAdeleRing ⁻¹' C).Finite :=
  ((Set.Finite.pi' fun i => FullAdeleRing.finite (h.image ((continuous_apply i).comp Alg.coords.continuous))).preimage
    (basisD B).equivFun.injective.injOn).subset fun a m i => ⟨_, m, Alg.coord_of a i⟩

theorem Full.eventually_round {V : Set (Full B)} (h : V ∈ 𝓝 0) : ∀ᶠ x in GaussianFoundations.Ideles.fine F, ∀ u, ∃ a, Away.proj ∅ x.1 • (Alg.of FullAdeleRing a + u) ∈ V := by
  obtain ⟨W, w, s⟩ := Alg.exists_nhds_coords h
  filter_upwards [GaussianFoundations.Ideles.exists_round (Away.continuous_proj.tendsto' 0 0 (map_zero _) w)] with x k u
  obtain ⟨g, k, -⟩ := k 0
  obtain ⟨a, e⟩ := (basisD B).equivFun.surjective fun i => -g (x.1 * Away.adele (Alg.coords u i))
  refine ⟨a, s _ fun i => ?_⟩
  convert Set.mem_preimage.1 (k (x.1 * Away.adele (Alg.coords u i))) using 1
  rw [map_smul, map_add, Pi.smul_apply, Pi.add_apply, Alg.coord_of, ← (basisD B).equivFun_apply, e]
  simp only [GaussianFoundations.Ideles.site, smul_eq_mul, map_zero, map_neg, map_sub, map_add, map_mul, Away.proj_adele, Away.proj_algebraMap]
  ring

theorem Full.cocompact_add : ∃ C : Set (Full B), IsCompact C ∧ ∀ u, ∃ a, Alg.of FullAdeleRing a + u ∈ C := by
  obtain ⟨C, c, m⟩ := exists_compact_mem_nhds (0 : Full B)
  obtain ⟨i, k⟩ := ((GaussianFoundations.Ideles.tendsto_shrink 1).eventually (eventually_round m)).exists
  exact ⟨_, (Homeomorph.smul (Units.map (Away.proj ∅).toMonoidHom (GaussianFoundations.Ideles.shrink (K := F) 1 i))).isCompact_preimage.2 c, k⟩

theorem Full.exists_compact_away (s : S.Nonempty) {V : Set (Alg B (Away S))} (h : V ∈ 𝓝 0) :
    ∃ C : Set (Full B), IsCompact C ∧ ∀ u, ∃ a, Alg.of FullAdeleRing a + u ∈ C ∧ Alg.of _ a + Alg.map (FullAdeleRing.away S) u ∈ V := by
  obtain ⟨v, s⟩ := s
  obtain ⟨C, c, m⟩ := exists_compact_mem_nhds (0 : Full B)
  obtain ⟨ε, p, k⟩ := GaussianFoundations.Ideles.eventually_fine.1 <| eventually_round <| inter_mem m <|
    (Alg.continuous_map (Away.continuous_restrict S.empty_subset)).tendsto' 0 0 (map_zero _) h
  obtain ⟨j, l⟩ := GaussianFoundations.Ideles.exists_pow_lt v p
  have e : Away.proj S (GaussianFoundations.Ideles.primeIdele v).1 = 1 := Scal.ext (by simp) fun w k => by
    simp [GaussianFoundations.Ideles.ev_primeIdele_ne (ne_of_mem_of_not_mem s k).symm]
  refine ⟨_, (Homeomorph.smul (Units.map (Away.proj ∅).toMonoidHom (GaussianFoundations.Ideles.primeIdele v ^ j))).isCompact_preimage.2 c, fun u =>
    (k (GaussianFoundations.Ideles.primeIdele v ^ j) (by simpa using l.le) u).imp fun a m => ⟨m.1, ?_⟩⟩
  have := Set.mem_preimage.1 m.2
  rwa [Alg.map_smul, Away.restrict_proj, Units.val_pow_eq_pow_val, map_pow, e, one_pow, one_smul, map_add, Alg.map_of] at this

theorem Alg.denseRange_of (s : S.Nonempty) : DenseRange (of (B := B) (Away S)) := fun x => mem_closure_iff_nhds.2 fun _ h => by
  obtain ⟨_, -, k⟩ := Full.exists_compact_away s ((continuous_add_const x).tendsto' 0 x (zero_add x) h)
  obtain ⟨u, e⟩ := map_surjective (Away.restrict_surjective S.empty_subset) (-x)
  obtain ⟨a, -, k⟩ := k u
  exact ⟨_, by simpa [e] using k, a, rfl⟩

namespace Removed

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] (Λ : Removed B S p ι)

theorem modulus_unitOf (δ : Bˣ) : modulus (Alg.unitOf (Away S) δ) = (∏ i, ‖((Λ.prime i).mat δ).det‖)⁻¹ := by
  have h := Λ.modulus_eq (Alg.unitOf _ δ)
  rw [Λ.units_unitOf, Full.modulus_unitOf] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem finite {C C'} (h : IsCompact C) (h' : IsCompact C') : {a : B | Alg.of (Away S) a ∈ C ∧ (fun i => (Λ.prime i).mat a) ∈ C'}.Finite :=
  (Full.finite (Λ.equiv.toHomeomorph.isCompact_preimage.2 (h.prod h'))).subset fun a m => show Λ.equiv _ ∈ C ×ˢ C' by simpa using m

theorem exists_compact_mat [Nonempty ι] {V : Set (Alg B (Away S))} (h : V ∈ 𝓝 0) :
    ∃ C, IsCompact C ∧ ∀ u s, ∃ a, Alg.of _ a + u ∈ V ∧ (fun i => (Λ.prime i).mat a) + s ∈ C := by
  obtain ⟨C, c, k⟩ := Full.exists_compact_away ⟨_, Λ.mem_iff.2 ⟨Classical.arbitrary ι, rfl⟩⟩ h
  refine ⟨_, c.image (map_continuous Λ.equiv).snd, fun u s => ?_⟩
  obtain ⟨x, rfl, e⟩ := Λ.exists_full u s
  exact (k x).imp fun a m => ⟨m.2, _, m.1, funext fun i => by simp [e]⟩

theorem exists_compact_addr {V : Set (ι → Mat ℚ_[p])} (h : V ∈ 𝓝 0) :
    ∃ C, IsCompact C ∧ ∀ u s, ∃ a, Alg.of (Away S) a + u ∈ C ∧ (fun i => (Λ.prime i).mat a) + s ∈ V := by
  obtain ⟨C, c, m⟩ := exists_compact_mem_nhds (0 : Full B)
  obtain ⟨j, k⟩ := ((GaussianFoundations.Ideles.tendsto_shrink 1).eventually <| Full.eventually_round <| inter_mem m <|
    (map_continuous Λ.equiv).snd.tendsto' 0 0 (congrArg Prod.snd (map_zero Λ.equiv)) h).exists
  refine ⟨_, ((Homeomorph.smul (Units.map (Away.proj ∅).toMonoidHom (GaussianFoundations.Ideles.shrink (K := F) 1 j))).isCompact_preimage.2 c).image
    (map_continuous Λ.equiv).fst, fun u s => ?_⟩
  obtain ⟨x, rfl, e⟩ := Λ.exists_full u s
  refine (k x).imp fun a m => ⟨⟨Alg.of _ a + x, m.1, by simp⟩, ?_⟩
  convert Set.mem_preimage.1 m.2 using 1
  ext1 i; simp [e, SplitPrime.split_val, GaussianFoundations.Ideles.shrink]

theorem denseRange_mat : DenseRange fun a i => (Λ.prime i).mat a := fun x => mem_closure_iff_nhds.2 fun _ h => by
  obtain ⟨_, -, k⟩ := Λ.exists_compact_addr ((continuous_add_const x).tendsto' 0 x (zero_add x) h)
  obtain ⟨a, -, k⟩ := k 0 (-x)
  exact ⟨_, by simpa using k, a, rfl⟩

end Removed

end SteinbergForms
