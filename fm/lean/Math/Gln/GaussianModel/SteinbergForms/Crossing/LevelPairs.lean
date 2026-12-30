import Gln.GaussianModel.SteinbergForms.Model.Defs
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.LocalNorms
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HasseSchilling
import Gln.GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.InducedFunctions

noncomputable section
namespace SteinbergForms.Crossing
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Function
open SteinbergRankThree.Decomposition (hom hom_mem)

variable [Datum] {N : ℕ} {h h' : (Full D)ˣ}

variable (N) in
def steady : Subgroup (Full D)ˣ where
  carrier := {h | h ∈ CM.units ∧ ∃ z, ∃ k ∈ Adelic.level D ∅ N, central z * k = h}
  one_mem' := ⟨one_mem _, 1, 1, one_mem _, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨u, z, k, l, rfl⟩ ⟨u', z', k', l', rfl⟩
    exact ⟨mul_mem u u', z * z', _, mul_mem l l', by rw [map_mul]; exact Commute.mul_mul_mul_comm (Units.ext (Algebra.commutes z'.1 k.1)) ..⟩
  inv_mem' := by
    rintro _ ⟨u, z, k, l, rfl⟩
    exact ⟨inv_mem u, z⁻¹, _, inv_mem l, by rw [mul_inv_rev, ← map_inv]; exact Units.ext (Algebra.commutes z⁻¹.1 k⁻¹.1)⟩

theorem units_mem_nhds : (CM.units : Set (Full D)ˣ) ∈ 𝓝 1 := (eventually_all_finset primesOverEll).2 fun v _ => by
  have c : Continuous fun h : (Full D)ˣ => Away.fin v (Finset.notMem_empty v) (unitReducedNorm h).1 := by fun_prop
  exact mem_of_superset (((IsUltrametricDist.isOpen_sphere 0 one_ne_zero).preimage c).mem_nhds (by simp)) fun _ h => by simpa using h

theorem eventually_steady (pos : N ≠ 0) : ∀ᶠ h in 𝓝 (1 : (Full D)ˣ), ∃ h' ∈ steady N, unitReducedNorm h' = unitReducedNorm h := by
  have near : ∀ᶠ h in 𝓝 (1 : (Full D)ˣ), h.1 - 1 ∈ Adelic.multiples D ∅ N :=
    ((Addr.isOpen_multiples pos).preimage (Units.continuous_val.sub continuous_const)).mem_nhds (by simp)
  filter_upwards [near, (continuous_inv.tendsto' 1 1 inv_one).eventually near, units_mem_nhds] with h a b u
  obtain ⟨x, nx, z, e⟩ := exists_reducedNorm_eq_central_real (B := D) (reducedNorm₂ h.1)
  have lat {y : Full D} (l : y - 1 ∈ Adelic.multiples D ∅ N) : (1 - Adelic.realUnit ∅) • (y - 1) ∈ Adelic.lattice D ∅ N :=
    ⟨Addr.mem_finite.2 (by rw [smul_smul, show Adelic.realUnit ∅ * (1 - Adelic.realUnit ∅) = 0 from Scal.ext (by simp) (by simp), zero_smul]),
      Addr.mem_multiples_iff_fin.2 fun v o => by simpa using Addr.mem_multiples_iff_fin.1 l v o⟩
  have i : IsIdempotentElem (Adelic.realUnit ∅) := Scal.ext (by simp) (by simp)
  generalize Adelic.realUnit ∅ = ε at e lat i
  let f : Full D →* Full D := ⟨⟨fun y => 1 + (1 - ε) • (y - 1), by simp⟩, fun a b => by
    simp only [add_mul, mul_add, smul_mul_smul, i.one_sub.eq, one_mul, mul_one, add_assoc, ← smul_add]; congr 2; noncomm_ring⟩
  have part {η : FullAdeleRing} (i : IsIdempotentElem η) {x y : Full D} (e : η • x = η • y) : η * reducedNorm₂ x = η * reducedNorm₂ y := by
    simpa only [reducedNorm_smul₂, i.pow_succ_eq] using congrArg reducedNorm₂ e
  have key : reducedNorm₂ ((ε * z + (1 - ε)) • f h) = reducedNorm₂ h.1 := by
    have p := part i (x := (ε * z + (1 - ε)) • f h) (y := x) (by
      rw [e, Algebra.algebraMap_eq_smul_one]; simp only [f, MonoidHom.coe_mk, OneHom.coe_mk]; have := i.eq; match_scalars <;> grind)
    have q := part i.one_sub (x := (ε * z + (1 - ε)) • f h) (y := h) (by simp only [f, MonoidHom.coe_mk, OneHom.coe_mk]; have := i.eq; match_scalars <;> grind)
    linear_combination p + q + ε * nx
  have un : IsUnit (ε * z + (1 - ε)) := (isUnit_pow_iff n_ne_zero).1 (isUnit_of_mul_isUnit_left (y := reducedNorm₂ (f h)) (by rw [← reducedNorm_smul₂, key]; exact isUnit_reducedNorm₂.2 h.isUnit))
  have eq : unitReducedNorm (central un.unit * Units.map f h) = unitReducedNorm h := Units.ext (by rw [val_unitNrd, val_unitNrd, ← key, Algebra.smul_def]; rfl)
  exact ⟨_, ⟨fun v l => by rw [eq]; exact u v l, _, Units.map f h, ⟨by simpa [f] using lat a, by rw [← map_inv]; simpa [f, -map_inv] using lat b⟩, rfl⟩, eq⟩

theorem continuous_det : Continuous CM.det := continuous_quot_mk.comp (Away.continuous_idele.comp continuous_unitNrd)

theorem det_surjective : Surjective CM.det := QuotientGroup.mk_surjective.comp <| Surjective.comp (g := Away.idele)
  (fun x => ⟨Units.map (Away.proj ∅).toMonoidHom x, Units.ext (by simp [Away.val_idele, Away.adele_proj, Away.adele_one, Away.idem])⟩) unitNrd_surjective

theorem exists_of_det (e : CM.det h = CM.det h') : ∃ (δ : Dˣ) (x : NormOneGroup D FullAdeleRing), Alg.unitOf FullAdeleRing δ * (x * h) = h' := by
  obtain ⟨a, k⟩ : Away.idele (unitReducedNorm (h' * h⁻¹)) ∈ NumberField.IdeleGroup.principalSubgroup _ F :=
    (QuotientGroup.eq_one_iff _).1 (show CM.det (h' * h⁻¹) = 1 by rw [map_mul, map_inv, e, mul_inv_cancel])
  obtain ⟨δ, x, o⟩ := mem_Gt.1 ((mem_tilde_iff_nrd (h := h' * h⁻¹)).2 ⟨a, by
    have := congr(Away.proj ∅ ($k).1)
    rw [Away.val_idele] at this
    exact (by simp [Away.idem, -map_mul, -map_inv] : _ = _).trans this.symm⟩)
  exact ⟨δ, x, by rw [← mul_assoc, o, inv_mul_cancel_right]⟩

theorem isOpenMap_det (pos : N ≠ 0) : IsOpenMap fun h : steady N => CM.det h := by
  let f := CM.det.comp (steady N).subtype
  have o : IsOpen (f.range : Set (Ideles.Class F)) := Subgroup.isOpen_of_mem_nhds _ <| mem_of_superset
    ((CM.det.isOpenMap_of_sigmaCompact det_surjective continuous_det).image_mem_nhds (eventually_steady pos)) <| by
      rintro _ ⟨h, ⟨k, mem, e⟩, rfl⟩; exact ⟨⟨k, mem⟩, congr(QuotientGroup.mk (Away.idele $e))⟩
  have := o.locallyCompactSpace
  have : LocallyCompactSpace f.range := this
  have : CompactSpace (Adelic.level D ∅ N) := isCompact_iff_compactSpace.1 isCompact_level
  have : SecondCountableTopology FullAdeleRingˣ := have := (MulOpposite.opHomeomorph (M := FullAdeleRing)).symm.secondCountableTopology; Units.isEmbedding_embedProduct.secondCountableTopology
  have c : Continuous fun x : FullAdeleRingˣ × Adelic.level D ∅ N => central x.1 * x.2.1 := by fun_prop
  have : SigmaCompactSpace (steady N) := isSigmaCompact_iff_sigmaCompactSpace.1 <| by
    convert (isSigmaCompact_univ.of_isClosed_subset ((CM.units.isClosed_of_isOpen (CM.units.isOpen_of_mem_nhds units_mem_nhds)).preimage c) (Set.subset_univ _)).image c
    exact Set.ext fun _ => ⟨fun ⟨u, z, k, l, e⟩ => ⟨(z, ⟨k, l⟩), show _ * _ ∈ CM.units from e ▸ u, e⟩, fun ⟨x, u, e⟩ => ⟨e ▸ u, _, _, x.2.2, e⟩⟩
  exact o.isOpenMap_subtype_val.comp (f.rangeRestrict.isOpenMap_of_sigmaCompact f.rangeRestrict_surjective ((continuous_det.comp continuous_subtype_val).subtype_mk _))

variable {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] (C : TrueCover O)

abbrev weil : Subgroup C.Z := (C.W.artin CM.baseFieldEmbedding₂).group

def levelPairs (N : ℕ) : Subgroup (C.Z × (Full D)ˣ) := C.pairs ⊓ (steady N).comap (.snd ..)

def toWeil (N : ℕ) : levelPairs C N →* weil C := ((MonoidHom.fst ..).comp (levelPairs C N).subtype).codRestrict _ fun s => (SteinbergRankThree.Artin.mem_group _).2 ⟨_, s.2.1⟩

@[simp] theorem val_toWeil (s) : (toWeil C N s).1 = s.1.1 := rfl

theorem isOpenMap_toWeil (pos : N ≠ 0) : IsOpenMap (toWeil C N) := by
  refine IsTopologicalGroup.isOpenMap_iff_nhds_one.2 fun U mem => ?_
  obtain ⟨V, v, sub⟩ := (mem_nhds_subtype ..).1 (mem_map.1 mem)
  obtain ⟨A, a, B, b, le⟩ := mem_nhds_prod_iff.1 v
  have := (isOpenMap_det pos).image_mem_nhds (continuous_subtype_val.tendsto (1 : steady N) b)
  filter_upwards [continuous_subtype_val.tendsto (1 : weil C) a, (hom _).continuous.tendsto' (1 : weil C) _ (by simp) this]
  rintro z a ⟨h, b, e⟩
  exact sub (a := ⟨(z, h), C.mem_pairs.2 (by convert hom_mem _ z), h.2⟩) (le ⟨a, b⟩)

theorem finiteIndex_of_isOpen {Z : GaussianFoundations.Flow} {S : Subgroup Z} (o : IsOpen (S : Set Z)) {H : Subgroup S} (h : IsOpen (H : Set S)) : H.FiniteIndex := by
  have := Automorphic.Curve.finite_cosets (H := H.map S.subtype) (o.isOpenMap_subtype_val _ h)
  have := Subgroup.finiteIndex_of_finite_quotient (H := H.map S.subtype)
  rw [← H.comap_map_eq_self_of_injective S.subtype_injective]
  exact inferInstanceAs ((H.map S.subtype).subgroupOf S).FiniteIndex

end SteinbergForms.Crossing
