import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.CocompactLattice
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.InfinitePlaces
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.LocalComparison
import Gln.GaussianModel.SteinbergForms.Model.LevelPrimes
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Volume
import Gln.GaussianModel.SteinbergForms.Variety.Cell.Defs
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
noncomputable section
namespace SteinbergForms
open Maass Filter Topology MeasureTheory Function
open scoped MatrixGroups

variable [Datum]

open NumberField in
def unseen : Subgroup Addrˣ := (Subgroup.center _).comap (Units.map (realMat (B := D') (S := lams)).toMonoidHom) ⊓
  (G ⊓ ((⨅ (v) (h : v ∉ lams) (_ : (ℓ : 𝓞 F) ∉ v.asIdeal), (Subgroup.center _).comap (Units.map (Addr.fin v h : Addr →+* _).toMonoidHom)) ⊓
    ⨅ (v) (h : v ∉ lams) (_ : (addrLevel : 𝓞 F) ∈ v.asIdeal), (Units.map (Addr.fin v h : Addr →+* _).toMonoidHom).ker))

instance : unseen.Normal := by
  unfold unseen
  refine @Subgroup.normal_inf_normal _ _ _ _ inferInstance (@Subgroup.normal_inf_normal _ _ _ _ inferInstance (@Subgroup.normal_inf_normal _ _ _ _ ?_ ?_)) <;>
    exact Subgroup.normal_iInf_normal fun _ => Subgroup.normal_iInf_normal fun _ => Subgroup.normal_iInf_normal fun _ => inferInstance

theorem Alg.mem_center_iff {R : Type} [CommRing R] [Algebra F R] {x : (Alg D' R)ˣ} : x ∈ Subgroup.center _ ↔ ∃ r, x.1 = algebraMap R _ r := by
  refine Subgroup.mem_center_iff.trans ⟨fun h => Alg.exists_eq_algebraMap fun d => ?_, fun ⟨r, e⟩ y => Units.ext (by simp [e, Algebra.commutes])⟩
  obtain rfl | z := eq_or_ne d 0
  exacts [by simp, congrArg Units.val (h (Alg.unitOf R (.mk0 d z)))]

open NumberField in
theorem mem_unseen {x : Addrˣ} : x ∈ unseen ↔ (∀ y : (InfinitePlace F → Mat ℂ)ˣ, y.1 * realMat x.1 = realMat x.1 * y.1) ∧ x ∈ G ∧
    (∀ v h, (ℓ : 𝓞 F) ∉ v.asIdeal → ∃ r : v.adicCompletion F, Addr.fin v h x.1 = algebraMap _ _ r) ∧
    ∀ v h, (addrLevel : 𝓞 F) ∈ v.asIdeal → Addr.fin v h x.1 = 1 := by
  simp only [unseen, Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap, Alg.mem_center_iff]
  simp [Subgroup.mem_center_iff, Units.ext_iff]

open NumberField in
theorem G.mem_unseen {g : G} : g.1 ∈ unseen ↔ (∀ w, G.realPart g w ∈ Subgroup.center _) ∧
    (∀ v h, (ℓ : 𝓞 F) ∉ v.asIdeal → ∃ r : v.adicCompletion F, Addr.fin v h g.1.1 = algebraMap _ _ r) ∧
    ∀ v h, (addrLevel : 𝓞 F) ∈ v.asIdeal → Addr.fin v h g.1.1 = 1 := by
  refine SteinbergForms.mem_unseen.trans (and_congr ⟨fun h w => Subgroup.mem_center_iff.2 fun y => Subtype.ext ?_, fun h y => funext fun w => ?_⟩ (and_iff_right g.2))
  · exact congrFun (h (MulEquiv.piUnits.symm fun _ => y.toGL)) w
  · obtain ⟨r, -, e⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 (h w)
    exact (e ▸ Matrix.scalar_commute r (Commute.all r) (y.1 w) :).symm.eq

open NumberField in
theorem notMem_excludedPlaces {v : GaussianFoundations.Ideles.Place F} (h : (ℓ : 𝓞 F) ∉ v.asIdeal) : v ∉ lams := fun m => h <| by
  obtain ⟨i, rfl⟩ := mem_places_iff_exists_index.1 m
  refine (FinitePlace.norm_lt_one_iff_mem F _ _).1 (lt_of_eq_of_lt (b := ‖embL i ℓ‖) ?_ (by simpa using Padic.norm_p_lt_one (p := ℓ)))
  rw [norm_embL]; simp

open NumberField in
theorem isCompact_unseen : IsCompact (unseen.subgroupOf G : Set G) := by
  classical
  have : Finite (Subgroup.center SL(n, ℂ)) := .of_equiv _ (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity' 0).toEquiv.symm
  have fin := Set.toFinite (Subgroup.center SL(n, ℂ) : Set SL(n, ℂ))
  let V := {v : GaussianFoundations.Ideles.Place F // v ∉ lams ∧ (ℓ : 𝓞 F) ∈ v.asIdeal}
  have : Fintype V := ((Ideal.finite_factors (I := .span {(ℓ : 𝓞 F)}) (by simpa using (Fact.out : ℓ.Prime).ne_zero)).subset
    fun v h => Ideal.dvd_span_singleton.2 h.2).fintype
  have at_v (v : V) : IsCompact {x : Alg D' (v.1.adicCompletion F) | reducedNorm₂ x = 1} := (ramified_D' v.2.1 v.2.2).isCompact_reducedNorm_eq_one
  have c := (((isCompact_univ_pi fun _ : InfinitePlace F => fin.isCompact).prod (isCompact_univ_pi at_v)).prod (Addr.isCompact_lattice (N := 1))).image
    (f := fun p => (G.real p.1.1).1.1 + ∑ v : V, Addr.single v.1 v.2.1 (p.1.2 v - 1) + p.2 * addr (basisD D' 0)⁻¹) (by fun_prop)
  generalize e : _ '' _ = C at c
  have mem {g : G} (h : g.1 ∈ unseen) : g.1.1 ∈ C := by
    refine e ▸ ⟨((G.realPart g, fun v => Addr.fin v.1 v.2.1 g.1.1),
      (g.1.1 - ((G.real (G.realPart g)).1.1 + ∑ v : V, Addr.single v.1 v.2.1 (Addr.fin v.1 v.2.1 g.1.1 - 1))) * addr (basisD D' 0)),
      ⟨⟨fun w _ => (G.mem_unseen.1 h).1 w, fun v _ => by simp⟩, realMat_eq_zero.1 ?_, Addr.mem_multiples_iff_fin.2 fun v k => ?_⟩,
      by simp only [mul_assoc, ← map_mul, mul_inv_cancel₀ ((basisD D').ne_zero 0), map_one, mul_one, add_sub_cancel]⟩
    · simp only [map_mul, map_sub realMat, map_add, map_sum, realMat_eq_zero.2 (Addr.single_mem_finite ..), Finset.sum_const_zero, add_zero]
      exact mul_eq_zero_of_left (sub_eq_zero.2 (funext fun w => congr(($(G.realPart_real (B := D') (S := lams) (G.realPart g)) w).1)).symm) _
    simp only [map_mul, map_sub (Addr.fin v k), map_add (Addr.fin v k), map_sum (Addr.fin v k), G.fin_real]
    by_cases l : (ℓ : 𝓞 F) ∈ v.asIdeal
    · rw [Fintype.sum_eq_single (⟨v, k, l⟩ : V) fun w d => Addr.fin_single_ne _ _ (fun e => d (Subtype.ext e.symm)) _, Addr.fin_single]; simp
    obtain ⟨r, e⟩ := (G.mem_unseen.1 h).2.1 v k l
    have u : ‖r‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg r) n_ne_zero).1 (by simpa using congr(‖reducedNorm₂ $e.symm‖))
    rw [Finset.sum_eq_zero fun (w : V) _ => Addr.fin_single_ne k w.2.1 (fun e => l (e ▸ w.2.2)) _, add_zero, e, Algebra.algebraMap_eq_smul_one,
      sub_mul, smul_mul_assoc, one_mul, Addr.fin_addr, Alg.norm_coords_le]
    intro i
    obtain rfl | d := eq_or_ne 0 i
    · simpa [Alg.coord_of, u, ← sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max r (-1)
    · simp [Alg.coord_of, d]
  refine ((isClosed_G (B := D') (R := Scal)).isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_units_inv c c)).of_isClosed_subset ?_
    fun g h => ⟨mem h, mem (g := g⁻¹) (inv_mem h)⟩
  have z {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] : IsClosed (Subgroup.center H : Set H) :=
    Subgroup.centralizer_univ (G := H) ▸ Set.isClosed_centralizer _
  refine IsClosed.preimage continuous_subtype_val (t := (unseen : Set Addrˣ)) ?_
  simp only [unseen, Subgroup.coe_inf, Subgroup.coe_iInf]
  exact (z.preimage (Units.continuous_map continuous_realMat)).inter (isClosed_G.inter <|
    (isClosed_iInter fun v => isClosed_iInter fun h => isClosed_iInter fun _ => z.preimage (Units.continuous_map (Addr.continuous_fin h))).inter
    (isClosed_iInter fun v => isClosed_iInter fun h => isClosed_iInter fun _ => isClosed_singleton.preimage (Units.continuous_map (Addr.continuous_fin h))))

def LeafGroup : Type := G ⧸ unseen.subgroupOf G

instance : Group LeafGroup := inferInstanceAs (Group (G ⧸ unseen.subgroupOf G))
instance : TopologicalSpace LeafGroup := inferInstanceAs (TopologicalSpace (G ⧸ unseen.subgroupOf G))
instance : IsTopologicalGroup LeafGroup := inferInstanceAs (IsTopologicalGroup (G ⧸ unseen.subgroupOf G))
instance : T2Space LeafGroup := have := isCompact_unseen.isClosed; inferInstanceAs (T2Space (G ⧸ unseen.subgroupOf G))

def G.toGc : G →* LeafGroup := QuotientGroup.mk' _
def Γ.toGc : Γ →* LeafGroup := G.toGc.comp Γ.toG

@[simp] theorem G.toGc_toG (γ : Γ) : G.toGc (Γ.toG γ) = Γ.toGc γ := rfl
theorem G.toGc_eq_one {g : G} : G.toGc g = 1 ↔ g.1 ∈ unseen := QuotientGroup.eq_one_iff (N := unseen.subgroupOf G) g
theorem G.isOpenQuotientMap_toGc : IsOpenQuotientMap G.toGc := QuotientGroup.isOpenQuotientMap_mk (N := unseen.subgroupOf G)
theorem G.toGc_surjective : Surjective G.toGc := G.isOpenQuotientMap_toGc.surjective
@[fun_prop] theorem G.continuous_toGc : Continuous G.toGc := G.isOpenQuotientMap_toGc.continuous

theorem G.isProperMap_toGc : IsProperMap G.toGc := isProperMap_iff_isClosedMap_and_compact_fibers.2
  ⟨G.continuous_toGc, QuotientGroup.isClosedMap_coe isCompact_unseen, G.toGc_surjective.forall.2 fun g =>
    (isCompact_unseen.image (continuous_const_mul g)).of_isClosed_subset (isClosed_singleton.preimage G.continuous_toGc)
      fun x (e : G.toGc x = _) => ⟨g⁻¹ * x, (G.toGc_eq_one (g := g⁻¹ * x)).1 (by simp [e]), by simp⟩⟩

instance : LocallyCompactSpace LeafGroup := G.isOpenQuotientMap_toGc.locallyCompactSpace
instance : SecondCountableTopology LeafGroup := G.isOpenQuotientMap_toGc.secondCountableTopology
instance (priority := high) : MeasurableSpace LeafGroup := borel _
instance (priority := high) : BorelSpace LeafGroup := ⟨rfl⟩
instance : MeasureSpace LeafGroup := ⟨volume.map G.toGc⟩

theorem G.measurePreserving_toGc : MeasurePreserving G.toGc := ⟨G.continuous_toGc.measurable, rfl⟩

instance : (volume : Measure LeafGroup).IsHaarMeasure :=
  Measure.isHaarMeasure_map volume G.toGc G.continuous_toGc G.toGc_surjective (isProperMap_iff_tendsto_cocompact.1 G.isProperMap_toGc).2

def LeafGroup.conj (h : Addrˣ) : LeafGroup →* LeafGroup := QuotientGroup.map (unseen.subgroupOf G) (unseen.subgroupOf G) (G.conj h).toMonoidHom fun g k =>
  Subgroup.Normal.conj_mem (H := unseen) inferInstance g.1 k h

@[simp] theorem LeafGroup.conj_toGc (h g) : LeafGroup.conj h (G.toGc g) = G.toGc (G.conj h g) := rfl

@[fun_prop] theorem LeafGroup.continuous_conj (h) : Continuous (LeafGroup.conj h) :=
  G.isOpenQuotientMap_toGc.continuous_comp_iff.1 (G.continuous_toGc.comp (G.continuous_conj continuous_const continuous_id))

theorem LeafGroup.measurePreserving_conj (h) : MeasurePreserving (LeafGroup.conj h) :=
  G.measurePreserving_toGc.of_semiconj (G.measurePreserving_conj h) (fun _ => rfl) (LeafGroup.continuous_conj h).measurable

instance : (volume : Measure LeafGroup).IsMulRightInvariant := ⟨G.toGc_surjective.forall.2 fun g =>
  (G.measurePreserving_toGc.of_semiconj (measurePreserving_mul_right volume g) (fun _ => map_mul ..) (continuous_mul_const _).measurable).map_eq⟩

instance : (volume : Measure LeafGroup).IsInvInvariant := SteinbergRankThree.Haar.isInvInvariant _

theorem Γ.toGc_injective : Injective Γ.toGc := (injective_iff_map_eq_one _).2 fun γ e => by
  obtain ⟨v, l⟩ := exists_addrPlace
  have h := notMem_excludedPlaces (ell_notMem_of_addrLevel l)
  have k := (mem_unseen.1 (G.toGc_eq_one.1 e)).2.2.2 v h l
  have : Nontrivial (Alg D' (v.adicCompletion F)) := nontrivial_of_ne _ _ ((Alg.basis D' _).ne_zero 0)
  exact Subtype.ext (Units.ext (((Addr.fin v h : Addr →+* _).comp addr).injective (k.trans (map_one _).symm)))

def Gw : Type := ExtendedGroup

instance : Group Gw := inferInstanceAs (Group ExtendedGroup)

namespace Gw

def val : Gw →* Addrˣ := ExtendedGroup.subtype
def of : G →* Gw := G.toGt

instance top : TopologicalSpace Gw := (TopologicalSpace.induced val inferInstance) ⊓ (TopologicalSpace.induced (unitReducedNorm.comp val) ⊥)

instance instIsTopologicalGroup : IsTopologicalGroup Gw := by
  have := isTopologicalGroup_induced val
  let : TopologicalSpace Scalˣ := ⊥
  have : DiscreteTopology Scalˣ := ⟨rfl⟩
  exact isTopologicalGroup_inf (isTopologicalGroup_induced val) (isTopologicalGroup_induced (unitReducedNorm.comp val))

theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → Gw} :
    Continuous f ↔ (Continuous fun x => (f x).val) ∧ IsLocallyConstant fun x => unitReducedNorm (f x).val :=
  continuous_inf_rng.trans (and_congr continuous_induced_rng (continuous_induced_rng.trans
    ((@continuous_def _ _ _ ⊥ _).trans ⟨fun h s => h s trivial, fun h s _ => h s⟩)))

@[fun_prop] theorem continuous_val : Continuous val := (continuous_iff.1 continuous_id).1
theorem isLocallyConstant_unitReducedNorm : IsLocallyConstant fun u : Gw => unitReducedNorm u.val := (continuous_iff.1 continuous_id).2

instance instT2Space : T2Space Gw := .of_injective_continuous (f := val) Subtype.val_injective continuous_val

theorem isOpenEmbedding_of : IsOpenEmbedding of := by
  refine ⟨.of_comp (continuous_iff.2 ⟨continuous_subtype_val, .of_constant _ fun a b => (G.unitReducedNorm_eq_one a).trans (G.unitReducedNorm_eq_one b).symm⟩) continuous_val .subtypeVal, ?_⟩
  convert isLocallyConstant_unitReducedNorm {1}
  exact Set.ext fun u => ⟨by rintro ⟨g, rfl⟩; exact G.unitReducedNorm_eq_one g, fun h => ⟨⟨u.val, h⟩, rfl⟩⟩

def conj (h : Addrˣ) : Gw →* Gw := (MulAut.conjNormal (H := ExtendedGroup) h).toMonoidHom

theorem continuous_conj (h) : Continuous (conj h) := continuous_iff.2 ⟨(by fun_prop : Continuous fun g : Gw => h * g.val * h⁻¹),
  show IsLocallyConstant fun g : Gw => unitReducedNorm (h * g.val * h⁻¹) by simpa using isLocallyConstant_unitReducedNorm⟩

end Gw

def Gd : Type := Gw ⧸ unseen.comap Gw.val

instance : Group Gd := inferInstanceAs (Group (Gw ⧸ unseen.comap Gw.val))
instance : TopologicalSpace Gd := inferInstanceAs (TopologicalSpace (Gw ⧸ unseen.comap Gw.val))
instance : IsTopologicalGroup Gd := inferInstanceAs (IsTopologicalGroup (Gw ⧸ unseen.comap Gw.val))

instance : T2Space Gd :=
  have : IsClosed (unseen.comap Gw.val : Set Gw) :=
    Set.Subset.antisymm (a := Gw.of '' unseen.subgroupOf G) (b := unseen.comap Gw.val) (Set.image_subset_iff.2 fun _ => id)
      (fun u h => ⟨⟨u.val, (mem_unseen.1 h).2.1⟩, h, rfl⟩) ▸
      (isCompact_unseen.image Gw.isOpenEmbedding_of.continuous).isClosed
  inferInstanceAs (T2Space (Gw ⧸ unseen.comap Gw.val))

def Gw.toTranslationGroup : Gw →* Gd := QuotientGroup.mk' _
def Gd.mk : ExtendedGroup →* Gd := Gw.toTranslationGroup
def toTranslationGroup : D'ˣ →* Gd := Gd.mk.comp toGt
def LeafGroup.toTranslationGroup : LeafGroup →* Gd := QuotientGroup.map (unseen.subgroupOf G) (unseen.comap Gw.val) Gw.of fun _ => id

theorem Gw.isOpenQuotientMap : IsOpenQuotientMap Gw.toTranslationGroup := QuotientGroup.isOpenQuotientMap_mk (N := unseen.comap Gw.val)
theorem Gd.mk_surjective : Surjective Gd.mk := Gw.isOpenQuotientMap.surjective
theorem Gd.mk_eq_one {u : ExtendedGroup} : Gd.mk u = 1 ↔ u.1 ∈ unseen := QuotientGroup.eq_one_iff (N := unseen.comap Gw.val) u
@[simp] theorem Gd.mk_toGt (δ) : Gd.mk (toGt δ) = toTranslationGroup δ := rfl
@[simp] theorem Gd.mk_toGt' (g : G) : Gd.mk (G.toGt g) = LeafGroup.toTranslationGroup (G.toGc g) := rfl
@[simp] theorem groupInclusion_comp_gamma (γ : Γ) : LeafGroup.toTranslationGroup (Γ.toGc γ) = toTranslationGroup γ := rfl

theorem exists_mul_groupInclusion_eq (u : Gd) : ∃ δ g, toTranslationGroup δ * LeafGroup.toTranslationGroup g = u := by
  obtain ⟨u, rfl⟩ := Gd.mk_surjective u
  obtain ⟨δ, g, e⟩ := mem_Gt.1 u.2
  exact ⟨δ, G.toGc g, by rw [← (Subtype.ext e : toGt δ * G.toGt g = u), map_mul]; rfl⟩

theorem exists_gamma {δ g} (h : toTranslationGroup δ = LeafGroup.toTranslationGroup g) : ∃ γ : Γ, γ.1 = δ ∧ Γ.toGc γ = g := by
  obtain ⟨g, rfl⟩ := G.toGc_surjective g
  have k : (G.toGt g⁻¹ * toGt δ).1 ∈ unseen := Gd.mk_eq_one.1 (by simp [h])
  have l : δ ∈ Γ := (unitAddr_mem_G (R := Scal)).1 (by simpa using mul_mem g.2 (mem_unseen.1 k).2.1)
  exact ⟨⟨δ, l⟩, rfl, (inv_mul_eq_one.1 (by simpa using (G.toGc_eq_one (g := g⁻¹ * Γ.toG ⟨δ, l⟩)).2 k)).symm⟩

theorem LeafGroup.isOpenEmbedding_groupInclusion : IsOpenEmbedding LeafGroup.toTranslationGroup := .of_continuous_injective_isOpenMap
  (G.isOpenQuotientMap_toGc.continuous_comp_iff.1 (Gw.isOpenQuotientMap.continuous.comp Gw.isOpenEmbedding_of.continuous))
  ((injective_iff_map_eq_one _).2 (G.toGc_surjective.forall.2 fun g e => G.toGc_eq_one.2 ((Gd.mk_eq_one (u := G.toGt g)).1 e)))
  (G.isOpenQuotientMap_toGc.isOpenMap_iff.2 (Gw.isOpenQuotientMap.isOpenMap.comp Gw.isOpenEmbedding_of.isOpenMap))

@[fun_prop] theorem LeafGroup.continuous_groupInclusion : Continuous LeafGroup.toTranslationGroup := LeafGroup.isOpenEmbedding_groupInclusion.continuous

instance : LocallyCompactSpace Gd :=
  let ⟨_, c, n⟩ := exists_compact_mem_nhds (1 : LeafGroup)
  (c.image LeafGroup.continuous_groupInclusion).locallyCompactSpace_of_mem_nhds_of_group (LeafGroup.isOpenEmbedding_groupInclusion.image_mem_nhds.2 n)

instance : SecondCountableTopology Gd :=
  have : IsOpenQuotientMap fun p : Σ _ : D'ˣ, LeafGroup => toTranslationGroup p.1 * LeafGroup.toTranslationGroup p.2 :=
    ⟨fun u => let ⟨δ, g, e⟩ := exists_mul_groupInclusion_eq u; ⟨⟨δ, g⟩, e⟩, continuous_sigma fun δ => (continuous_const_mul (toTranslationGroup δ)).comp LeafGroup.continuous_groupInclusion,
      isOpenMap_sigma.2 fun δ => (isOpenMap_mul_left (toTranslationGroup δ)).comp LeafGroup.isOpenEmbedding_groupInclusion.isOpenMap⟩
  this.secondCountableTopology

instance (priority := high) : MeasurableSpace Gd := borel _
instance (priority := high) : BorelSpace Gd := ⟨rfl⟩
theorem Gd.exists_measure : ∃ μ : Measure Gd, μ.IsHaarMeasure ∧ μ.comap LeafGroup.toTranslationGroup = volume :=
  have : ((Measure.haar (G := Gd)).comap LeafGroup.toTranslationGroup).IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := inferInstance) _ LeafGroup.isOpenEmbedding_groupInclusion
  ⟨((volume : Measure LeafGroup).haarScalarFactor ((Measure.haar (G := Gd)).comap LeafGroup.toTranslationGroup) : ENNReal) • Measure.haar,
    .smul _ (by simpa using (Measure.haarScalarFactor_pos_of_isHaarMeasure ..).ne') ENNReal.coe_ne_top,
    (Measure.comap_smul ..).trans (Measure.isMulLeftInvariant_eq_smul ..).symm⟩

instance : MeasureSpace Gd := ⟨Gd.exists_measure.choose⟩
instance : (volume : Measure Gd).IsHaarMeasure := Gd.exists_measure.choose_spec.1

theorem LeafGroup.comap_volume_groupInclusion : volume.comap LeafGroup.toTranslationGroup = volume := Gd.exists_measure.choose_spec.2

def Gd.conjHom (h : Addrˣ) : Gd →* Gd := QuotientGroup.map (unseen.comap Gw.val) (unseen.comap Gw.val) (Gw.conj h) fun g k =>
  Subgroup.Normal.conj_mem (H := unseen) inferInstance g.val k h

theorem Gd.conjHom_mk (h u) : Gd.conjHom h (Gd.mk u) = Gd.mk (MulAut.conjNormal h u) := rfl

def Gd.conj (h : Addrˣ) : Gd ≃ₜ* Gd :=
  have c (h) : Continuous (conjHom h) := Gw.isOpenQuotientMap.continuous_comp_iff.1 (Gw.isOpenQuotientMap.continuous.comp (Gw.continuous_conj h))
  ⟨⟨⟨conjHom h, conjHom h⁻¹, mk_surjective.forall.2 (by simp [conjHom_mk]), mk_surjective.forall.2 (by simp [conjHom_mk])⟩, map_mul _⟩, c h, c h⁻¹⟩

@[simp] theorem Gd.conj_mk (h u) : Gd.conj h (Gd.mk u) = Gd.mk (MulAut.conjNormal h u) := rfl

@[simp] theorem Gd.conj_groupInclusion (h g) : Gd.conj h (LeafGroup.toTranslationGroup g) = LeafGroup.toTranslationGroup (LeafGroup.conj h g) := by obtain ⟨g, rfl⟩ := G.toGc_surjective g; rfl

theorem Gd.conj_eq (h : ExtendedGroup) (u) : Gd.conj h u = Gd.mk h * u * (Gd.mk h)⁻¹ := by
  obtain ⟨u, rfl⟩ := mk_surjective u; rw [← map_inv, ← map_mul, ← map_mul]; rfl

instance : (volume.comap LeafGroup.toTranslationGroup).IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := inferInstance) volume LeafGroup.isOpenEmbedding_groupInclusion

theorem Gd.measurePreserving_conj (h : Addrˣ) : MeasurePreserving (Gd.conj h) := by
  obtain ⟨K⟩ : Nonempty (TopologicalSpace.PositiveCompacts LeafGroup) := inferInstance
  have a := mulEquivHaarChar_smul_preimage volume (X := LeafGroup.toTranslationGroup '' K) (Gd.conj h)
  have s : Surjective (LeafGroup.conj h) := .of_comp (g := G.toGc) (G.toGc_surjective.comp (G.conj h).surjective)
  have e : Gd.conj h ⁻¹' (LeafGroup.toTranslationGroup '' K) = LeafGroup.toTranslationGroup '' (LeafGroup.conj h ⁻¹' K) := by
    rw [Set.preimage_eq_iff_eq_image (Gd.conj h).bijective, Set.image_comm (conj_groupInclusion h), s.image_preimage]
  simp only [e, ← LeafGroup.isOpenEmbedding_groupInclusion.measurableEmbedding.comap_apply] at a
  rw [show volume.comap LeafGroup.toTranslationGroup (LeafGroup.conj h ⁻¹' K) = volume.comap LeafGroup.toTranslationGroup K by
    rw [Measure.isMulLeftInvariant_eq_smul (volume.comap LeafGroup.toTranslationGroup) volume, Measure.smul_apply, Measure.smul_apply,
      (LeafGroup.measurePreserving_conj h).measure_preimage K.isCompact.nullMeasurableSet]] at a
  have o := (ENNReal.mul_eq_right (Measure.measure_pos_of_nonempty_interior _ K.interior_nonempty).ne' K.isCompact.measure_ne_top).1 a
  exact ⟨(map_continuous _).measurable, by simpa [ENNReal.coe_eq_one.1 o] using mulEquivHaarChar_smul_map volume (Gd.conj h)⟩

instance Gd.isMulRightInvariant : (volume : Measure Gd).IsMulRightInvariant := ⟨mk_surjective.forall.2 fun g => by
  convert ((measurePreserving_mul_left volume (mk g)).comp (Gd.measurePreserving_conj g⁻¹.1)).map_eq
  rw [comp_apply, conj_eq]; simp [mul_assoc]⟩

abbrev 𝔾 : DimGroup := ⟨⟨Gd⟩, m, NeZero.pos m⟩

end SteinbergForms
