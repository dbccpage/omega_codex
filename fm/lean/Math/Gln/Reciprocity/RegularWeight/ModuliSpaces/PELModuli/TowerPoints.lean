import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.NoetherianSpectrum
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyRelation
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.AdmissibleGeometricPoints
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.DiscreteValuationCompletion
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.MarkingsBaseChange
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.Defs
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.RelationCalculus
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ModuliExistence
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.Statement
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.CentralDegrees
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.GoodReduction
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.MarkingIndependence
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectDescent
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.HomomorphismDescent
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.PairingsIsogenyAdjoints
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.QuotientExistence
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.Statements
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (spm)
namespace TowerPointBaseChange
open _root_.UnitaryShimuraModels.ShimuraModelAssembly
open ShimuraModelExistence
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {K K' : Type} [Field K] [Field K']
  [Algebra K K'] {s₀ : 𝓞 k →+* K} (S : Sh i s₀)

theorem isReduced_pullback_field_extension [CharZero K] : IsReduced (pullback S.c (pullback.fst S.π (spm (algebraMap K K')))) := by
  have := S.red
  have := S.cl
  have := locallyOfFiniteType_of_qProj S.π S.qp
  have hl : LocallyOfFiniteType S.f := inferInstance
  have g := geometricallyReduced_of_isReduced_of_charZero K S.f
  have h := (geometricallyReduced_iff _).1 g
  have h1 : IsReduced (pullback S.f (spm (algebraMap K K'))) := pullback_of_geometrically h K' _
  exact isReduced_of_isOpenImmersion (isPullback_algebraMap_baseChange S K').isoPullback.hom

def fldSh [CharZero K] : Sh i ((algebraMap K K').comp s₀) where
  toMod := locMod S K' qProjBC
  X := pullback S.c (pullback.fst S.π (spm (algebraMap K K')))
  c := pullback.snd _ _
  cl := MorphismProperty.of_isPullback (P := @IsClosedImmersion) (IsPullback.of_hasPullback _ _) S.cl
  flat := MorphismProperty.of_isPullback (P := @Flat) (isPullback_algebraMap_baseChange S K') S.flat
  red := isReduced_pullback_field_extension S
  adm := fun {Ω} _ _ _ s u hs => by
    refine Iff.trans ?_ (S.adm (s.comp (algebraMap K K')) u (hs.comp (algebraMap K K').injective))
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x ≫ pullback.fst _ _, ?_⟩
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      exact (congrArg (· ≫ pullback.fst S.π (spm (algebraMap K K'))) hx).trans (locMod_pt_fst S K' qProjBC s u)
    · rintro ⟨x, hx⟩
      exact ⟨pullback.lift x ((locMod S K' qProjBC).pt s u) (by rw [hx]; exact (locMod_pt_fst S K' qProjBC s u).symm),
        pullback.lift_snd _ _ _⟩
  opn := by
    obtain ⟨U, hU⟩ := S.opn
    refine ⟨(pullback.fst S.π (spm (algebraMap K K'))) ⁻¹ᵁ U, fun x hx => ?_⟩
    have hgen : (S.π.base ((pullback.fst S.π (spm (algebraMap K K'))).base x)).asIdeal = ⊥ := by
      have h1 : S.π.base ((pullback.fst S.π (spm (algebraMap K K'))).base x) =
          (spm (algebraMap K K')).base ((pullback.snd S.π (spm (algebraMap K K'))).base x) := pt_cond _ _ x
      rw [h1]
      change Ideal.comap (algebraMap K K') _ = ⊥
      change ((pullback.snd S.π (spm (algebraMap K K'))).base x).asIdeal = ⊥ at hx
      rw [hx]; exact Ideal.comap_bot_of_injective _ (algebraMap K K').injective
    change (pullback.fst S.π (spm (algebraMap K K'))).base x ∈ U ↔ _
    rw [hU _ hgen]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := S.c) y x hy
      exact ⟨z, hz⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(pullback.fst S.c (pullback.fst S.π (spm (algebraMap K K')))).base z, pt_cond _ _ z⟩

end TowerPointBaseChange

theorem shimuraField_holds : ShField := by
  intro k _ _ D i K K' _ _ _ σ s₀ S hs
  letI : Algebra K K' := σ.toAlgebra
  have := S.cl
  have := ShimuraModelExistence.locallyOfFiniteType_of_qProj S.π S.qp
  have hl : LocallyOfFiniteType S.f := inferInstance
  refine ⟨TowerPointBaseChange.fldSh S, pullback.fst _ _, pullback.fst _ _, ShimuraModelExistence.isPullback_algebraMap_baseChange S K', pullback.condition,
    fun T _ s u => ShimuraModelExistence.locMod_pt_fst S K' ShimuraModelExistence.qProjBC s u, fun n h => ?_⟩
  exact ShimuraModelAssembly.comp_dim σ S.f _ _ (ShimuraModelExistence.isPullback_algebraMap_baseChange S K') n h
end SG

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
noncomputable section
namespace SG.TowerPointBaseChange
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.ShimuraModelAssembly
export _root_.UnitaryShimuraModels.ShimuraModelAssembly (bcQ app_pointBaseChange pointBaseChange_eq_of_comp pointBaseChange_injective exists_torsion_pointBaseChange_eq pointBaseChange_comp₂ oLinear_baseChange)
open AbS Cl Lvc Polarisation
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
section
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] {σ : Ω →+* Ω'} {g g' : ℕ}
  {X : AbS Ω g} {X' : AbS Ω' g} {gA : X'.A ⟶ X.A} {Y : AbS Ω g'} {Y' : AbS Ω' g'} {gB : Y'.A ⟶ Y.A}





theorem exists_marking_baseChange [IsAlgClosed Ω] [CharZero Ω] [IsAlgClosed Ω'] {X : AbS Ω D.g} {X' : AbS Ω' D.g} {gA : X'.A ⟶ X.A}
    (hb : IsBC σ X X' gA) {ι : D.O →+* End X} {ι' : D.O →+* End X'}
    (hi : ∀ b, Hom.m (End.h (ι' b)) ≫ gA = gA ≫ Hom.m (End.h (ι b))) {L : X.A.Modules} {L' : X'.A.Modules}
    (hL : LocallyIsomorphicOnBase X' (pb gA L) L') {t : ℕ} (μ : Mark D X ι L t) :
    ∃ μ' : Mark D X' ι' L' t, ∀ y, (μ'.η y).1 ≫ gA = spm σ ≫ (μ.η y).1 := by
  obtain ⟨e⟩ := (locIsoOnBase_iff_nonempty_iso_of_field X'.f _ _).1 hL
  obtain ⟨ζ, hζ, hw⟩ := μ.weil
  have ht : ∀ (m : ℕ) (y : D.V), m • y ∈ D.Λ → m • bcQ hb (μ.η y) = 0 := fun m y h => by
    rw [← map_nsmul, ← map_nsmul, (μ.ker _).2 h, map_zero]
  refine ⟨⟨(bcQ hb).comp μ.η, fun b y => ?_, fun y => ?_, fun x n hn hx => ?_,
    ⟨(Units.map σ.toMonoidHom).comp ζ, ?_, fun m y y' hm h1 h2 => ?_⟩⟩, fun y => pointBaseChange_comp₂ hb _⟩
  · change bcQ hb (μ.η (b • y)) = orderActionOnPoints ι' b (bcQ hb (μ.η y))
    rw [μ.lin]; exact (app_pointBaseChange hb hb (End.h (ι b)) (End.h (ι' b)) (hi b) _).symm
  · change bcQ hb (μ.η y) = 0 ↔ _
    rw [← μ.ker y, map_eq_zero_iff _ (pointBaseChange_injective hb)]
  · obtain ⟨x0, h0, rfl⟩ := exists_torsion_pointBaseChange_eq hb n hn x hx
    obtain ⟨y, rfl⟩ := μ.surj x0 n hn h0
    exact ⟨y, rfl⟩
  · exact (Units.map_injective σ.injective).comp hζ
  · exact W.iso e.symm (W.bc hb (pointBaseChange_comp₂ hb _) (pointBaseChange_comp₂ hb _) (ht m y h1) (hw m y y' hm h1 h2))
end
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] [IsAlgClosed Ω] [CharZero Ω] [IsAlgClosed Ω'] [CharZero Ω']
  {s : 𝓞 k →+* Ω} {σ : Ω →+* Ω'}

omit [CharZero Ω'] in
theorem exists_infiniteLevelPoint_baseChange (hOB : ObjectBaseChange₂) (hs : IsUnit (s D.dis)) (p : InfiniteLevelPoint D s) : ∃ p' : InfiniteLevelPoint D (σ.comp s), InfiniteLevelPoint.IsPointBaseChange σ p p' := by
  obtain ⟨-, h2, h3⟩ := hOB k D Ω Ω' σ
  obtain ⟨u', gA, hu⟩ := h2 1 p.toPObj
  obtain ⟨μ', hμ⟩ := exists_marking_baseChange hu.1 hu.2.1 hu.2.2 p.μ
  have hK := (h3 p.X u'.X gA p.i u'.i hu.1 hu.2.1).1 s hs p.kott
  have hP : Pos u'.X u'.L := fun κ _ _ sk => by
    obtain ⟨e⟩ := (locIsoOnBase_iff_nonempty_iso_of_field u'.X.f _ _).1 hu.2.2
    rw [Scheme.Modules.geomFibreH0Finrank_eq_of_isPullback σ p.X.f u'.X.f gA hu.1.pb p.L u'.L e κ sk]
    exact p.pos κ _
  exact ⟨{ toPObj := u', pos := hP, kott := hK, μ := μ' }, gA, hu, hμ⟩

omit [IsAlgClosed Ω] [CharZero Ω] [IsAlgClosed Ω'] [CharZero Ω'] in
theorem marking_eq_baseChange_point {p : InfiniteLevelPoint D s} {p' : InfiniteLevelPoint D (σ.comp s)} {g : p'.X.A ⟶ p.X.A} (hb : IsBC σ p.X p'.X g)
    (h : ∀ y, (p'.μ.η y).1 ≫ g = spm σ ≫ (p.μ.η y).1) (y : D.V) : p'.μ.η y = bcQ hb (p.μ.η y) :=
  (pointBaseChange_eq_of_comp hb (h y)).symm

theorem rel_fwd (bh : HomBaseChange) {p q : InfiniteLevelPoint D s} {p' q' : InfiniteLevelPoint D (σ.comp s)} {δ : D.G} (hp : InfiniteLevelPoint.IsPointBaseChange σ p p')
    (hq : InfiniteLevelPoint.IsPointBaseChange σ q q') (h : Rel δ p q) : Rel δ p' q' := by
  obtain ⟨gp, hp1, hp2⟩ := hp
  obtain ⟨gq, hq1, hq2⟩ := hq
  obtain ⟨m, c, c', φ, hm, hc, hc', hl, hcl, hη⟩ := h
  obtain ⟨b, hb⟩ := bh Ω Ω' σ D.g D.g p.X p'.X gp q.X q'.X gq hp1.1 hq1.1
  have hw := (hb φ).1
  refine ⟨m, c, c', b φ, hm, hc, hc', oLinear_baseChange hq1.1 hp1.2.1 hq1.2.1 hw hl, ?_, fun y => ?_⟩
  · rw [HeckeRelationCalculus.sameCl_tensorPower_pullback_iff _ q'.inv p'.inv]
    rw [HeckeRelationCalculus.sameCl_tensorPower_pullback_iff _ q.inv p.inv] at hcl
    intro T t x y
    have e : ∀ z : p'.X.Pt t, Obj.pu hq1.1 t _ rfl (Hom.app (b φ) t z) = Hom.app φ _ (Obj.pu hp1.1 t _ rfl z) :=
      fun z => Subtype.ext (by
        change (z.1 ≫ Hom.m (b φ)) ≫ gq = (z.1 ≫ gp) ≫ Hom.m φ
        rw [Category.assoc, hw, Category.assoc])
    rw [Obj.pairing_baseChange hq1.1 q.inv q'.inv hq1.2.2 rfl, Obj.pairing_baseChange hp1.1 p.inv p'.inv hp1.2.2 rfl, e, e]
    exact hcl _ _ _ _
  · rw [marking_eq_baseChange_point hp1.1 hp2, marking_eq_baseChange_point hq1.1 hq2, app_pointBaseChange hp1.1 hq1.1 φ (b φ) hw, hη]
end SG.TowerPointBaseChange

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
open scoped TensorProduct
noncomputable section
namespace SG.TowerPointBaseChange
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.ShimuraModelAssembly
export _root_.UnitaryShimuraModels.ShimuraModelAssembly (isDifferential_comp₅ isIso_baseChange lIso_iff_cl_eq oLinear_baseChange specMap_algebraMap_comm)
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] {s : 𝓞 k →+* Ω} {σ : Ω →+* Ω'}

theorem marked_point_image_baseChange {i : Lev D} {p : InfiniteLevelPoint D s} {p' : InfiniteLevelPoint D (σ.comp s)} {u : NaiveModuliObject i Ω} {u' : NaiveModuliObject i Ω'} {gp : p'.X.A ⟶ p.X.A}
    {g : u'.X.A ⟶ u.X.A} (hu : IsBC σ u.X u'.X g) (hp : ∀ y, (p'.μ.η y).1 ≫ gp = spm σ ≫ (p.μ.η y).1)
    {θ : Hom p.X u.X} {θ' : Hom p'.X u'.X} (hw : Hom.m θ' ≫ g = gp ≫ Hom.m θ) (z : D.V) (P : u.X.Pt (𝟙 _))
    (P' : u'.X.Pt (𝟙 _)) (hP : P'.1 ≫ g = spm σ ≫ P.1)
    (h : (p.μ.η z).1 ≫ Hom.m θ = spm (algebraMap Ω Ω) ≫ P.1) :
    (p'.μ.η z).1 ≫ Hom.m θ' = spm (algebraMap Ω' Ω') ≫ P'.1 := by
  refine hu.pb.hom_ext ?_ ?_
  · rw [Category.assoc, hw, ← Category.assoc, hp z, Category.assoc, h, Category.assoc, hP, ← Category.assoc,
      ← Category.assoc, specMap_algebraMap_comm]
  · rw [Category.assoc, Hom.over, (p'.μ.η z).2, Category.assoc, P'.2, Category.comp_id]

theorem levelImage_baseChange (bh : HomBaseChange) {i : Lev D} {p : InfiniteLevelPoint D s} {p' : InfiniteLevelPoint D (σ.comp s)} {u : NaiveModuliObject i Ω} {u' : NaiveModuliObject i Ω'}
    {g : u'.X.A ⟶ u.X.A} (hp : InfiniteLevelPoint.IsPointBaseChange σ p p') (hu : u.IsNaiveObjectBaseChange σ u' g) (h : IsImageAtLevel i p u) : IsImageAtLevel i p' u' := by
  obtain ⟨gp, hp1, hp2⟩ := hp
  obtain ⟨hu1, hu2, ⟨eL⟩, hu4, hu5⟩ := hu
  obtain ⟨θ, hiso, hl, hL, h4, h5⟩ := h
  obtain ⟨b, hb⟩ := bh Ω Ω' σ D.g D.g p.X p'.X gp u.X u'.X g hp1.1 hu1
  have hw := (hb θ).1
  have hU : Inv (A := u.X.A) u.u.pol := u.u.pol_isInvertible
  have hU' : Inv (A := u'.X.A) u'.u.pol := u'.u.pol_isInvertible
  refine ⟨b θ, isIso_baseChange hp1.1 hu1 θ _ hw hiso, oLinear_baseChange hu1 hp1.2.1 hu2 hw hl, ?_,
    fun j => marked_point_image_baseChange hu1 hp2 hw _ (u.u.P j) (u'.u.P j) (hu4 j) (h4 j),
    fun r => marked_point_image_baseChange hu1 hp2 hw _ (u.Q r) (u'.Q r) (hu5 r) (h5 r)⟩
  have c1 := (lIso_iff_cl_eq (invertible_pullback _ hU) (invertible_tensorPower p.inv _)).1 hL
  have c2 := (lIso_iff_cl_eq (invertible_pullback gp p.inv) p'.inv).1 hp1.2.2
  have c3 : cl _ (invertible_pullback g hU) = cl _ hU' := cl_eq.2 ⟨eL⟩
  rw [lIso_iff_cl_eq (invertible_pullback _ hU') (invertible_tensorPower p'.inv _), cl_pullback₂ _ hU', ← c3, cl_pullback₂ g hU, picPullback_comp, hw, ← picPullback_comp,
    ← cl_pullback₂ (Hom.m θ) hU (invertible_pullback _ hU), c1, cl_tensorPower p.inv, map_nsmul, cl_tensorPower p'.inv, ← c2, cl_pullback₂ gp p.inv]


theorem lie_vec (hD : ExistsUniqueLieDifferential) (p : InfiniteLevelPoint D s) (j : D.I) (d : p.X.Lie) (Da : Module.End Ω d.V)
    (hDa : Lie.IsDifferentialOf d d (End.h (p.i D.α)) Da) : ∃ v : d.V, v ≠ 0 ∧ Da v = s (D.τ j D.α) • v := by
  obtain ⟨d₀, Dv, hv, hr⟩ := p.kott
  have h0 : LinearMap.ker (Dv D.α - s (D.τ j D.α) • (1 : Module.End Ω d₀.V)) ≠ ⊥ := fun h => by
    have h1 := hr j ⟨⊥, Ideal.isPrime_bot⟩
    rw [h, Module.rankAtStalk_eq_zero_of_subsingleton] at h1
    exact Rank.pos.ne (by simpa using h1)
  obtain ⟨v₀, hv₀, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨D0, e0, -⟩ := hD Ω _ _ p.X p.X d₀ d (Hom.id p.X)
  obtain ⟨D1, e1, -⟩ := hD Ω _ _ p.X p.X d d₀ (Hom.id p.X)
  have i0 : Lie.IsDifferentialOf d₀ d₀ (Hom.id p.X) LinearMap.id := Adm.isD_id d₀
  have c1 : D1 ∘ₗ D0 = LinearMap.id := (hD Ω _ _ p.X p.X d₀ d₀ (Hom.id p.X)).unique
    (by simpa using isDifferential_comp₅ e1 e0) i0
  have c2 : Da ∘ₗ D0 = D0 ∘ₗ Dv D.α := (hD Ω _ _ p.X p.X d₀ d (End.h (p.i D.α))).unique
    (by simpa using isDifferential_comp₅ hDa e0) (by simpa using isDifferential_comp₅ e0 (hv D.α))
  refine ⟨D0 v₀, fun h => hne ?_, ?_⟩
  · have := LinearMap.congr_fun c1 v₀
    simpa [h] using this.symm
  · have h2 := LinearMap.congr_fun c2 v₀
    have h3 : Dv D.α v₀ = s (D.τ j D.α) • v₀ := by
      have := LinearMap.mem_ker.1 hv₀
      simpa [sub_eq_zero] using this
    simp only [LinearMap.comp_apply] at h2
    rw [h2, h3, map_smul]
end SG.TowerPointBaseChange

end
end
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing
noncomputable section
namespace SG.ObjectExtension
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.GoodReductionCriterion₂
export _root_.UnitaryShimuraModels.GoodReductionCriterion₂ (bcP isBaseChange_pullback_fst ext_act ext_pt finComb_eq kernelTrivial_pb level lIso_pb_descend geomFibreH0Finrank_tensorPower thetaTypeLocally_tensorPower closedImmersionBySections_tensorPower)
open AbS UnitaryShimuraModels.Cl AlgebraicGeometry.Polarisation AlgebraicGeometry.PolarisedAbelianScheme
open scoped MonoidalCategory

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D}
section
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] {g : ℕ} {Y : AbS O g} {X : AbS K g} {q : X.A ⟶ Y.A} (hb : IsBC (algebraMap O K) Y X q)
end

theorem exists_extension_over_valuationRing {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] (u : NaiveModuliObject i K) (Y : AbS O D.g) (q : u.X.A ⟶ Y.A) (hn : IsUnit (i.n : O))
    (ht : IsUnit (i.t : O)) (hb : IsBC (algebraMap O K) Y u.X q) (M₀ : u.X.A.Modules) (h₀ : Inv M₀)
    (hK : KernelTrivial u.X.f u.X.L M₀) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : K →+* Ω)
    (hp : 0 < Scheme.Modules.geomFibreH0Finrank u.X.f M₀ Ω s) (e : Nonempty (u.u.pol ≅ tp M₀ i.t)) :
    ∃ (v : NaiveModuliObject i O) (q' : u.X.A ⟶ v.X.A), v.IsNaiveObjectBaseChange (algebraMap O K) u q' := by
  obtain ⟨M, hM, ⟨ε⟩⟩ := AbelianSchemePropertyBundle.exists_isInvertible_pullback_iso_of_isDiscreteValuationRing O K
    Y.f Y.bundle u.X.f q hb.pb M₀ h₀
  have hKY : KernelTrivial Y.f Y.L M := by
    refine Y.bundle.kernelTrivial_of_kernelTrivial_baseChange_field_of_isLocalRing Y.L M hM K ?_
    have hb' := isBaseChange_pullback_fst Y (algebraMap O K)
    let w := hb.pb.lift _ _ hb'.pb.w
    have hw : w ≫ q = pullback.fst _ _ := hb.pb.lift_fst _ _ _
    have hb2 : IsBC (RingHom.id K) u.X (bcP Y (algebraMap O K)) w := hb.cancel (by rw [hw]; exact hb')
      (by rw [AbS.specMap_id₁₀, Category.comp_id]; exact hb.pb.lift_snd _ _ _)
    exact kernelTrivial_of_iso K _ _ _ _ ((Scheme.Modules.pullback w).mapIso ε.symm ≪≫
      (Scheme.Modules.pullbackComp w q).app M ≪≫ (Scheme.Modules.pullbackCongr hw).app M) (kernelTrivial_pb hb2 h₀ hK)
  have hpY : Pos Y M := fun k' _ _ sk =>
    Y.bundle.geomFibreH0Finrank_pos_of_pos_of_injective_of_isDomain Y.L M hM Ω (s.comp (algebraMap O K))
      (s.injective.comp (IsFractionRing.injective O K)) (by
        rwa [← Scheme.Modules.geomFibreH0Finrank_eq_of_isPullback _ Y.f u.X.f q hb.pb M M₀ ε Ω s]) k' sk
  have hL : Inv (A := u.X.A) u.u.pol := u.u.pol_isInvertible
  have eL : Nonempty (pb q (tp M i.t) ≅ u.u.pol) := (cl_eq (h := invertible_pullback _ (invertible_tensorPower hM _)) (h' := hL)).1 (by
    rw [(cl_eq (h := hL) (h' := invertible_tensorPower h₀ _)).2 e, cl_pullback₂ _ (invertible_tensorPower hM _), cl_tensorPower hM, cl_tensorPower h₀, map_nsmul,
      ← (cl_eq (h := invertible_pullback q hM) (h' := h₀)).2 ⟨ε⟩, cl_pullback₂ _ hM])
  obtain ⟨ι, hι⟩ := ext_act hb u.ι
  obtain ⟨π, hπ⟩ := ext_pt hb
  have hπi : Function.Injective π := fun x y h => Subtype.ext (hb.pb.hom_ext (by rw [hπ, hπ, h]) (x.2.trans y.2.symm))
  let P₀ : Fin (2 * D.g) → u.X.Pt (𝟙 _) := u.u.P
  have hP : ∀ j, i.n • π (P₀ j) = 0 := fun j => by
    rw [← map_nsmul, show i.n • P₀ j = 0 from u.u.P_torsion j, map_zero]
  have hlev := level Y i.n hn (fun j => π (P₀ j)) hP fun c c' h => by
    refine u.u.P_indep Ω s c c' ?_
    let r : u.X.Pt (𝟙 _) →+ u.X.Pt (spm s) := Pt.res u.X (spm s) (Category.comp_id _)
    have h' : ∑ j, (c j : ℕ) • P₀ j = ∑ j, (c' j : ℕ) • P₀ j := hπi (by simpa only [map_sum, map_nsmul] using h)
    refine (finComb_eq u.X _ (fun j => r (P₀ j)) _).trans (Eq.trans ?_ (finComb_eq u.X _ (fun j => r (P₀ j)) _).symm)
    have := congrArg r h'
    simp only [map_sum, map_nsmul] at this
    exact this
  let U : PolarisedAbelianScheme D.g (i.t ^ D.g - 1 + 1) i.n O :=
    { A := Y.A, f := Y.f, L := Y.L, comm := Y.comm, bundle := Y.bundle, dim_fibre := Y.dim
      P := fun j => π (P₀ j), P_torsion := hP
      P_indep := fun k' _ _ sk _ _ h => (hlev k' sk).1 h
      P_span := fun k' _ _ sk Q hQ => (hlev k' sk).2 Q hQ
      pol := tp M i.t, pol_isInvertible := invertible_tensorPower hM _
      pol_veryAmple := closedImmersionBySections_tensorPower hM hKY hpY _ i.ht
      pol_finrank := fun k' _ _ sk => geomFibreH0Finrank_tensorPower hM hKY hpY _ (NeZero.pos _) k' sk }
  have hneg : negMor u.X.f u.X.L ≫ q = q ≫ negMor Y.f Y.L := by
    let β := Obj.pu hb u.X.f _ hb.pb.w.symm
    let r : Y.Pt Y.f →+ Y.Pt (q ≫ Y.f) := Pt.res Y q rfl
    have : β (idPt u.X.f) = r (idPt Y.f) := Subtype.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    exact congrArg Subtype.val ((map_neg β _).trans ((congrArg Neg.neg this).trans (map_neg r _).symm))
  have hsym : IsSymmetric Y.f Y.L (tp M i.t) := by
    have := lIso_pb_descend hb hneg ((Category.id_comp q).trans (Category.comp_id q).symm) (invertible_tensorPower hM i.t) hL eL
      ((LocIsoOnBase.equivalence _).trans u.nrm.1 (LevelStructurePoints.locIso _ ((Scheme.Modules.pullbackId _).app _).symm))
    exact (LocIsoOnBase.equivalence _).trans this (LevelStructurePoints.locIso _ ((Scheme.Modules.pullbackId _).app _))
  refine ⟨{ u := U
            theta := thetaTypeLocally_tensorPower U M hM hKY i.hn hn ht rfl hsym
            ι := ι
            nrm := ⟨hsym, lIso_pb_descend hb (hι _) (hι _) (invertible_tensorPower hM i.t) hL eL u.nrm.2⟩
            ros := RelativeGroupLaw.rosatiCompatible_of_rosatiCompatible_generic_of_isDiscreteValuationRing O K
              Y.f Y.L Y.comm Y.bundle u.X.f u.X.L q hb.pb hb.add _ _ _ _ hι star _ (invertible_tensorPower hM _) _ eL u.ros
            Q := fun r => π (u.Q r)
            Q_tors := fun r => (map_nsmul π _ _).symm.trans (by rw [u.Q_tors, map_zero]; rfl) },
    q, hb, hι, eL, fun j => hπ _, fun r => hπ _⟩

theorem exact_root {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (u : NaiveModuliObject i Ω) (K : KEq u.X u.u.pol i.t) :
    ∃ M : u.X.A.Modules, Inv M ∧ KernelTrivial u.X.f u.X.L M ∧ Pos u.X M ∧ Nonempty (u.u.pol ≅ tp M i.t) := by
  have hL : Inv (A := u.X.A) u.u.pol := u.u.pol_isInvertible
  have ht : 0 < i.t := NeZero.pos _
  obtain ⟨c1, c2, c3, c4, -⟩ := clCalc_of_bcEx bcEx_holds Ω D.g D.g u.X u.X
  obtain ⟨r1, r2, -, -, r5⟩ := rosatiCalculus_of_clCalc (clCalc_of_bcEx bcEx_holds) Ω D.g u.X D.O u.ι
  obtain ⟨r5, r6, r7⟩ := r5 D.a D.t₀ D.a.2 D.odd D.a_tr
  obtain ⟨M₀, h₀, e₀⟩ := RosatiCalculusLemmas.root i.t u.u.pol hL ht fun x => (K Ω x).2
  have ro := (r2 _ _ h₀ ht).1 (r1 _ _ hL (invertible_tensorPower h₀ _) e₀ u.ros)
  obtain ⟨M, hM, e, hn⟩ := r7 M₀ h₀ ro
  have e' : SameCl u.X u.u.pol (tp M i.t) :=
    c1.trans (x := ⟨_, hL⟩) (y := ⟨_, invertible_tensorPower h₀ _⟩) (z := ⟨_, invertible_tensorPower hM _⟩) e₀ ((c4 _ _ _ h₀ hM ht).2 e)
  have K1 : KEq u.X M 1 := RosatiCalculusLemmas.keq 1 hM one_pos fun x => by
    obtain ⟨y, rfl⟩ := RosatiCalculusLemmas.exists_nsmul_eq_point₃ i.t ht x
    rw [one_smul, ← K Ω y]
    exact (RosatiCalculusLemmas.memKernel_iff_nsmul_of_sameCl hL hM e' y).symm
  have hp : Pos u.X u.u.pol := fun k' _ _ sk => (Nat.succ_pos _).trans_eq (u.u.pol_finrank k' sk).symm
  exact ⟨M, hM, LevelStructurePoints.ktriv K1, (RosatiCalculusLemmas.pos_root _ _ hL hM ht ht K e').1 hp,
    (locIsoOnBase_iff_nonempty_iso_of_field _ _ _).1 (r5 _ _ hL (invertible_tensorPower hM _) e' u.nrm (r6 _ _ hM hn))⟩

theorem extObj (ob : ObjectBaseChange₂) : ExtObj := by
  intro k _ _ D i O _ _ _ _ K _ _ _ u Y gY hn ht hb hK
  haveI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective O K)
  let Ω := AlgebraicClosure K
  have hL : Inv (A := u.X.A) u.u.pol := u.u.pol_isInvertible
  obtain ⟨w, gw, hw⟩ := (ob k D K Ω (algebraMap K Ω)).1 i u
  have hLw : Inv (A := w.X.A) w.u.pol := w.u.pol_isInvertible
  obtain ⟨M, hM, hMK, hMp, eM⟩ := exact_root w (Obj.kEq_of_isBC_of_lIso hw.1 hL hLw (locIso_of_iso _ hw.2.2.1) hK)
  haveI := u.X.bundle.proper
  let c := hw.1.pb.isoPullback
  obtain ⟨F, hF, N, hN, hcomp⟩ :=
    Scheme.Modules.exists_intermediateField_isInvertible_nonempty_pullback_iso_of_isAlgebraic K Ω u.X.f
      (pb c.inv M) (invertible_pullback _ hM)
  obtain ⟨u', g₁, hu'⟩ := (ob k D K F (algebraMap K F)).1 i u
  have hL' : Inv (A := u'.X.A) u'.u.pol := u'.u.pol_isInvertible
  let c' := hu'.1.pb.isoPullback
  have hs : spm (algebraMap K Ω) = spm (algebraMap F Ω) ≫ spm (algebraMap K F) := by
    rw [← AbS.specMap_comp₂₈, ← IsScalarTower.algebraMap_eq]
  let a : w.X.A ⟶ u'.X.A := hu'.1.pb.lift gw (w.X.f ≫ spm (algebraMap F Ω)) (by rw [hw.1.pb.w, hs, Category.assoc])
  have a1 : a ≫ g₁ = gw := hu'.1.pb.lift_fst _ _ _
  have a2 : a ≫ u'.X.f = _ := hu'.1.pb.lift_snd _ _ _
  have ha : IsBC (algebraMap F Ω) u'.X w.X a :=
    hu'.1.cancel (by rw [a1, ← IsScalarTower.algebraMap_eq]; exact hw.1) a2
  have eN := hcomp (c.inv ≫ a ≫ c'.hom)
    (by rw [Category.assoc, Category.assoc, hu'.1.pb.isoPullback_hom_fst, a1, hw.1.pb.isoPullback_inv_fst])
    (by rw [Category.assoc, Category.assoc, hu'.1.pb.isoPullback_hom_snd, a2, hw.1.pb.isoPullback_inv_snd_assoc])
  have h₀ : Inv (pb c'.hom N) := invertible_pullback _ hN
  have e1 : pbc a (cl _ h₀) = cl M hM := by
    have := congrArg (pbc c.hom) ((cl_eq (h := invertible_pullback _ hN) (h' := invertible_pullback _ hM)).2 eN)
    rwa [cl_pullback₂ _ hN, cl_pullback₂ _ hM, picPullback_comp, picPullback_comp, Iso.hom_inv_id_assoc, Iso.hom_inv_id, picPullback_id, ← picPullback_comp] at this
  obtain ⟨ε⟩ := (cl_eq (h := invertible_pullback a h₀) (h' := hM)).1 e1
  have eL : Nonempty (u'.u.pol ≅ tp (pb c'.hom N) i.t) := by
    refine (locIsoOnBase_iff_nonempty_iso_of_field u'.X.f _ _).1
      (LocIsoOnBase.of_pullback_of_isPullback_of_injective _ (algebraMap F Ω).injective u'.X.L u'.X.bundle _ _ hL'
        (invertible_tensorPower h₀ _) a ha.pb (locIso_of_iso _ ((cl_eq (h := invertible_pullback _ hL') (h' := invertible_pullback _ (invertible_tensorPower h₀ _))).1 ?_)))
    rw [cl_pullback₂ _ hL', cl_pullback₂ _ (invertible_tensorPower h₀ _), cl_tensorPower h₀, map_nsmul, e1, ← cl_tensorPower hM _ (invertible_tensorPower hM _),
      ← (cl_eq (h := hLw) (h' := invertible_tensorPower hM _)).2 eM, ← (cl_eq (h := invertible_pullback _ hL) (h' := hLw)).2 hw.2.2.1,
      ← (cl_eq (h := invertible_pullback _ hL) (h' := hL')).2 hu'.2.2.1, cl_pullback₂ _ hL, cl_pullback₂ _ hL, picPullback_comp, a1]
  letI : Algebra O F := ((algebraMap K F).comp (algebraMap O K)).toAlgebra
  haveI : IsScalarTower O K F := .of_algebraMap_eq fun _ => rfl
  obtain ⟨O', _, _, _, _, _, _, _, hloc, -⟩ :=
    IsDiscreteValuationRing.exists_isDiscreteValuationRing_isFractionRing_faithfullyFlat_of_finiteDimensional O K F
  have hc : (algebraMap K F).comp (algebraMap O K) = (algebraMap O' F).comp (algebraMap O O') :=
    IsScalarTower.algebraMap_eq O O' F
  obtain ⟨Y', gY', hY'⟩ := bcEx_holds O O' (algebraMap O O') _ Y
  have hb2 := hb.comp hu'.1
  rw [hc] at hb2
  let q : u'.X.A ⟶ Y'.A := hY'.pb.lift (g₁ ≫ gY) (u'.X.f ≫ spm (algebraMap O' F))
    (by rw [hb2.pb.w, AbS.specMap_comp₂₈, Category.assoc])
  have hq : IsBC (algebraMap O' F) Y' u'.X q :=
    hY'.cancel (by rw [show q ≫ gY' = _ from hY'.pb.lift_fst _ _ _]; exact hb2) (hY'.pb.lift_snd _ _ _)
  obtain ⟨v, g₂, hv⟩ := exists_extension_over_valuationRing u' Y' q (by simpa using hn.map (algebraMap O O'))
    (by simpa using ht.map (algebraMap O O')) hq _ h₀
    (kernelTrivial_of_kernelTrivial_pullback_of_isPullback_of_field F Ω _ _ _ w.X.L a ha.pb ha.add _ h₀
      (kernelTrivial_of_iso Ω _ _ _ _ ε.symm hMK)) (algebraMap F Ω) (by
        have := hMp Ω (RingHom.id Ω)
        rwa [Scheme.Modules.geomFibreH0Finrank_eq_of_isPullback _ u'.X.f w.X.f a ha.pb _ M ε Ω (RingHom.id Ω),
          RingHom.id_comp] at this) eL
  exact ⟨O', F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    algebraMap O O', hloc, algebraMap K F, v, u', g₁, g₂, hc, hu', hv⟩
end ObjectExtension
theorem object_extension_of_objectBaseChange (ob : ObjectBaseChange₂) : ExtObj := ObjectExtension.extObj ob
end SG

end
end
section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (bcEx_holds bcHom_holds GoodRed)
theorem object_extension_holds : ExtObj := object_extension_of_objectBaseChange (objectBaseChange_of_hom_baseChange bcEx_holds bcHom_holds)
end SG

end
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
open scoped TensorProduct
noncomputable section
namespace SG.TowerPointBaseChange
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.ShimuraModelAssembly
export _root_.UnitaryShimuraModels.ShimuraModelAssembly (app_pointBaseChange)
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] [IsAlgClosed Ω] [CharZero Ω] [IsAlgClosed Ω'] [CharZero Ω']
  {s : 𝓞 k →+* Ω} {σ : Ω →+* Ω'}

theorem hom_det (rig : Rigid) (bh : HomBaseChange) {p : InfiniteLevelPoint D s} {p' : InfiniteLevelPoint D (σ.comp s)} (hp : InfiniteLevelPoint.IsPointBaseChange σ p p') {δ : D.G} {m : ℕ}
    {φ : Hom p.X p.X} {φ' : Hom p'.X p'.X} {g : p'.X.A ⟶ p.X.A} (hb : p.toPObj.IsPolarisedBaseChange σ p'.toPObj g)
    (hg : ∀ y, (p'.μ.η y).1 ≫ g = spm σ ≫ (p.μ.η y).1)
    (h1 : ∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p.μ.η (m • y))
    (h2 : ∀ y, Hom.app φ' _ (p'.μ.η (δ • y)) = p'.μ.η (m • y)) : Hom.m φ' ≫ g = g ≫ Hom.m φ := by
  obtain ⟨b, hbb⟩ := bh Ω Ω' σ D.g D.g p.X p'.X g p.X p'.X g hb.1 hb.1
  have hw := (hbb φ).1
  have : b φ = φ' := HeckeRelationCalculus.ptDet rig _ _ fun x n hn hx => by
    obtain ⟨y, rfl⟩ := p'.μ.surj x n hn hx
    have e : y = δ • (δ⁻¹ • y) := (smul_inv_smul δ y).symm
    rw [e, h2, marking_eq_baseChange_point hb.1 hg, app_pointBaseChange hb.1 hb.1 φ (b φ) hw, h1, ← marking_eq_baseChange_point hb.1 hg]
  rw [← this]; exact hw

theorem lieScalar_baseChange (rig : Rigid) (hD : ExistsUniqueLieDifferential) (hB : LieAlgebraBaseChange) (bh : HomBaseChange) {p : InfiniteLevelPoint D s} {p' : InfiniteLevelPoint D (σ.comp s)}
    (hp : InfiniteLevelPoint.IsPointBaseChange σ p p') {δ : D.G} {m : ℕ} {φ : Hom p.X p.X} {φ' : Hom p'.X p'.X} {μ : Ω} {μ' : Ω'}
    (h1 : ∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p.μ.η (m • y))
    (h2 : ∀ y, Hom.app φ' _ (p'.μ.η (δ • y)) = p'.μ.η (m • y)) {j : D.I} (l1 : LieScal j p φ μ) (l2 : LieScal j p' φ' μ') :
    μ' = σ μ := by
  obtain ⟨g, hb, hg⟩ := id hp
  have hw := hom_det rig bh hp hb hg h1 h2
  obtain ⟨d, Da, Dφ, a1, a2, a3⟩ := l1
  obtain ⟨d', Da', Dφ', b1, b2, b3⟩ := l2
  obtain ⟨v, hv, hav⟩ := lie_vec hD p j d Da a1
  letI : Algebra Ω Ω' := σ.toAlgebra
  obtain ⟨e, he⟩ := hB Ω Ω' D.g p.X p'.X g hb.1 d d'
  have c1 := Adm.Dv_eq_conj_baseChange hD p.X p'.X g hb.1 d d' e he (p.i D.α) (p'.i D.α) (hb.2.1 _)
  have c2 := Adm.Dv_eq_conj_baseChange hD p.X p'.X g hb.1 d d' e he φ φ' hw
  rw [← Adm.eq_Dv_of_isD d hD _ _ a1, ← Adm.eq_Dv_of_isD d' hD _ _ b1] at c1
  rw [← Adm.eq_Dv_of_isD d hD _ _ a2, ← Adm.eq_Dv_of_isD d' hD _ _ b2] at c2
  have ts : ∀ (c : Ω) (w : d.V), (1 : Ω') ⊗ₜ[Ω] (c • w) = σ c • ((1 : Ω') ⊗ₜ[Ω] w) := fun c w => by
    have : σ c = c • (1 : Ω') := by rw [Algebra.smul_def, mul_one]; rfl
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, this, TensorProduct.smul_tmul]
  have app : ∀ (E : Module.End Ω d.V) (w : d.V), e.conj (E.baseChange Ω') (e (1 ⊗ₜ w)) = e (1 ⊗ₜ E w) :=
    fun E w => by
      rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul]
  have hv' : e (1 ⊗ₜ v) ≠ 0 := fun h => hv (by
    have h1 : (1 : Ω') ⊗ₜ[Ω] v = 0 := e.map_eq_zero_iff.1 h
    have := Module.FaithfullyFlat.tensorProduct_mk_injective (A := Ω) (B := Ω') d.V
    exact this (by simpa using h1))
  have e1 : Da' (e (1 ⊗ₜ v)) = (σ.comp s) (D.τ j D.α) • e (1 ⊗ₜ v) := by
    rw [c1, app, hav, ts, map_smul]; rfl
  have e2 := b3 _ e1
  rw [c2, app, a3 v hav, ts, map_smul] at e2
  exact (smul_left_injective _ hv' e2).symm
end SG.TowerPointBaseChange

end
end
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS HomBaseChange ClRigid LieAlgebraBaseChange ExistsUniqueLieDifferential Rigid)
namespace TowerPointBaseChange
open _root_.UnitaryShimuraModels.ShimuraModelAssembly
export _root_.UnitaryShimuraModels.ShimuraModelAssembly (app_pointBaseChange pointBaseChange_injective epi_g hom_desc isBaseChange_comp_iso lIso_iff_cl_eq)
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] [IsAlgClosed Ω] [CharZero Ω] [IsAlgClosed Ω'] [CharZero Ω']
  {s : 𝓞 k →+* Ω} {σ : Ω →+* Ω'}

def levelThreeWithoutPoints (D : Dat k) : Lev D where
  n := 3
  t := 4
  r := 0
  m := 1
  x := Fin.elim0
  hn := le_rfl
  ht := le_rfl
  hm := one_pos
  hx := fun s => s.elim0


theorem exists_desc (ent : Entry) (bh : HomBaseChange) {q₁ q : InfiniteLevelPoint D s} {q₁' q' : InfiniteLevelPoint D (σ.comp s)} {g₁ : q₁'.X.A ⟶ q₁.X.A}
    {g₂ : q'.X.A ⟶ q.X.A} (h₁ : IsBC σ q₁.X q₁'.X g₁) (h₂ : IsBC σ q.X q'.X g₂) (θ' : Hom q₁'.X q'.X) :
    ∃ v : Hom q₁.X q.X, Hom.m θ' ≫ g₂ = g₁ ≫ Hom.m v := by
  obtain ⟨u₁, θ₁, i₁, -⟩ := ent k D Ω s (levelThreeWithoutPoints D) q₁
  obtain ⟨u₂, θ₂, i₂, -⟩ := ent k D Ω s (levelThreeWithoutPoints D) q
  obtain ⟨w, hw⟩ := hom_desc bh (isBaseChange_comp_iso h₁ θ₁ i₁) (isBaseChange_comp_iso h₂ θ₂ i₂) u₁.u.pol u₁.u.pol_isInvertible u₁.u.pol_veryAmple
    u₂.u.pol u₂.u.pol_isInvertible u₂.u.pol_veryAmple θ'
  haveI := i₂
  obtain ⟨ι, hι⟩ := Lvc.exists_inv θ₂
  refine ⟨Hom.comp ι (Hom.comp w θ₁), ?_⟩
  simp only [Hom.comp_m, hι]
  rw [← cancel_mono (Hom.m θ₂)]
  simpa [Category.assoc] using hw

theorem rel_desc (rc : RelCalc) (ent : Entry) (cr : ClRigid) (bh : HomBaseChange) {q₁ q : InfiniteLevelPoint D s}
    {q₁' q' : InfiniteLevelPoint D (σ.comp s)} (h₁ : InfiniteLevelPoint.IsPointBaseChange σ q₁ q₁') (h₂ : InfiniteLevelPoint.IsPointBaseChange σ q q') (h : Rel 1 q₁' q') : Rel 1 q₁ q := by
  obtain ⟨g₁, b₁, e₁⟩ := h₁
  obtain ⟨g₂, b₂, e₂⟩ := h₂
  obtain ⟨θ', ⟨-, hl, hL⟩, hη⟩ := (rc k D Ω' (σ.comp s)).2.2.2.1 q₁' q' h
  obtain ⟨v, hv⟩ := exists_desc ent bh b₁.1 b₂.1 θ'
  haveI := epi_g b₁.1
  refine ⟨1, 1, 1, v, one_pos, one_pos, one_pos, fun b => Hom.ext' ?_, ?_, fun y => ?_⟩
  · have e := congrArg Hom.m (hl b)
    simp only [Hom.comp_m] at e ⊢
    rw [← cancel_epi g₁, ← Category.assoc, ← b₁.2.1, Category.assoc, ← hv, ← Category.assoc, e, Category.assoc,
      b₂.2.1, ← Category.assoc, hv, Category.assoc]
  · have iM := invertible_tensorPower (invertible_pullback (Hom.m v) q.inv) 1
    have iN := invertible_tensorPower q₁.inv 1
    refine ((cr Ω Ω' σ D.g q₁.X q₁'.X g₁ _ _ b₁.1 iM iN).2.2 inferInstance σ.injective).1 ?_
    have c1 := (lIso_iff_cl_eq (invertible_pullback g₁ q₁.inv) q₁'.inv).1 b₁.2.2
    have c2 := (lIso_iff_cl_eq (invertible_pullback g₂ q.inv) q'.inv).1 b₂.2.2
    have c3 := (lIso_iff_cl_eq (invertible_pullback _ q'.inv) q₁'.inv).1 hL
    have hc : cl _ (invertible_pullback g₁ iM) = cl _ (invertible_pullback g₁ iN) := by
      rw [cl_pullback₂ _ iM, cl_pullback₂ _ iN, cl_tensorPower (invertible_pullback _ q.inv), cl_tensorPower q₁.inv, one_smul, one_smul, cl_pullback₂ _ q.inv, picPullback_comp,
        ← hv, ← picPullback_comp, ← cl_pullback₂ g₂ q.inv (invertible_pullback _ q.inv), c2, ← cl_pullback₂ _ q'.inv (invertible_pullback _ q'.inv), c3, ← c1,
        cl_pullback₂ _ q₁.inv]
    rw [sameCl_iff (invertible_pullback g₁ iM) (invertible_pullback g₁ iN)]
    intro T t x y
    rw [hc]
  · apply pointBaseChange_injective b₂.1
    rw [one_smul, one_smul, ← app_pointBaseChange b₁.1 b₂.1 v θ' hv, ← marking_eq_baseChange_point b₁.1 e₁, ← marking_eq_baseChange_point b₂.1 e₂]
    have := hη y
    exact this

theorem rel_iff (hOB : ObjectBaseChange₂) (rc : RelCalc) (act : Act) (ent : Entry) (cr : ClRigid) (bh : HomBaseChange)
    (hs : IsUnit (s D.dis)) {p q : InfiniteLevelPoint D s} {p' q' : InfiniteLevelPoint D (σ.comp s)} (δ : D.G) (hp : InfiniteLevelPoint.IsPointBaseChange σ p p')
    (hq : InfiniteLevelPoint.IsPointBaseChange σ q q') : Rel δ p q ↔ Rel δ p' q' := by
  refine ⟨rel_fwd bh hp hq, fun h => ?_⟩
  obtain ⟨q₁, h₁⟩ := act k D Ω s p δ hs
  obtain ⟨q₁', b₁⟩ := exists_infiniteLevelPoint_baseChange (σ := σ) hOB hs q₁
  have h₂ : Rel δ p' q₁' := rel_fwd bh hp b₁ h₁
  have R := rc k D Ω' (σ.comp s)
  have h₃ : Rel 1 q₁' q' := by
    have := R.2.1 _ _ _ _ _ (R.2.2.1 _ _ _ h₂) h
    rwa [inv_mul_cancel] at this
  have := (rc k D Ω s).2.1 _ _ _ _ _ h₁ (rel_desc rc ent cr bh b₁ hq h₃)
  rwa [mul_one] at this
end TowerPointBaseChange

theorem towerPointCalculus_of_inputs (hOB : ObjectBaseChange₂) (rc : RelCalc) (act : Act) (ent : Entry) (cr : ClRigid) (bh : HomBaseChange) (rig : Rigid)
    (hD : ExistsUniqueLieDifferential) (hB : LieAlgebraBaseChange) : TowerPointCalculus := by
  intro k _ _ D Ω Ω' _ _ _ _ _ _ s s' σ hσ hs
  subst hσ
  refine ⟨fun p => TowerPointBaseChange.exists_infiniteLevelPoint_baseChange hOB hs p, fun p q p' q' δ hp hq => TowerPointBaseChange.rel_iff hOB rc act ent cr bh hs δ hp hq,
    fun p p' p'' h h' => TowerPointBaseChange.rel_fwd bh h h' ((rc k D Ω s).1 p), ?_, ?_⟩
  · rintro i p p' u u' g hp hu h
    exact TowerPointBaseChange.levelImage_baseChange bh hp hu h
  · rintro p p' δ m φ φ' μ μ' hp h1 h2 j l1 l2
    exact TowerPointBaseChange.lieScalar_baseChange rig hD hB bh hp h1 h2 l1 l2
end SG

end
end
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel _root_.IwahoriModel.OrderActionQuasiInverse
theorem pt_surj {κ : Type} [Field κ] [IsAlgClosed κ] {g : ℕ} {X Y : AbS κ g} {φ : Hom X Y} (h : HasQuasiInverse φ) (y : Y.P κ) :
    ∃ x : X.P κ, Hom.app φ _ x = y := by
  obtain ⟨ψ, n, hn, e⟩ := h
  obtain ⟨hf, -, hs⟩ := (isogOf_holds κ g X Y φ ψ n hn e).1
  have hp := (IsPullback.of_hasPullback (Hom.m φ) y.1)
  have h1 : IsFinite (pullback.snd (Hom.m φ) y.1) := MorphismProperty.of_isPullback hp hf
  have h2 : Surjective (pullback.snd (Hom.m φ) y.1) := MorphismProperty.of_isPullback hp hs
  have h3 : IsAffine (pullback (Hom.m φ) y.1) := isAffine_of_isAffineHom (pullback.snd (Hom.m φ) y.1)
  obtain ⟨_, hq⟩ := IwahoriModel.AbelianVarietyQuotientPoints.alg_of (κ := κ) (A := Γ(pullback (Hom.m φ) y.1, ⊤))
    ((pullback (Hom.m φ) y.1).isoSpec.inv ≫ pullback.snd (Hom.m φ) y.1)
  have h4 : IsFinite (spm (algebraMap κ Γ(pullback (Hom.m φ) y.1, ⊤))) := by
    rw [hq]; infer_instance
  have h5 : Module.Finite κ Γ(pullback (Hom.m φ) y.1, ⊤) := by
    exact RingHom.finite_algebraMap.1 ((IsFinite.SpecMap_iff _).1 h4)
  have h6 : Nontrivial Γ(pullback (Hom.m φ) y.1, ⊤) := by
    obtain ⟨p, -⟩ := h2.surj (IsLocalRing.closedPoint κ)
    exact PrimeSpectrum.nontrivial ((pullback (Hom.m φ) y.1).isoSpec.hom p)
  obtain ⟨M, hM⟩ := Ideal.exists_maximal Γ(pullback (Hom.m φ) y.1, ⊤)
  obtain ⟨t, -⟩ := MiddleDegreeVanishing.DerivationCotangentSquare.max_pt (κ := κ) M
  have hz : (spm t.toRingHom ≫ (pullback (Hom.m φ) y.1).isoSpec.inv) ≫ pullback.snd (Hom.m φ) y.1 = 𝟙 _ := by
    rw [Category.assoc, ← hq, ← Spec.map_comp]
    have : CommRingCat.ofHom (algebraMap κ Γ(pullback (Hom.m φ) y.1, ⊤)) ≫ CommRingCat.ofHom t.toRingHom = 𝟙 _ := by
      ext a; exact t.commutes a
    exact (congrArg Spec.map this).trans (Spec.map_id _)
  have hw : (spm t.toRingHom ≫ (pullback (Hom.m φ) y.1).isoSpec.inv) ≫ pullback.fst (Hom.m φ) y.1 ≫ Hom.m φ = y.1 := by
    rw [pullback.condition, ← Category.assoc, hz, Category.id_comp]
  refine ⟨⟨(spm t.toRingHom ≫ (pullback (Hom.m φ) y.1).isoSpec.inv) ≫ pullback.fst (Hom.m φ) y.1, ?_⟩, Subtype.ext hw⟩
  have := y.2
  rw [← hw] at this
  simpa [Hom.over] using this
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {R : Type} [CommRing R] [IsNoetherianRing R] {X Y₁ Y₂ : AbelianSchemeWithAction O R g}
  {c : Cl.Pic X.X.A} {c₁ : Cl.Pic Y₁.X.A} {c₂ : Cl.Pic Y₂.X.A} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X}
  {g₁ : Hom Y₁.X X.X} {g₂ : Hom Y₂.X X.X}
theorem dividesAt_conj_nsmul_of_multiplier (ad : AdjCalc) {w : W} {m n t : ℕ} (hm : 0 < m) (hn : 0 < n) (hco : Nat.Coprime t m)
    (p₁ : IsPol Y₁ c₁ t) (pX : IsPol X c t)
    (e₁ : Hom.comp g₁ f₁ = m • Hom.id X.X)
    (e₂ : Hom.comp g₂ f₂ = (m * n) • Hom.id X.X) (m₁ : Mult c c₁ f₁ m) (m₂ : Mult c c₂ f₂ (m * n))
    (h : L.DividesAtPlace w f₁ f₂) : L.DividesAtPlace (L.c w) f₂ (n • f₁) := by
  obtain ⟨b, ρ, hb, hρ⟩ := h
  have A₁ : Adj c c₁ f₁ g₁ := ((ad R g X.X Y₁.X c c₁).1 f₁ g₁ _ hm m₁ e₁).1
  have A₂ : Adj c c₂ f₂ g₂ := ((ad R g X.X Y₂.X c c₂).1 f₂ g₂ _ (Nat.mul_pos hm hn) m₂ e₂).1
  have k₁ : Hom.comp f₁ g₁ = m • Hom.id Y₁.X := (isogOf_holds R g X.X Y₁.X f₁ g₁ m hm e₁).2
  have hh : m • ρ = Hom.comp f₂ (Hom.comp (End.h (X.i b)) g₁) := by
    rw [← Hom.comp_nsmul_id ρ, ← k₁, ← Hom.comp_assoc, ← hρ, Hom.comp_assoc]
  have A : Adj c₂ c₁ (Hom.comp f₁ (Hom.comp (End.h (X.i (star b))) g₂)) (m • ρ) := by
    intro T s y₂ y₁
    rw [hh]
    simp only [Hom.comp_app]
    have h1 := A₁ T s (Hom.app (End.h (X.i (star b))) s (Hom.app g₂ s y₂)) y₁
    have h2 := pX.ros b T s (Hom.app g₁ s y₁) (Hom.app g₂ s y₂)
    have h3 := A₂ T s (Hom.app (End.h (X.i b)) s (Hom.app g₁ s y₁)) y₂
    rw [h1, Cl.bil_comm c₂, Cl.bil_comm c]
    exact (h3.trans h2).symm
  obtain ⟨ρ', hρ'⟩ := (ad R g Y₂.X Y₁.X c₂ c₁).2.2.2 O Y₁.i t m _ _ ρ p₁ hm hco A rfl
  refine ⟨star b, ρ', (IwahoriModel.PlacesAboveResidueChar.unitAt_iff_unitAt_conj_star L w b).1 hb, tors_free hm ?_⟩
  rw [← Hom.nsmul_comp _ ρ' f₂, ← hρ', Hom.comp_assoc, Hom.comp_assoc, e₂, Hom.comp_nsmul_id, Hom.comp_nsmul,
    Hom.nsmul_comp, smul_smul]
end IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace
end
end
