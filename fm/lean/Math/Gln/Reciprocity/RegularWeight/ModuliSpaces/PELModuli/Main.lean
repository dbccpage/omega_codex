import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.DegreeNormPower
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.DiscreteValuationCompletion
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Isogenies
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BirigidifiedClasses
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.GaloisInvariantQuotient
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.PointsBaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.Correspondences
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.StrictlyHenselianRings
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.CentralDegrees
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.KernelInclusion
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.FrobeniusSymmetricTensors
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.SplitPlaces
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.IgusaSpecialFibre
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.HeckeMapsAndModels
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HasseInvariant
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.KernelOrderDegree
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ValuativeReduction
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.ValuationRingHomomorphisms
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.AdmissibleGeometricPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.SmoothnessCriterion
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.Smoothness
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.IsogenyKernelCount
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.IsogenyReduction
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.FiniteAlgebras
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.DrinfeldHomomorphism
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.Defs
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.QuotientExistence
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectDescent
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.TowerPoints
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HomomorphismBaseChange
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.RelationCalculus
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ModuliExistence
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.AdmissibleClopen
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HodgeBundleFrames
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.InfiniteLevelPoints
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.Statement
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.PairingsIsogenyAdjoints
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.IsogenyQuasiInverse
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.GraphClosureQuasiFinite
import Gln.Functoriality.SmallRank.Schemes.ProjectiveSpace.ProjectiveLineGluing
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.GeometricData02
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.PointTransport
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.IsogenyKernelClosed
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.CoverContext
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.StandardFlag
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
section
namespace SG.Done
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Done
export _root_.UnitaryShimuraModels.Done (clCalc clRigid rosCalc)
theorem object_baseChange_holds : ObjectBaseChange₂ := objectBaseChange_of_hom_baseChange bcEx_holds bcHom_holds
theorem modEx : ModEx := moduli_existence_holds bcHom_holds isogOf_holds
theorem relCalc : RelCalc := relationCalculus_of_rosatiCalculus rigid_holds₂ isogOf_holds factor_holds clCalc rosCalc
theorem entry : Entry := exists_levelImage_of_rosatiCalculus rosCalc
theorem levelStructureCalculus_holds : LevelStructureCalculus := levelStructureCalculus_of_relationCalculus bcEx_holds relCalc
theorem act : Act := action_holds
theorem shEx : ShEx := shimura_model_exists modEx object_baseChange_holds injective_descent_holds admissible_clopen_holds levelStructureCalculus_holds clos_holds
theorem heckeFull : HeckeFull :=
  hecke_full_level_holds bcEx_holds bcHom_holds isogOf_holds factor_holds object_baseChange_holds relCalc act entry levelStructureCalculus_holds
theorem heckeMap_of (ef : EtFor) : HeckeMap :=
  heckeMap_of_levelStructureCalculus ef heckeFull etTrick_holds glue_holds₂ relCalc act entry levelStructureCalculus_holds shEx
theorem towerPointCalculus_holds : TowerPointCalculus := towerPointCalculus_of_inputs object_baseChange_holds relCalc act entry clRigid bcHom_holds rigid_holds₂ lieD_holds lieBC_holds
end SG.Done

end
section
namespace SG.Done
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Done
theorem etFor : EtFor := EtFor_pf3 bcEx_holds bcHom_holds glue_holds₂ levelStructureCalculus_holds entry relCalc
theorem hodgeBundleExists_holds : HodgeBundleExists := hodgeBundleExists_of_objectBaseChange shEx object_baseChange_holds
end SG.Done

end
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence.HeckeCorrLegsFinite
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom HasQuasiInverse)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG

variable {c : Cx} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {s : c.O₀ →+* Ω}

theorem isUnit_comp_dis (c : Cx) (s : c.O₀ →+* Ω) : IsUnit ((s.comp c.s₀) c.D.dis) := c.ok.2.2.map s

theorem rel_one (p : InfiniteLevelPoint c.D (s.comp c.s₀)) : Rel 1 p p := (Done.relCalc c.k c.D Ω (s.comp c.s₀)).1 p

theorem rel_mul {δ δ' : c.D.G} {p p' p'' : InfiniteLevelPoint c.D (s.comp c.s₀)} (h : Rel δ p p') (h' : Rel δ' p' p'') :
    Rel (δ * δ') p p'' := (Done.relCalc c.k c.D Ω (s.comp c.s₀)).2.1 _ _ _ _ _ h h'

theorem rel_inv {δ : c.D.G} {p p' : InfiniteLevelPoint c.D (s.comp c.s₀)} (h : Rel δ p p') : Rel δ⁻¹ p' p :=
  (Done.relCalc c.k c.D Ω (s.comp c.s₀)).2.2.1 _ _ _ h

theorem rel_free {a : c.D.G} {p : InfiniteLevelPoint c.D (s.comp c.s₀)} (ha : a ∈ c.i.K) (h : Rel a p p) : a = 1 :=
  (Done.relCalc c.k c.D Ω (s.comp c.s₀)).2.2.2.2.2 c.i a p ha h

theorem rel_ex (p : InfiniteLevelPoint c.D (s.comp c.s₀)) (δ : c.D.G) : ∃ p', Rel δ p p' :=
  Done.act c.k c.D Ω (s.comp c.s₀) p δ (isUnit_comp_dis c s)

theorem sc_cancel {T : Type} [CommRing T] {x x' : Sp T ⟶ c.S.X} (h : x ≫ c.S.c = x' ≫ c.S.c) : x = x' :=
  haveI := c.S.cl
  (cancel_mono c.S.c).1 h

theorem exists_marked_point_of_geometric_point (oa : ObjAt) (hs : Function.Injective s) {x : Sp Ω ⟶ c.S.X} (hx : x ≫ c.S.f = spm s) :
    ∃ p : InfiniteLevelPoint c.D (s.comp c.s₀), c.IsPointOfTowerPoint s p x := by
  obtain ⟨u, hu⟩ := (oa c).1 Ω s _ hx
  have ad := (c.S.adm s u hs).1 ⟨_, hu⟩
  obtain ⟨q, hq⟩ := ((Done.levelStructureCalculus_holds c.k c.D Ω (s.comp c.s₀) c.i (isUnit_comp_dis c s)).1 u).1 ad
  exact ⟨q, u, hq, hu⟩

theorem ofP_eq_of_rel {p p' : InfiniteLevelPoint c.D (s.comp c.s₀)} {x x' : Sp Ω ⟶ c.S.X} {a : c.D.G} (ha : a ∈ c.i.K)
    (hr : Rel a p p') (h : c.IsPointOfTowerPoint s p x) (h' : c.IsPointOfTowerPoint s p' x') : x = x' := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨u', hu', e'⟩ := h'
  have := (Done.levelStructureCalculus_holds c.k c.D Ω (s.comp c.s₀) c.i (isUnit_comp_dis c s)).2.2 p p' u u' hu hu'
  exact sc_cancel (e.trans (((c.S.pt_iff s u u').2 (this.2 ⟨a, ha, hr⟩)).trans e'.symm))

theorem exists_rel_of_ofP {p p' : InfiniteLevelPoint c.D (s.comp c.s₀)} {x : Sp Ω ⟶ c.S.X} (h : c.IsPointOfTowerPoint s p x) (h' : c.IsPointOfTowerPoint s p' x) :
    ∃ a ∈ c.i.K, Rel a p p' := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨u', hu', e'⟩ := h'
  exact ((Done.levelStructureCalculus_holds c.k c.D Ω (s.comp c.s₀) c.i (isUnit_comp_dis c s)).2.2 p p' u u' hu hu').1
    ((c.S.pt_iff s u u').1 (e.symm.trans e'))

variable {w : c.D.I} {j : ℕ} {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}

section
variable (J : HeckeCorrespondenceScheme c w j) (lw : PELLocalDataAtPlace c.D c.L w v) (dc : IsogenyLatticeDictionary) (cp : HeckeCorrGeometricPoints) (hs : Function.Injective s) (h₁ : 1 ≤ j)
  (h₂ : j ≤ 2 * Rank.r)
include J lw dc cp hs h₁ h₂

theorem inc_k (a : LocalGL₃ v) : lw.inc a ∈ c.i.K ↔ a ∈ KLf v :=
  (dc c.k c.D c.i c.L w E v lw Ω (s.comp c.s₀) 1 c.hn c.ht c.hm (isUnit_comp_dis c s) le_rfl (by omega)).1 a

theorem z_two {p : InfiniteLevelPoint c.D (s.comp c.s₀)} {x : Sp Ω ⟶ c.S.X} (hx : c.IsPointOfTowerPoint s p x) {δ : LocalGL₃ v} (hδ : δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j) :
    ∃ (z : Sp Ω ⟶ J.C) (p' : InfiniteLevelPoint c.D (s.comp c.s₀)), IsPt J s (lw.inc δ) z p p' ∧ z ≫ J.c₂ = x := by
  have P := cp c w j J E v lw Ω s h₁ h₂ hs δ hδ
  obtain ⟨p', hp⟩ := rel_ex p (lw.inc δ)
  obtain ⟨z, hz, -⟩ := P.1 _ _ hp
  exact ⟨z, p', hz, ofP_eq_of_rel c.i.K.one_mem (rel_one _) (P.2.1 z _ _ hz).1 hx⟩

theorem same_z {p : InfiniteLevelPoint c.D (s.comp c.s₀)} {δ δ' : LocalGL₃ v} (hδ : δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j) (hδ' : δ' ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j) {z z' q q'}
    (hz : IsPt J s (lw.inc δ) z p q) (hz' : IsPt J s (lw.inc δ') z' p q') : z = z' ↔ δ⁻¹ * δ' ∈ KLf v := by
  rw [(cp c w j J E v lw Ω s h₁ h₂ hs δ hδ).2.2.2.2 δ' hδ' _ _ _ _ _ _ hz hz',
    ← inc_k J lw dc cp hs h₁ h₂, map_mul, map_inv]
  constructor
  · rintro ⟨a, ha, hr, h⟩
    obtain rfl := rel_free ha hr
    simpa using h
  · exact fun h => ⟨1, c.i.K.one_mem, rel_one _, by simpa using h⟩

theorem card_two {p : InfiniteLevelPoint c.D (s.comp c.s₀)} {x : Sp Ω ⟶ c.S.X} (hx : c.IsPointOfTowerPoint s p x) :
    ∃ f : {d : LocalGL₃ v ⧸ KLf v // d.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j} → {z : Sp Ω ⟶ J.C // z ≫ J.c₂ = x}, Function.Bijective f := by
  choose g q hI h2 using fun d : {d : LocalGL₃ v ⧸ KLf v // d.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j} => z_two J lw dc cp hs h₁ h₂ hx d.2
  refine ⟨fun d => ⟨g d, h2 d⟩, fun d d' e => ?_, fun z => ?_⟩
  · have := (same_z J lw dc cp hs h₁ h₂ d.2 d'.2 (hI d) (hI d')).1 (congrArg Subtype.val e)
    exact Subtype.ext ((QuotientGroup.out_eq' _).symm.trans ((QuotientGroup.eq.2 this).trans (QuotientGroup.out_eq' _)))
  · obtain ⟨δ₀, h₀⟩ := IwahoriModel.ModuliPoints.InfiniteLevelPointLifts.heckeSet_nonempty (v := v) j
    have hof : c.IsPointOfTowerPoint s p (z.1 ≫ J.c₂) := by rw [z.2]; exact hx
    obtain ⟨δ, hδ, p', hI'⟩ := (cp c w j J E v lw Ω s h₁ h₂ hs δ₀ h₀).2.2.2.1 z.1 _ hof
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (KLf v) δ
    have hm : (δ : LocalGL₃ v ⧸ KLf v).out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j := by rw [hk]; exact UnitarySimilitudeShimura.LocalHeckeLift.mul_mem_Tset_right k.2 hδ
    refine ⟨⟨_, hm⟩, Subtype.ext ((same_z J lw dc cp hs h₁ h₂ hm hδ (hI ⟨_, hm⟩) hI').2 ?_)⟩
    rw [hk, mul_inv_rev, inv_mul_cancel_right]
    exact inv_mem k.2

theorem z_one {p' : InfiniteLevelPoint c.D (s.comp c.s₀)} {x : Sp Ω ⟶ c.S.X} (hx : c.IsPointOfTowerPoint s p' x) {η : LocalGL₃ v} (hη : η⁻¹ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j) :
    ∃ (z : Sp Ω ⟶ J.C) (p : InfiniteLevelPoint c.D (s.comp c.s₀)), Rel (lw.inc η) p' p ∧ IsPt J s (lw.inc η⁻¹) z p p' ∧ z ≫ J.c₁ = x := by
  have P := cp c w j J E v lw Ω s h₁ h₂ hs _ hη
  obtain ⟨p, hp⟩ := rel_ex p' (lw.inc η)
  have hr : Rel (lw.inc η⁻¹) p p' := by rw [map_inv]; exact rel_inv hp
  obtain ⟨z, hz, -⟩ := P.1 _ _ hr
  exact ⟨z, p, hp, hz, ofP_eq_of_rel c.i.K.one_mem (rel_one _) (P.2.1 z _ _ hz).2 hx⟩

theorem same_one {p' p q : InfiniteLevelPoint c.D (s.comp c.s₀)} {η η' : LocalGL₃ v} (hη : η⁻¹ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j) (hη' : η'⁻¹ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j)
    (r : Rel (lw.inc η) p' p) (r' : Rel (lw.inc η') p' q) {z z' : Sp Ω ⟶ J.C} (hz : IsPt J s (lw.inc η⁻¹) z p p')
    (hz' : IsPt J s (lw.inc η'⁻¹) z' q p') (e : z = z') : η⁻¹ * η' ∈ KLf v := by
  obtain ⟨a, ha, hr, hk⟩ := ((cp c w j J E v lw Ω s h₁ h₂ hs _ hη).2.2.2.2 _ hη' _ _ _ _ _ _ hz hz').1 e
  rw [map_inv, map_inv, inv_inv] at hk
  have h1 := rel_free hk (rel_mul (rel_mul r hr) (rel_inv r'))
  have h2 : a = lw.inc (η⁻¹ * η') := by
    rw [map_mul, map_inv, eq_inv_mul_iff_mul_eq]
    exact mul_inv_eq_one.1 h1
  exact (inc_k J lw dc cp hs h₁ h₂ _).1 (h2 ▸ ha)

theorem fix_tgt {p' : InfiniteLevelPoint c.D (s.comp c.s₀)} {z : Sp Ω ⟶ J.C} (hf : z ≫ J.c₂ ≫ c.S.f = spm s) (hp : c.IsPointOfTowerPoint s p' (z ≫ J.c₁)) :
    ∃ δ' ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j, ∃ q, IsPt J s (lw.inc δ') z q p' := by
  obtain ⟨δ₀, h₀⟩ := IwahoriModel.ModuliPoints.InfiniteLevelPointLifts.heckeSet_nonempty (v := v) j
  have P := cp c w j J E v lw Ω s h₁ h₂ hs δ₀ h₀
  obtain ⟨p₀, p₀', hI⟩ := P.2.2.1 z hf
  obtain ⟨a, ha, hr⟩ := exists_rel_of_ofP (P.2.1 z _ _ hI).2 hp
  obtain ⟨β, hβ, hc⟩ := (dc c.k c.D c.i c.L w E v lw Ω (s.comp c.s₀) 1 c.hn c.ht c.hm (isUnit_comp_dis c s) le_rfl
    (by omega)).2.1 a ha
  have hβK := (inc_k J lw dc cp hs h₁ h₂ β).2 hβ
  obtain ⟨e, rfl⟩ : ∃ e, a = e * lw.inc β := ⟨a * (lw.inc β)⁻¹, by group⟩
  have hc' : e * lw.inc δ₀ = lw.inc δ₀ * e := by simpa using (hc δ₀).eq
  have he : e ∈ c.i.K := by simpa using c.i.K.mul_mem ha (c.i.K.inv_mem hβK)
  obtain ⟨q, hq⟩ := rel_ex p₀ e
  have h' : δ₀ * β ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j := UnitarySimilitudeShimura.LocalHeckeLift.mul_mem_Tset_right hβ h₀
  have r : Rel (lw.inc (δ₀ * β)) q p' := by
    have r₀ := rel_mul (rel_mul (rel_inv hq) hI.1) hr
    have e₀ : e⁻¹ * lw.inc δ₀ * (e * lw.inc β) = lw.inc (δ₀ * β) := by
      rw [map_mul, mul_assoc e⁻¹, ← mul_assoc (lw.inc δ₀), ← hc', mul_assoc e, inv_mul_cancel_left]
    rwa [e₀] at r₀
  obtain ⟨z', hz', -⟩ := (cp c w j J E v lw Ω s h₁ h₂ hs _ h').1 _ _ r
  have : z = z' := (P.2.2.2.2 _ h' _ _ _ _ _ _ hI hz').2 ⟨e, he, hq, by
    rw [map_mul, ← mul_assoc, mul_assoc _ e, hc', mul_assoc, mul_assoc, inv_mul_cancel_left]
    exact ha⟩
  exact ⟨_, h', q, this ▸ hz'⟩

theorem card_one {p' : InfiniteLevelPoint c.D (s.comp c.s₀)} {x : Sp Ω ⟶ c.S.X} (hx : c.IsPointOfTowerPoint s p' x) (hf : x ≫ c.S.f = spm s) :
    ∃ f : {d : LocalGL₃ v ⧸ KLf v // d.out⁻¹ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j} → {z : Sp Ω ⟶ J.C // z ≫ J.c₁ = x}, Function.Bijective f := by
  choose g q hr hI h1 using fun d : {d : LocalGL₃ v ⧸ KLf v // d.out⁻¹ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j} => z_one J lw dc cp hs h₁ h₂ hx d.2
  refine ⟨fun d => ⟨g d, h1 d⟩, fun d d' e => ?_, fun z => ?_⟩
  · have := same_one J lw dc cp hs h₁ h₂ d.2 d'.2 (hr d) (hr d') (hI d) (hI d') (congrArg Subtype.val e)
    exact Subtype.ext ((QuotientGroup.out_eq' _).symm.trans ((QuotientGroup.eq.2 this).trans (QuotientGroup.out_eq' _)))
  · have hf' : z.1 ≫ J.c₂ ≫ c.S.f = spm s := by rw [← J.ov, ← Category.assoc, z.2, hf]
    obtain ⟨δ', h', q', hz'⟩ := fix_tgt J lw dc cp hs h₁ h₂ hf' (z.2.symm ▸ hx)
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (KLf v) δ'⁻¹
    have hm : ((δ'⁻¹ : LocalGL₃ v) : LocalGL₃ v ⧸ KLf v).out⁻¹ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j := by
      rw [hk, mul_inv_rev, inv_inv]
      exact UnitarySimilitudeShimura.LocalHeckeLift.mul_mem_Tset_left (inv_mem k.2) h'
    have hkK := (inc_k J lw dc cp hs h₁ h₂ (k : LocalGL₃ v)).2 k.2
    have r₁ := rel_mul hz'.1 (hr ⟨_, hm⟩)
    have e₁ : lw.inc δ' * lw.inc ((δ'⁻¹ : LocalGL₃ v) : LocalGL₃ v ⧸ KLf v).out = lw.inc (k : LocalGL₃ v) := by
      rw [← map_mul, hk, mul_inv_cancel_left]
    rw [e₁] at r₁
    refine ⟨⟨_, hm⟩, Subtype.ext ((((cp c w j J E v lw Ω s h₁ h₂ hs _ h').2.2.2.2 _ hm _ _ _ _ _ _ hz' (hI ⟨_, hm⟩)).2
      ⟨_, hkK, r₁, ?_⟩).symm)⟩
    rw [hk, mul_inv_rev, inv_inv, map_mul, map_inv, mul_assoc, mul_inv_cancel_left, inv_mul_cancel]
    exact c.i.K.one_mem
end

theorem fin_two (v : AutomorphyLiftingStatement.Pl E) (j : ℕ) : Finite {d : LocalGL₃ v ⧸ KLf v // d.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j} := by
  have h := (UnitarySimilitudeShimura.LocalHeckeLift.heckeFunction_heckeIndicator (w := v) (N := 2 * Rank.r) j).2
  simp only [UnitarySimilitudeShimura.CC.mem_T_iff] at h
  exact h.to_subtype

theorem fin_one (v : AutomorphyLiftingStatement.Pl E) {j : ℕ} (hj : j ≤ 2 * Rank.r) : Finite {d : LocalGL₃ v ⧸ KLf v // d.out⁻¹ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j} := by
  have := fin_two v (2 * Rank.r - j)
  have key : ∀ d : {d : LocalGL₃ v ⧸ KLf v // d.out⁻¹ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j},
      ((UnitarySimilitudeShimura.CC.zs v (2 * Rank.r) * d.1.out : LocalGL₃ v) : LocalGL₃ v ⧸ KLf v).out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) (2 * Rank.r - j) := fun d => by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (KLf v) (UnitarySimilitudeShimura.CC.zs v (2 * Rank.r) * d.1.out)
    rw [hk]
    exact UnitarySimilitudeShimura.LocalHeckeLift.mul_mem_Tset_right k.2 ((UnitarySimilitudeShimura.CC.inv_T hj _).1 d.2)
  refine Finite.of_injective (fun d => (⟨_, key d⟩ : {d : LocalGL₃ v ⧸ KLf v // d.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) (2 * Rank.r - j)})) fun d d' e => ?_
  have e' := QuotientGroup.eq.1 (congrArg Subtype.val e)
  have e'' : d.1.out⁻¹ * d'.1.out ∈ KLf v := by simpa [mul_assoc] using e'
  exact Subtype.ext ((QuotientGroup.out_eq' _).symm.trans ((QuotientGroup.eq.2 e'').trans (QuotientGroup.out_eq' _)))
end IwahoriModel.IsogenyCorrespondence.HeckeCorrLegsFinite
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG
namespace AdmissibleQuasiInverse
open _root_.IwahoriModel.AbelianSchemeProduct _root_.IwahoriModel.IsogenyAtPlaceCancellation
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents O W)

theorem e_idem (w : W) : ∃ b, L.e w - L.e w * L.e w = (L.l : O) * b := by
  classical
  obtain ⟨b, hb⟩ := L.e_sum
  have h1 : (L.l : O) ∣ ∑ u ∈ Finset.univ.erase w, L.e w * L.e u := Finset.dvd_sum fun u hu => by
    obtain ⟨d, hd⟩ := L.e_orth w u (Finset.ne_of_mem_erase hu).symm
    exact ⟨d, hd⟩
  obtain ⟨d, hd⟩ := h1
  have h2 : ∑ u, L.e u = L.e w + ∑ u ∈ Finset.univ.erase w, L.e u :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ w)).symm
  have h3 : L.e w * ∑ u, L.e u = L.e w * (1 + (L.l : O) * b) := by rw [hb]
  rw [h2, mul_add, Finset.mul_sum, hd] at h3
  exact ⟨d - L.e w * b, by linear_combination -h3⟩

theorem un_one_sub_idempotent {u w : W} (h : u ≠ w) : L.IsUnitAtPlace u (1 - L.e w) := fun b' hb' => by
  obtain ⟨b, hb⟩ := L.e_orth w u h.symm
  exact L.e_ne u (b + b') (by linear_combination hb' + hb)

variable {g : ℕ} {T : Type} [CommRing T] [IsNoetherianRing T]

theorem act_mul (X : AbelianSchemeWithAction O T g) (a b : O) :
    Hom.comp (End.h (X.i a)) (End.h (X.i b)) = End.h (X.i (a * b)) := by
  rw [map_mul]; rfl

theorem act_nat (X : AbelianSchemeWithAction O T g) (n : ℕ) (b : O) :
    End.h (X.i ((n : O) * b)) = Hom.comp (End.h (X.i b)) (n • Hom.id X.X) := by
  have h : X.i ((n : O) * b) = X.i b * (n • (1 : End X.X)) := by
    rw [map_mul, map_natCast, nsmul_one, Nat.cast_comm]
  exact h

theorem mul_one' (X : AbelianSchemeWithAction O T g) : L.mul X 1 = L.l • Hom.id X.X := by
  simp only [SplitPlaceIdempotents.mul, pow_one]

variable [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {w : W} {X Y : AbelianSchemeWithAction O T g} {φ : Hom X.X Y.X}

theorem dvdAt_of_kills_away (hk : Kills (L.l • Hom.id X.X) (Hom.comp φ (End.h (X.i (1 - L.e w))))) {u : W} (hu : u ≠ w) :
    L.DividesAtPlace u (Y₁ := X) (Y₂ := Y) (L.mul X 1) φ := by
  obtain ⟨ρ, hρ, -⟩ := factor_holds T g g g X.X X.X Y.X (L.l • Hom.id X.X) _ (isog_nsmul L.prime.pos)
    fun A _ _ x hx => hk A x hx
  exact ⟨1 - L.e w, ρ, un_one_sub_idempotent L hu, by rw [mul_one']; exact hρ.symm⟩

theorem q_mul (X : AbelianSchemeWithAction O T g) : IsLinearQuasiInvertible (X := X) (Y := X) (L.mul X 1) :=
  ⟨mul_lin L X 1, L.mul X 1, _, pow_pos L.prime.pos _, mul_mul' L X 1 1⟩

theorem kills_of (hl : IsOrderLinearHom X.i Y.i φ) (h : ∀ u, u ≠ w → L.DividesAtPlace u (Y₁ := X) (Y₂ := Y) (L.mul X 1) φ) :
    Kills (L.l • Hom.id X.X) (Hom.comp φ (End.h (X.i (1 - L.e w)))) := by
  have lin₂ : IsOrderLinearHom X.i Y.i (Hom.comp φ (End.h (X.i (1 - L.e w)))) := fun b => by
    rw [comp_assoc', act_mul, mul_comm, ← act_mul, ← comp_assoc', hl b, comp_assoc']
  have key : ∀ u, L.DividesAtPlace u (Y₁ := X) (Y₂ := Y) (L.mul X 1) (Hom.comp φ (End.h (X.i (1 - L.e w)))) := fun u => by
    by_cases hu : u = w
    · subst hu
      obtain ⟨b, hb⟩ := e_idem L u
      refine ⟨L.e u, Hom.comp φ (End.h (X.i b)), ((divisibilityAtPlaceCalculus_holds O W L g T).1 u).2.1, ?_⟩
      have e : (1 - L.e u) * L.e u = (L.l : O) * b := by linear_combination hb
      rw [comp_assoc', act_mul, e, act_nat, mul_one', comp_assoc']
    · obtain ⟨b, ρ, hb, e⟩ := h u hu
      refine ⟨b, Hom.comp ρ (End.h (X.i (1 - L.e w))), hb, ?_⟩
      rw [comp_assoc', act_mul, mul_comm, ← act_mul, ← comp_assoc', e, comp_assoc', comp_assoc',
        mul_lin L X 1]
  obtain ⟨ρ, hρ⟩ := ((divisibilityAtPlaceCalculus_holds O W L g T).2.2.2.2.2 w X X Y (L.mul X 1) _ (q_mul L X) lin₂).2.2.2 (1 + 1) (L.mul X 1)
    (mul_mul' L X 1 1) key
  intro A _ _ x hx
  rw [← hρ, mul_one', Hom.comp_app, hx, map_zero]

end AdmissibleQuasiInverse
open AdmissibleQuasiInverse _root_.IwahoriModel.AbelianSchemeProduct _root_.IwahoriModel.IsogenyAtPlaceCancellation

theorem qiGeo : MultiplierQuasiInverse := by
  intro k _ _ D i Ω _ _ _ s u u' φ m hd hu hu' hm hM
  obtain ⟨p, hp⟩ := ((IwahoriModel.SG.Done.levelStructureCalculus_holds k D Ω s i hd).1 u).1 hu
  obtain ⟨p', hp'⟩ := ((IwahoriModel.SG.Done.levelStructureCalculus_holds k D Ω s i hd).1 u').1 hu'
  exact AdmissibleIsogenyQuasiInverse.exists_quasiInverse_of_level_of_multiplier isogMult hp hp' hm hM

theorem atwOf : IsogenyAtPlaceIffClosedConditions := by
  intro O _ _ _ _ _ W _ L g T _ _ w t X Y c c' φ ht pX pY
  have e₁ : Hom.comp (L.mul X 1) (L.mul X 1) = L.mul X 2 := mul_mul' L X 1 1
  have m₁ : Mult c c (L.mul X 1) (L.l ^ 2) := mult_mul L X c 1
  refine ⟨fun ψ lin mu e ki => ?_, fun j ty => ?_⟩
  · have A : ∀ u, u ≠ w → L.DividesAtPlace u (Y₁ := X) (Y₂ := Y) (L.mul X 1) φ := fun u hu => dvdAt_of_kills_away L ki hu
    have B : ∀ u, u ≠ L.c w → L.DividesAtPlace u (Y₁ := Y) (Y₂ := X) φ (L.mul X 1) := fun u hu => by
      have h := dual divisibilityAtPlaceCalculus_holds adjointCalculus_holds ht pX pY (mul_lin L X 1) lin e₁ e m₁ mu
        (A (L.c u) fun h => hu (by rw [← h, L.cc]))
      rwa [L.cc] at h
    exact ⟨⟨lin, ⟨ψ, e⟩, mu, fun u h1 h2 => ⟨B u h2, A u h1⟩⟩, A _ (L.c_ne w), B w (L.c_ne w).symm⟩
  · obtain ⟨ψ, e⟩ := ty.qi
    have C : L.DividesAtPlace (L.c w) (Y₁ := X) (Y₂ := Y) (L.mul X 1) φ :=
      dual divisibilityAtPlaceCalculus_holds adjointCalculus_holds ht pY pX ty.lin (mul_lin L X 1) e e₁ ty.mult m₁ ty.dv
    refine kills_of L ty.lin fun u hu => ?_
    by_cases h : u = L.c w
    · exact h ▸ C
    · exact (ty.off u hu h).2

end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option linter.style.haveILetI false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
open _root_.MiddleDegreeVanishing.HeckeCorrespondence (propCrit)
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG
namespace HeckeCorrValuativeLift

theorem specMap_comp_eq₄ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (φ : A →+* B) (ψ : B →+* C) :
    spm (ψ.comp φ) = spm ψ ≫ spm φ := by simp [spm]

theorem lift_closed {O K : Type} [CommRing O] [IsDomain O] [ValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    {X M : SmallScheme₄} (i : X ⟶ M) [IsClosedImmersion i] (y : Sp O ⟶ M) (g : Sp K ⟶ X)
    (h : g ≫ i = spm (algebraMap O K) ≫ y) : ∃ x : Sp O ⟶ X, x ≫ i = y ∧ spm (algebraMap O K) ≫ x = g := by
  have hE : (ValuativeCriterion.Existence ⊓ @QuasiCompact) i := by
    rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
  let S : ValuativeCommSq i := ⟨O, K, g, y, ⟨h⟩⟩
  obtain ⟨l⟩ := (hE.1 S).exists_lift
  exact ⟨l.l, l.fac_right, l.fac_left⟩

theorem core_hens (hG : GoodIso) (hO : ObjAt) (c : Cx) {C : SmallScheme₄} (a b : C ⟶ c.S.X) (hab : a ≫ c.S.f = b ≫ c.S.f)
    (hq : ∀ (K : Type) [Field K] (s : c.O₀ →+* K) (z : Sp K ⟶ C) (u v : NaiveModuliObject c.i K), c.IsObjectAtPoint s (z ≫ a) u → c.IsObjectAtPoint s (z ≫ b) v →
      ∃ (φ : Hom u.X v.X) (ψ : Hom v.X u.X) (m : ℕ), 0 < m ∧ Hom.comp ψ φ = m • Hom.id _)
    (T L : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [CharZero T] [HenselianLocalRing T] [Field L]
    [Algebra T L] [IsFractionRing T L] (x : Sp T ⟶ c.S.X) (z : Sp L ⟶ C) (s : c.O₀ →+* T) (hx : x ≫ c.S.f = spm s)
    (hz : z ≫ a = spm (algebraMap T L) ≫ x) :
    ∃ (T' L' : Type) (_ : CommRing T') (_ : IsDomain T') (_ : IsDiscreteValuationRing T') (_ : Field L') (_ : Algebra T' L')
      (_ : IsFractionRing T' L') (φ : T →+* T') (_ : IsLocalHom φ) (χ : L →+* L') (x' : Sp T' ⟶ c.S.X),
      χ.comp (algebraMap T L) = (algebraMap T' L').comp φ ∧ spm (algebraMap T' L') ≫ x' = spm χ ≫ z ≫ b := by
  obtain ⟨u, hu⟩ := (hO c).1 T s x hx
  obtain ⟨uK, gu, hB⟩ := (Done.object_baseChange_holds c.k c.D T L (algebraMap T L)).1 c.i u
  have huK : c.IsObjectAtPoint ((algebraMap T L).comp s) (z ≫ a) uK := by
    have hu' : x ≫ c.S.c = c.S.pt s u := hu
    show (z ≫ a) ≫ c.S.c = _
    rw [c.S.pt_bc s _ u uK gu hB, hz, Category.assoc, hu']
  have hzb : (z ≫ b) ≫ c.S.f = spm ((algebraMap T L).comp s) := by
    rw [Category.assoc, ← hab, ← Category.assoc, hz, Category.assoc, hx, specMap_comp_eq₄]
  obtain ⟨v, hv⟩ := (hO c).1 _ _ _ hzb
  obtain ⟨φ, ψ, m, hm, hc⟩ := hq _ _ _ uK v huK hv
  have hk := ((hO c).2.2.2.1 _ _ _ v hv).2.1
  have un : ∀ n : ℕ, IsUnit (n : c.O₀) → IsUnit (n : T) := fun n h => by simpa using h.map s
  obtain ⟨O', K', _, _, _, _, _, _, φO, hlO, χ, v', vK, g₁, g₂, hcomm, hb₁, hb₂⟩ :=
    hG c.k c.D c.i c.i T L u uK gu v φ ψ m hB hm hc (un _ c.ok.1) (un _ c.ok.2.1) hk
  have e1 := c.S.pt_bc (φO.comp s) _ v' vK g₂ hb₂
  have e2 := c.S.pt_bc ((algebraMap T L).comp s) χ v vK g₁ hb₁
  have e3 : (algebraMap O' K').comp (φO.comp s) = χ.comp ((algebraMap T L).comp s) := by
    rw [← RingHom.comp_assoc, ← hcomm, RingHom.comp_assoc]
  have hv' : (z ≫ b) ≫ c.S.c = _ := hv
  have hgen : (spm χ ≫ z ≫ b) ≫ c.S.c = spm (algebraMap O' K') ≫ c.S.pt (φO.comp s) v' := by
    rw [← e1, e3, e2, ← hv', Category.assoc]
  have := c.S.cl
  obtain ⟨x', -, hx'⟩ := lift_closed c.S.c _ _ hgen
  exact ⟨O', K', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, φO, hlO, χ, x',
    hcomm, hx'⟩

theorem exists_frac (T : Type) [CommRing T] [IsDomain T] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra T L), IsFractionRing T L :=
  ⟨FractionRing T, inferInstance, inferInstance, inferInstance⟩

theorem lift_frac {T L T₁ L₁ : Type} [CommRing T] [IsDomain T] [Field L] [Algebra T L] [IsFractionRing T L] [CommRing T₁]
    [IsDomain T₁] [Field L₁] [Algebra T₁ L₁] [IsFractionRing T₁ L₁] (φ₁ : T →+* T₁) (hi : Function.Injective φ₁) :
    ∃ χ₁ : L →+* L₁, χ₁.comp (algebraMap T L) = (algebraMap T₁ L₁).comp φ₁ := by
  have hinj : Function.Injective ((algebraMap T₁ L₁).comp φ₁) := (IsFractionRing.injective T₁ L₁).comp hi
  exact ⟨IsFractionRing.lift hinj, RingHom.ext fun t => IsFractionRing.lift_algebraMap hinj t⟩

theorem core (hG : GoodIso) (hO : ObjAt) (c : Cx) {C : SmallScheme₄} (a b : C ⟶ c.S.X) (hab : a ≫ c.S.f = b ≫ c.S.f)
    (hq : ∀ (K : Type) [Field K] (s : c.O₀ →+* K) (z : Sp K ⟶ C) (u v : NaiveModuliObject c.i K), c.IsObjectAtPoint s (z ≫ a) u → c.IsObjectAtPoint s (z ≫ b) v →
      ∃ (φ : Hom u.X v.X) (ψ : Hom v.X u.X) (m : ℕ), 0 < m ∧ Hom.comp ψ φ = m • Hom.id _)
    (T L : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field L] [CharZero L] [Algebra T L]
    [IsFractionRing T L] (x : Sp T ⟶ c.S.X) (z : Sp L ⟶ C) (s : c.O₀ →+* T) (hx : x ≫ c.S.f = spm s)
    (hz : z ≫ a = spm (algebraMap T L) ≫ x) :
    ∃ (T' L' : Type) (_ : CommRing T') (_ : IsDomain T') (_ : IsLocalRing T') (_ : Field L') (_ : Algebra T' L')
      (_ : IsFractionRing T' L') (φ : T →+* T') (_ : IsLocalHom φ) (χ : L →+* L') (x' : Sp T' ⟶ c.S.X),
      χ.comp (algebraMap T L) = (algebraMap T' L').comp φ ∧ spm (algebraMap T' L') ≫ x' = spm χ ≫ z ≫ b := by
  obtain ⟨T₁, _, _, _, _, φ₁, hl₁, hi₁⟩ := hensExt T
  have : CharZero T := ((algebraMap T L).charZero_iff (IsFractionRing.injective T L)).2 inferInstance
  have : CharZero T₁ := (φ₁.charZero_iff hi₁).1 inferInstance
  obtain ⟨L₁, _, _, _⟩ := exists_frac T₁
  obtain ⟨χ₁, hχ⟩ := lift_frac (T := T) (L := L) (L₁ := L₁) φ₁ hi₁
  have hx₁ : (spm φ₁ ≫ x) ≫ c.S.f = spm (φ₁.comp s) := by rw [Category.assoc, hx, specMap_comp_eq₄]
  have hza : (spm χ₁ ≫ z) ≫ a = spm (algebraMap T₁ L₁) ≫ spm φ₁ ≫ x := by
    rw [Category.assoc, hz, ← Category.assoc, ← specMap_comp_eq₄, hχ, specMap_comp_eq₄, Category.assoc]
  obtain ⟨O', K', _, _, _, _, _, _, φO, hlO, χ, x', hcomm, hx'⟩ :=
    core_hens hG hO c a b hab hq T₁ L₁ _ _ _ hx₁ hza
  have := hl₁
  refine ⟨O', K', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, φO.comp φ₁,
    inferInstance, χ.comp χ₁, x', ?_, ?_⟩
  · rw [RingHom.comp_assoc, hχ, ← RingHom.comp_assoc, hcomm, RingHom.comp_assoc]
  · rw [hx', specMap_comp_eq₄]; simp only [Category.assoc]
end HeckeCorrValuativeLift

theorem heckeCorrLegsProper_of_goodIso (hG : GoodIso) (hO : ObjAt) : HeckeCorrLegsProper := by
  intro c w j J
  haveI := c.S.cl
  haveI := _root_.UnitaryShimuraModels.ShimuraModelExistence.of_qproj c.S.π c.S.qp
  haveI := _root_.UnitaryShimuraModels.ShimuraModelExistence.locallyOfFiniteType_of_qProj c.S.π c.S.qp
  haveI : IsProper c.fb := EtaleCohomologyTheory.IsProj.isProper c.proj
  haveI : IsSeparated c.S.f := c.jf ▸ inferInstance
  haveI : LocallyOfFiniteType c.S.f := inferInstanceAs (LocallyOfFiniteType (c.S.c ≫ c.S.π))
  haveI : QuasiCompact c.S.f := inferInstanceAs (QuasiCompact (c.S.c ≫ c.S.π))
  have hl : 0 < c.L.l ^ (2 * 1) := pow_pos c.L.prime.pos _
  have hf : IsFinite (pullback.lift J.c₂ J.c₁ J.ov.symm) := by
    have e : pullback.lift J.c₂ J.c₁ J.ov.symm = pullback.lift J.c₁ J.c₂ J.ov ≫ (pullbackSymmetry c.S.f c.S.f).hom := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullbackSymmetry_hom_comp_fst]
        exact (pullback.lift_fst _ _ _).trans (pullback.lift_snd _ _ _).symm
      · rw [Category.assoc, pullbackSymmetry_hom_comp_snd]
        exact (pullback.lift_snd _ _ _).trans (pullback.lift_fst _ _ _).symm
    rw [e]
    haveI := J.fin
    infer_instance
  constructor
  · refine propCrit c.O₀ c.S.X c.S.X c.Xb J.C c.S.f c.S.f c.fb c.j J.c₁ J.c₂ J.ov.symm c.jf hf (J.ov ▸ J.flat) ?_
    intro T L _ _ _ _ _ _ _ x z s hx _ hz
    refine HeckeCorrValuativeLift.core hG hO c J.c₁ J.c₂ J.ov (fun K _ s z u v hu hv => ?_) T L x z s hx hz
    obtain ⟨φ, hR⟩ := J.ex s z v u hv hu
    obtain ⟨f', hf'⟩ := (J.atPlace₃ hR).1.qi
    exact ⟨f', φ, _, hl, (_root_.UnitaryShimuraModels.isogOf_holds K _ v.X u.X φ f' _ hl hf').2⟩
  · refine propCrit c.O₀ c.S.X c.S.X c.Xb J.C c.S.f c.S.f c.fb c.j J.c₂ J.c₁ J.ov c.jf J.fin J.flat ?_
    intro T L _ _ _ _ _ _ _ x z s hx _ hz
    refine HeckeCorrValuativeLift.core hG hO c J.c₂ J.c₁ J.ov.symm (fun K _ s z u v hu hv => ?_) T L x z s hx hz
    obtain ⟨φ, hR⟩ := J.ex s z u v hu hv
    obtain ⟨f', hf'⟩ := (J.atPlace₃ hR).1.qi
    exact ⟨φ, f', _, hl, hf'⟩
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence.HeckeCorrLegLiftUnique
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom HasQuasiInverse)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG

section pts
variable {T : Type} [CommRing T] {g : ℕ} {A B C : AbS T g} {S : SmallScheme₄} {t : S ⟶ Sp T}

theorem pt_two (φ : Hom A B) (φ' : Hom A C) (θ : Hom B C) (h : Hom.comp θ φ = φ') (n : ℕ) (x : A.Pt t) (a : B.Pt t)
    (b : C.Pt t) (ha : Hom.app φ t x = n • a) (hb : Hom.app φ' t x = n • b) : Hom.app (n • θ) t a = n • b := by
  rw [Hom.app_nsmul, ← map_nsmul, ← ha, ← Hom.comp_app, h, hb]

theorem pt_one {U : AbS T g} (φ : Hom A U) (φ' : Hom B U) (ψ : Hom U A) (ψ' : Hom U B) (θ : Hom A B)
    (h : Hom.comp θ ψ = ψ') (N n : ℕ) (h₁ : Hom.comp ψ φ = N • Hom.id A) (h₂ : Hom.comp ψ' φ' = N • Hom.id B)
    (a : A.Pt t) (b : B.Pt t) (u : U.Pt t) (ha : Hom.app φ t a = n • u) (hb : Hom.app φ' t b = n • u) :
    Hom.app (N • θ) t a = N • b := by
  have e₁ : N • a = Hom.app ψ t (Hom.app φ t a) := by rw [← Hom.comp_app, h₁, Hom.app_nsmul_id]
  have e₂ : N • b = Hom.app ψ' t (Hom.app φ' t b) := by rw [← Hom.comp_app, h₂, Hom.app_nsmul_id]
  rw [Hom.app_nsmul, ← map_nsmul, e₁, e₂, ha, hb, ← Hom.comp_app, h]
end pts

section basic
variable {c : Cx} {T : Type} [CommRing T]

theorem lvl_two {u a b : NaiveModuliObject c.i T} {φ : Hom u.X a.X} {φ' : Hom u.X b.X} {θ : Hom a.X b.X} (h : Hom.comp θ φ = φ') (n : ℕ)
    (hφ : Lvl n u a φ) (hφ' : Lvl n u b φ') : Lvl n a b (n • θ) :=
  ⟨fun j => pt_two φ φ' θ h n _ _ _ (hφ.1 j) (hφ'.1 j), fun s => pt_two φ φ' θ h n _ _ _ (hφ.2 s) (hφ'.2 s)⟩

theorem lvl_one {u a b : NaiveModuliObject c.i T} {φ : Hom a.X u.X} {φ' : Hom b.X u.X} {ψ : Hom u.X a.X} {ψ' : Hom u.X b.X}
    {θ : Hom a.X b.X} (h : Hom.comp θ ψ = ψ') (N n : ℕ) (h₁ : Hom.comp ψ φ = N • Hom.id a.X)
    (h₂ : Hom.comp ψ' φ' = N • Hom.id b.X) (hφ : Lvl n a u φ) (hφ' : Lvl n b u φ') : Lvl N a b (N • θ) :=
  ⟨fun j => pt_one φ φ' ψ ψ' θ h N n h₁ h₂ _ _ _ (hφ.1 j) (hφ'.1 j),
    fun s => pt_one φ φ' ψ ψ' θ h N n h₁ h₂ _ _ _ (hφ.2 s) (hφ'.2 s)⟩

theorem objectBaseChange_refl [IsNoetherianRing T] (hO : ObjAt) {s : c.O₀ →+* T} {x : Sp T ⟶ c.S.X} {u : NaiveModuliObject c.i T} (A : c.IsObjectAtPoint s x u) :
    IsBaseChangeUpToLocallyTrivial (RingHom.id T) u u (𝟙 _) := by
  refine ((hO c).2.2.2.2.1 T s x x u u (Hom.id _) 0 A A (inferInstanceAs (IsIso (𝟙 u.X.A))) (fun b => ?_) ?_ ?_).2
  · rw [Hom.comp_id, Hom.id_comp]
  · intro S t x y
    simp
  · exact ⟨fun j => Hom.app_nsmul_id _ _ _, fun s => Hom.app_nsmul_id _ _ _⟩

theorem rep_tr {w : c.D.I} {j : ℕ} {J : HeckeCorrespondenceScheme c w j} [IsNoetherianRing T] {s : c.O₀ →+* T} {z : Sp T ⟶ J.C} {a b a' b' : NaiveModuliObject c.i T}
    {φ : Hom a.X b.X} {φ' : Hom a'.X b'.X} {ga : a'.X.A ⟶ a.X.A} {gb : b'.X.A ⟶ b.X.A} (h : J.Rep s z a b φ)
    (ha : IsBaseChangeUpToLocallyTrivial (RingHom.id T) a a' ga) (hb : IsBaseChangeUpToLocallyTrivial (RingHom.id T) b b' gb) (e : Hom.m φ' ≫ gb = ga ≫ Hom.m φ) :
    J.Rep s z a' b' φ' := by
  have h' := J.bc (RingHom.id T) a' b' φ' ga gb h ha hb e
  have e' : spm (RingHom.id T) = 𝟙 _ := by simp [spm]
  rwa [e', Category.id_comp, RingHom.id_comp] at h'

theorem isLinearQuasiInvertible_of_atW [IsNoetherianRing T] (hK : LocalIsogenyCalculus) {w : c.D.I} {X Y : AbelianSchemeWithAction c.D.O T c.D.g} {cX : _root_.UnitaryShimuraModels.Cl.Pic X.X.A}
    {cY : _root_.UnitaryShimuraModels.Cl.Pic Y.X.A} {r : ℕ} {f : Hom X.X Y.X} (h : c.L.AtW w r cX cY f) : IsLinearQuasiInvertible f :=
  ((hK.atPlace₃ _ _ c.L _ T w X Y Y cX cY cY).2 r f h).1
end basic

variable {c : Cx} {w : c.D.I} {j : ℕ} (J : HeckeCorrespondenceScheme c w j) {T : Type} [CommRing T] [IsNoetherianRing T] {s : c.O₀ →+* T}
  {I : Ideal T}

theorem red_obj (oa : ObjAt) (I : Ideal T) {x : Sp T ⟶ c.S.X} {u : NaiveModuliObject c.i T} (h : c.IsObjectAtPoint s x u) :
    ∃ (v : NaiveModuliObject c.i (T ⧸ I)) (g : v.X.A ⟶ u.X.A), IsBaseChangeUpToLocallyTrivial (Ideal.Quotient.mk I) u v g ∧
      c.IsObjectAtPoint ((Ideal.Quotient.mk I).comp s) (spm (Ideal.Quotient.mk I) ≫ x) v := by
  have hf : (spm (Ideal.Quotient.mk I) ≫ x) ≫ c.S.f = spm ((Ideal.Quotient.mk I).comp s) := by
    rw [Category.assoc, (oa c).2.1 T s x u h, ← AbS.specMap_comp₂₈]
  obtain ⟨v, hv⟩ := (oa c).1 _ _ _ hf
  obtain ⟨g, hg⟩ := ((oa c).2.2.1 T _ s _ x u v h).1 hv
  exact ⟨v, g, hg, hv⟩

theorem same_hom {y y' : Sp T ⟶ J.C} {a b a' b' : NaiveModuliObject c.i T} {φ : Hom a.X b.X} {φ' : Hom a'.X b'.X}
    (R : J.Rep s y a b φ) (R' : J.Rep s y' a' b' φ') (hm : spm (Ideal.Quotient.mk I) ≫ y = spm (Ideal.Quotient.mk I) ≫ y')
    {v v' : NaiveModuliObject c.i (T ⧸ I)} {g : v.X.A ⟶ a.X.A} {g₂ : v.X.A ⟶ a'.X.A} {h : v'.X.A ⟶ b.X.A} {h₂ : v'.X.A ⟶ b'.X.A}
    (ng : IsBaseChangeUpToLocallyTrivial (Ideal.Quotient.mk I) a v g) (ng₂ : IsBaseChangeUpToLocallyTrivial (Ideal.Quotient.mk I) a' v g₂)
    (nh : IsBaseChangeUpToLocallyTrivial (Ideal.Quotient.mk I) b v' h) (nh₂ : IsBaseChangeUpToLocallyTrivial (Ideal.Quotient.mk I) b' v' h₂) :
    ∃ φ₀ : Hom v.X v'.X, Hom.m φ₀ ≫ h = g ≫ Hom.m φ ∧ Hom.m φ₀ ≫ h₂ = g₂ ≫ Hom.m φ' ∧
      J.Rep ((Ideal.Quotient.mk I).comp s) (spm (Ideal.Quotient.mk I) ≫ y) v v' φ₀ := by
  obtain ⟨φ₀, e⟩ := _root_.UnitaryShimuraModels.IntegralPointsContraction.exists_hom_baseChange₂ ng.1 nh.1 φ
  obtain ⟨φ₁, e'⟩ := _root_.UnitaryShimuraModels.IntegralPointsContraction.exists_hom_baseChange₂ ng₂.1 nh₂.1 φ'
  have R₀ := J.bc (Ideal.Quotient.mk I) v v' φ₀ g h R ng nh e
  have R₁ := J.bc (Ideal.Quotient.mk I) v v' φ₁ g₂ h₂ R' ng₂ nh₂ e'
  obtain rfl := (J.eq_iff R₀ R₁).1 hm
  exact ⟨φ₀, e, e', R₀⟩

theorem unit_pow (hl : IsUnit (c.L.l : T)) : IsUnit ((c.L.l ^ (2 * 1) : ℕ) : T) := by
  rw [Nat.cast_pow]
  exact hl.pow _

theorem l_pos : 0 < c.L.l ^ (2 * 1) := pow_pos c.L.prime.pos _

theorem leg_two (oa : ObjAt) (kt : LocalIsogenyCalculus) (hI : I * I = ⊥) (hl : IsUnit (c.L.l : T)) {y y' : Sp T ⟶ J.C}
    (hf : (y ≫ J.c₂) ≫ c.S.f = spm s) (h2 : y ≫ J.c₂ = y' ≫ J.c₂)
    (hm : spm (Ideal.Quotient.mk I) ≫ y = spm (Ideal.Quotient.mk I) ≫ y') : y = y' := by
  have f₁ : (y ≫ J.c₁) ≫ c.S.f = spm s := by rw [Category.assoc, J.ov, ← Category.assoc]; exact hf
  have f₂ : (y' ≫ J.c₁) ≫ c.S.f = spm s := by rw [Category.assoc, J.ov, ← Category.assoc, ← h2]; exact hf
  obtain ⟨a, ha⟩ := (oa c).1 T s _ hf
  obtain ⟨b, hb⟩ := (oa c).1 T s _ f₁
  obtain ⟨b', hb'⟩ := (oa c).1 T s _ f₂
  obtain ⟨φ, R⟩ := J.ex s y a b ha hb
  obtain ⟨φ', R'⟩ := J.ex s y' a b' (h2 ▸ ha) hb'
  obtain ⟨v, g, ng, -⟩ := red_obj oa I ha
  obtain ⟨v', h, nh, av⟩ := red_obj oa I hb
  obtain ⟨h₂, nh₂⟩ := ((oa c).2.2.1 T _ s _ _ b' v' hb').1 (by
    rw [← Category.assoc, ← hm, Category.assoc]; exact av)
  obtain ⟨φ₀, e₁, e₂, -⟩ := same_hom J R R' hm ng ng nh nh₂
  obtain ⟨A, Lv₁, -⟩ := J.atPlace₃ R
  obtain ⟨A', Lv₂, -⟩ := J.atPlace₃ R'
  obtain ⟨ψ, hψ⟩ := A.qi
  obtain ⟨ψ', hψ'⟩ := A'.qi
  have eq := SpecializationFactorization.eqv_mod kt.dv c.L w hI ng.1 nh.1 nh₂.1 e₁ e₂ (M := c.L.l ^ (2 * 1)) l_pos (unit_pow hl)
    (isLinearQuasiInvertible_of_atW kt A) (isLinearQuasiInvertible_of_atW kt A') ψ hψ ψ' hψ'
  have Pb := ((oa c).2.2.2.1 T s _ b hb).2.2
  have Pb' := ((oa c).2.2.2.1 T s _ b' hb').2.2
  obtain ⟨θ, iθ, lθ, mθ, cθ⟩ := (kt.fw _ _ c.L _ T w 1 c.i.t (toAbelianSchemeWithAction a) (toAbelianSchemeWithAction b) (toAbelianSchemeWithAction b') (pcl a) (pcl b) (pcl b') φ φ' c.ht
    Pb Pb').2 A A' (Or.inl eq)
  have lv := lvl_two cθ c.L.l Lv₁ Lv₂
  obtain ⟨-, nθ⟩ := (oa c).2.2.2.2.1 T s _ _ b b' θ 1 hb hb' iθ lθ mθ (by rwa [pow_one])
  have R'' : J.Rep s y' a b φ := rep_tr R' (objectBaseChange_refl oa (h2 ▸ ha)) nθ (by rw [Category.id_comp, ← cθ]; rfl)
  exact (J.eq_iff R R'').2 rfl

theorem leg_one (oa : ObjAt) (kt : LocalIsogenyCalculus) (hI : I * I = ⊥) (hl : IsUnit (c.L.l : T)) {y y' : Sp T ⟶ J.C}
    (hf : (y ≫ J.c₁) ≫ c.S.f = spm s) (h1 : y ≫ J.c₁ = y' ≫ J.c₁)
    (hm : spm (Ideal.Quotient.mk I) ≫ y = spm (Ideal.Quotient.mk I) ≫ y') : y = y' := by
  have f₁ : (y ≫ J.c₂) ≫ c.S.f = spm s := by rw [Category.assoc, ← J.ov, ← Category.assoc]; exact hf
  have f₂ : (y' ≫ J.c₂) ≫ c.S.f = spm s := by rw [Category.assoc, ← J.ov, ← Category.assoc, ← h1]; exact hf
  obtain ⟨a, ha⟩ := (oa c).1 T s _ f₁
  obtain ⟨a', ha'⟩ := (oa c).1 T s _ f₂
  obtain ⟨b, hb⟩ := (oa c).1 T s _ hf
  obtain ⟨φ, R⟩ := J.ex s y a b ha hb
  obtain ⟨φ', R'⟩ := J.ex s y' a' b ha' (h1 ▸ hb)
  obtain ⟨v, g, ng, av⟩ := red_obj oa I ha
  obtain ⟨v', h, nh, -⟩ := red_obj oa I hb
  obtain ⟨g₂, ng₂⟩ := ((oa c).2.2.1 T _ s _ _ a' v ha').1 (by
    rw [← Category.assoc, ← hm, Category.assoc]; exact av)
  obtain ⟨φ₀, e₁, e₂, R₀⟩ := same_hom J R R' hm ng ng₂ nh nh
  obtain ⟨A, Lv₁, -⟩ := J.atPlace₃ R
  obtain ⟨A', Lv₂, -⟩ := J.atPlace₃ R'
  obtain ⟨A₀, -, -⟩ := J.atPlace₃ R₀
  obtain ⟨ψ, hψ⟩ := A.qi
  obtain ⟨ψ', hψ'⟩ := A'.qi
  have d₄ := (kt.dv _ _ c.L c.D.g T).2.2.2.1
  obtain ⟨qψ, kψ⟩ := d₄ (toAbelianSchemeWithAction a) (toAbelianSchemeWithAction b) φ ψ _ l_pos (isLinearQuasiInvertible_of_atW kt A).1 hψ
  obtain ⟨qψ', kψ'⟩ := d₄ (toAbelianSchemeWithAction a') (toAbelianSchemeWithAction b) φ' ψ' _ l_pos (isLinearQuasiInvertible_of_atW kt A').1 hψ'
  obtain ⟨ψ₀, i₁⟩ := _root_.UnitaryShimuraModels.IntegralPointsContraction.exists_hom_baseChange₂ nh.1 ng.1 ψ
  obtain ⟨ψ₁, i₂⟩ := _root_.UnitaryShimuraModels.IntegralPointsContraction.exists_hom_baseChange₂ nh.1 ng₂.1 ψ'
  have c₁ : Hom.comp ψ₀ φ₀ = c.L.l ^ (2 * 1) • Hom.id v.X := _root_.UnitaryShimuraModels.IntegralPointsContraction.hom_ext_of_baseChange₂ ng.1 (by
    rw [Hom.comp_m, Category.assoc, i₁, ← Category.assoc, e₁, Category.assoc, ← Hom.comp_m, hψ,
      _root_.UnitaryShimuraModels.IntegralPointsContraction.baseChange_nsmul_id_comm ng.1])
  have c₂ : Hom.comp ψ₁ φ₀ = c.L.l ^ (2 * 1) • Hom.id v.X := _root_.UnitaryShimuraModels.IntegralPointsContraction.hom_ext_of_baseChange₂ ng₂.1 (by
    rw [Hom.comp_m, Category.assoc, i₂, ← Category.assoc, e₂, Category.assoc, ← Hom.comp_m, hψ',
      _root_.UnitaryShimuraModels.IntegralPointsContraction.baseChange_nsmul_id_comm ng₂.1])
  obtain rfl : ψ₀ = ψ₁ := (((kt.dv _ _ c.L _ _).2.2.2.2.1 (toAbelianSchemeWithAction v) (toAbelianSchemeWithAction v') (toAbelianSchemeWithAction v) φ₀ ψ₀ ψ₁ (isLinearQuasiInvertible_of_atW kt A₀)).1
    (c₁.trans c₂.symm))
  have eq := SpecializationFactorization.eqv_mod kt.dv c.L w hI nh.1 ng.1 ng₂.1 i₁ i₂ (M := c.L.l ^ (2 * 1)) l_pos (unit_pow hl)
    qψ qψ' φ kψ φ' kψ'
  have B := ((kt.atPlace₃ _ _ c.L _ T w (toAbelianSchemeWithAction a) (toAbelianSchemeWithAction b) (toAbelianSchemeWithAction b) (pcl a) (pcl b) (pcl b)).2 1 φ A).2.2.2.2.2.1 ψ hψ
  have B' := ((kt.atPlace₃ _ _ c.L _ T w (toAbelianSchemeWithAction a') (toAbelianSchemeWithAction b) (toAbelianSchemeWithAction b) (pcl a') (pcl b) (pcl b)).2 1 φ' A').2.2.2.2.2.1 ψ' hψ'
  have Pa := ((oa c).2.2.2.1 T s _ a ha).2.2
  have Pa' := ((oa c).2.2.2.1 T s _ a' ha').2.2
  obtain ⟨θ, iθ, lθ, mθ, cθ⟩ := (kt.fw _ _ c.L _ T w 1 c.i.t (toAbelianSchemeWithAction b) (toAbelianSchemeWithAction a) (toAbelianSchemeWithAction a') (pcl b) (pcl a) (pcl a') ψ ψ' c.ht
    Pa Pa').2 B B' (Or.inl eq)
  have lv := lvl_one cθ (c.L.l ^ (2 * 1)) c.L.l hψ hψ' Lv₁ Lv₂
  obtain ⟨-, nθ⟩ := (oa c).2.2.2.2.1 T s _ _ a a' θ (2 * 1) ha ha' iθ lθ mθ lv
  have cc : Hom.comp φ' θ = φ := ((kt.dv _ _ c.L _ T).2.2.2.2.1 (toAbelianSchemeWithAction b) (toAbelianSchemeWithAction a) (toAbelianSchemeWithAction b) ψ (Hom.comp φ' θ) φ qψ).1 (by
    rw [Hom.comp_assoc, cθ, kψ', kψ])
  have R'' : J.Rep s y' a b φ := rep_tr R' nθ (objectBaseChange_refl oa hb) (by
    rw [Category.comp_id, ← cc]; rfl)
  exact (J.eq_iff R R'').2 rfl
end IwahoriModel.IsogenyCorrespondence.HeckeCorrLegLiftUnique
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
open _root_.MiddleDegreeVanishing.HeckeCorrespondence (etCount)
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom HasQuasiInverse)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG
namespace TopCorrLegsMono

section pts
variable {T : Type} [CommRing T] {g : ℕ} {A B C : AbS T g} {S : SmallScheme₄} {t : S ⟶ Sp T}

theorem pt_two (φ : Hom A B) (φ' : Hom A C) (θ : Hom B C) (h : Hom.comp θ φ = φ') (n : ℕ) (x : A.Pt t) (a : B.Pt t)
    (b : C.Pt t) (ha : Hom.app φ t x = n • a) (hb : Hom.app φ' t x = n • b) : Hom.app (n • θ) t a = n • b := by
  rw [Hom.app_nsmul, ← map_nsmul, ← ha, ← Hom.comp_app, h, hb]

theorem pt_one {U : AbS T g} (φ : Hom A U) (φ' : Hom B U) (ψ : Hom U A) (ψ' : Hom U B) (θ : Hom A B)
    (h : Hom.comp θ ψ = ψ') (N n : ℕ) (h₁ : Hom.comp ψ φ = N • Hom.id A) (h₂ : Hom.comp ψ' φ' = N • Hom.id B)
    (a : A.Pt t) (b : B.Pt t) (u : U.Pt t) (ha : Hom.app φ t a = n • u) (hb : Hom.app φ' t b = n • u) :
    Hom.app (N • θ) t a = N • b := by
  have e₁ : N • a = Hom.app ψ t (Hom.app φ t a) := by rw [← Hom.comp_app, h₁, Hom.app_nsmul_id]
  have e₂ : N • b = Hom.app ψ' t (Hom.app φ' t b) := by rw [← Hom.comp_app, h₂, Hom.app_nsmul_id]
  rw [Hom.app_nsmul, ← map_nsmul, e₁, e₂, ha, hb, ← Hom.comp_app, h]

end pts

theorem exists_ring {T R : Type} [CommRing T] [CommRing R] (m : Sp T ⟶ Sp R) : ∃ s : R →+* T, spm s = m :=
  ⟨(Spec.preimage m).hom, Spec.map_preimage m⟩

variable {c : Cx} {T : Type} [CommRing T]

theorem lvl_two {u a b : NaiveModuliObject c.i T} {φ : Hom u.X a.X} {φ' : Hom u.X b.X} {θ : Hom a.X b.X} (h : Hom.comp θ φ = φ') (n : ℕ)
    (hφ : Lvl n u a φ) (hφ' : Lvl n u b φ') : Lvl n a b (n • θ) :=
  ⟨fun j => pt_two φ φ' θ h n _ _ _ (hφ.1 j) (hφ'.1 j), fun s => pt_two φ φ' θ h n _ _ _ (hφ.2 s) (hφ'.2 s)⟩

theorem lvl_one {u a b : NaiveModuliObject c.i T} {φ : Hom a.X u.X} {φ' : Hom b.X u.X} {ψ : Hom u.X a.X} {ψ' : Hom u.X b.X}
    {θ : Hom a.X b.X} (h : Hom.comp θ ψ = ψ') (N n : ℕ) (h₁ : Hom.comp ψ φ = N • Hom.id a.X)
    (h₂ : Hom.comp ψ' φ' = N • Hom.id b.X) (hφ : Lvl n a u φ) (hφ' : Lvl n b u φ') : Lvl N a b (N • θ) :=
  ⟨fun j => pt_one φ φ' ψ ψ' θ h N n h₁ h₂ _ _ _ (hφ.1 j) (hφ'.1 j),
    fun s => pt_one φ φ' ψ ψ' θ h N n h₁ h₂ _ _ _ (hφ.2 s) (hφ'.2 s)⟩

theorem objectBaseChange_id [IsNoetherianRing T] (hO : ObjAt) {s : c.O₀ →+* T} {x : Sp T ⟶ c.S.X} {u : NaiveModuliObject c.i T} (A : c.IsObjectAtPoint s x u) :
    IsBaseChangeUpToLocallyTrivial (RingHom.id T) u u (𝟙 _) := by
  refine ((hO c).2.2.2.2.1 T s x x u u (Hom.id _) 0 A A (inferInstanceAs (IsIso (𝟙 u.X.A))) (fun b => ?_) ?_ ?_).2
  · rw [Hom.comp_id, Hom.id_comp]
  · intro S t x y
    simp
  · exact ⟨fun j => Hom.app_nsmul_id _ _ _, fun s => Hom.app_nsmul_id _ _ _⟩

theorem rep_tr {w : c.D.I} {j : ℕ} {J : HeckeCorrespondenceScheme c w j} [IsNoetherianRing T] {s : c.O₀ →+* T} {z : Sp T ⟶ J.C} {a b a' b' : NaiveModuliObject c.i T}
    {φ : Hom a.X b.X} {φ' : Hom a'.X b'.X} {ga : a'.X.A ⟶ a.X.A} {gb : b'.X.A ⟶ b.X.A} (h : J.Rep s z a b φ)
    (ha : IsBaseChangeUpToLocallyTrivial (RingHom.id T) a a' ga) (hb : IsBaseChangeUpToLocallyTrivial (RingHom.id T) b b' gb) (e : Hom.m φ' ≫ gb = ga ≫ Hom.m φ) :
    J.Rep s z a' b' φ' := by
  have h' := J.bc (RingHom.id T) a' b' φ' ga gb h ha hb e
  have e' : spm (RingHom.id T) = 𝟙 _ := by simp [spm]
  rwa [e', Category.id_comp, RingHom.id_comp] at h'

theorem isLinearQuasiInvertible_id (X : AbelianSchemeWithAction c.D.O T c.D.g) : IsLinearQuasiInvertible (Hom.id X.X) :=
  ⟨fun b => by rw [Hom.comp_id, Hom.id_comp], Hom.id X.X, 1, one_pos, by rw [Hom.comp_id, one_smul]⟩

theorem isUnitAtPlace_one (hK : LocalIsogenyCalculus) (w : c.D.I) (T : Type) [CommRing T] [IsNoetherianRing T] : c.L.IsUnitAtPlace w 1 :=
  ((hK.dv _ _ c.L c.D.g T).1 w).1

theorem pol_at [IsNoetherianRing T] (hO : ObjAt) {s : c.O₀ →+* T} {x : Sp T ⟶ c.S.X} {u : NaiveModuliObject c.i T} (A : c.IsObjectAtPoint s x u) :
    IsPol (toAbelianSchemeWithAction u) (pcl u) c.i.t :=
  ((hO c).2.2.2.1 T s x u A).2.2

section kit
variable [IsNoetherianRing T] (hK : LocalIsogenyCalculus) {w : c.D.I}
include hK

theorem linearQuasiInvertible_of_atPlace {X Y : AbelianSchemeWithAction c.D.O T c.D.g} {cX : _root_.UnitaryShimuraModels.Cl.Pic X.X.A} {cY : _root_.UnitaryShimuraModels.Cl.Pic Y.X.A} {r : ℕ}
    {f : Hom X.X Y.X} (h : c.L.AtW w r cX cY f) : IsLinearQuasiInvertible f :=
  ((hK.atPlace₃ _ _ c.L c.D.g T w X Y Y cX cY cY).2 r f h).1

theorem dvdAt_trans_of_quasiInvertible {X Y₁ Y₂ Y₃ : AbelianSchemeWithAction c.D.O T c.D.g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} {f₃ : Hom X.X Y₃.X}
    (h₁ : IsLinearQuasiInvertible f₁) (h₂ : IsLinearQuasiInvertible f₂) (h₃ : IsOrderLinearHom X.i Y₃.i f₃) (a : c.L.DividesAtPlace w f₁ f₂) (b : c.L.DividesAtPlace w f₂ f₃) : c.L.DividesAtPlace w f₁ f₃ := by
  have H := (hK.dv _ _ c.L c.D.g T).2.2.2.2.2 w
  exact (H X Y₁ Y₃ f₁ f₃ h₁ h₃).1.2 fun A _ _ x hx =>
    (H X Y₂ Y₃ f₂ f₃ h₂ h₃).1.1 b A x ((H X Y₁ Y₂ f₁ f₂ h₁ h₂.1).1.1 a A x hx)

theorem dvdAt_of_comp_eq {X Y₁ Y₂ : AbelianSchemeWithAction c.D.O T c.D.g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (ρ : Hom Y₁.X Y₂.X)
    (h : Hom.comp ρ f₁ = f₂) : c.L.DividesAtPlace w f₁ f₂ :=
  ⟨1, ρ, isUnitAtPlace_one hK w T, by rw [map_one, ← h]; exact Hom.comp_id _⟩

theorem eqv_zero {X Y₁ Y₂ : AbelianSchemeWithAction c.D.O T c.D.g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (h₁ : IsLinearQuasiInvertible f₁) (h₂ : IsLinearQuasiInvertible f₂)
    (a : c.L.DividesAtPlace w f₁ (Hom.id X.X)) (b : c.L.DividesAtPlace w f₂ (Hom.id X.X)) : c.L.Eqv w f₁ f₂ :=
  ⟨dvdAt_trans_of_quasiInvertible hK h₁ (isLinearQuasiInvertible_id X) h₂.1 a (dvdAt_of_comp_eq (Y₁ := X) hK f₂ (Hom.comp_id _)),
    dvdAt_trans_of_quasiInvertible hK h₂ (isLinearQuasiInvertible_id X) h₁.1 b (dvdAt_of_comp_eq (Y₁ := X) hK f₁ (Hom.comp_id _))⟩

theorem isLinearQuasiInvertible_mul₂ (w : c.D.I) (X : AbelianSchemeWithAction c.D.O T c.D.g) (cX : _root_.UnitaryShimuraModels.Cl.Pic X.X.A) (r : ℕ) : IsLinearQuasiInvertible (c.L.mul X r) :=
  linearQuasiInvertible_of_atPlace hK ((hK.atPlace₃ _ _ c.L c.D.g T w X X X cX cX cX).1 r)

theorem dvdAt_id_of_typ [IsLocalRing T] {X Y : AbelianSchemeWithAction c.D.O T c.D.g} {cX : _root_.UnitaryShimuraModels.Cl.Pic X.X.A} {cY : _root_.UnitaryShimuraModels.Cl.Pic Y.X.A}
    {f : Hom X.X Y.X} (ty : c.L.IsIsogenyOfHeckeType w (2 * Rank.r) cX cY f) : c.L.DividesAtPlace w f (Hom.id X.X) :=
  ((hK.dg _ _ c.L c.D.g T w X Y Y f (linearQuasiInvertible_of_atPlace hK ty.toAtW)).2.2.2.2.1).1 (by simpa using ty.dg)
variable (hH : Height)
include hH

theorem degreeAt_mul_two₂ [IsLocalRing T] (X : AbelianSchemeWithAction c.D.O T c.D.g) (cX : _root_.UnitaryShimuraModels.Cl.Pic X.X.A) :
    c.L.HasKernelDegreeAtPlace w (c.L.mul X 2) (2 * Rank.r + 2 * Rank.r) := by
  have h₁ : c.L.HasKernelDegreeAtPlace w (c.L.mul X 1) (2 * Rank.r) := hH _ _ c.L c.D.g T w X c.D.g_pos c.D.rk
  have q := isLinearQuasiInvertible_mul₂ hK w X cX 1
  have h := (hK.dg _ _ c.L c.D.g T w X X X (c.L.mul X 1) q).2.2.1 (c.L.mul X 1) _ _ q h₁ h₁
  have e : Hom.comp (c.L.mul X 1) (c.L.mul X 1) = c.L.mul X 2 := by
    rw [SplitPlaceIdempotents.mul, SplitPlaceIdempotents.mul, Hom.comp_nsmul, Hom.nsmul_comp, Hom.id_comp, smul_smul, pow_two, pow_one]
  rwa [e] at h
theorem quasi [IsLocalRing T] {X Y : AbelianSchemeWithAction c.D.O T c.D.g} {cX : _root_.UnitaryShimuraModels.Cl.Pic X.X.A} {cY : _root_.UnitaryShimuraModels.Cl.Pic Y.X.A}
    {f : Hom X.X Y.X} (ty : c.L.IsIsogenyOfHeckeType w (2 * Rank.r) cX cY f) : ∃ ψ : Hom Y.X X.X, Hom.comp ψ f = c.L.mul X 2 ∧
      Hom.comp f ψ = c.L.mul Y 2 ∧ c.L.AtW w 1 cY cX ψ ∧ c.L.Eqv w ψ (c.L.mul Y 2) := by
  obtain ⟨ψ, hψ⟩ := ty.qi
  have hq := linearQuasiInvertible_of_atPlace hK ty.toAtW
  have ha := ((hK.atPlace₃ _ _ c.L c.D.g T w X Y X cX cY cX).2 1 f ty.toAtW).2.2.2.2.2.1 ψ hψ
  have hq' := linearQuasiInvertible_of_atPlace hK ha
  have hc := ((hK.dv _ _ c.L c.D.g T).2.2.2.1 X Y f ψ (c.L.l ^ (2 * 1)) (pow_pos c.L.prime.pos _) hq.1 hψ).2
  refine ⟨ψ, hψ, hc, ha, ?_⟩
  have dv : c.L.DividesAtPlace w ψ (c.L.mul Y 2) := dvdAt_of_comp_eq hK f hc
  obtain ⟨d, hd⟩ := (hK.dg _ _ c.L c.D.g T w Y X X ψ hq').1
  have h0 : c.L.HasKernelDegreeAtPlace w f 0 := by simpa using ty.dg
  have hs := (hK.dg _ _ c.L c.D.g T w X Y X f hq).2.2.1 ψ 0 d hq' h0 hd
  rw [hψ] at hs
  have e8 := (hK.dg _ _ c.L c.D.g T w X X X (c.L.mul X 2) (isLinearQuasiInvertible_mul₂ hK w X cX 2)).2.1 _ _ hs (degreeAt_mul_two₂ hK hH X cX)
  have e8' : d = 2 * Rank.r + 2 * Rank.r := by omega
  subst e8'
  exact ⟨dv, ((hK.dg _ _ c.L c.D.g T w Y X Y ψ hq').2.2.2.1 _ _ _ (isLinearQuasiInvertible_mul₂ hK w Y cY 2) hd
    (degreeAt_mul_two₂ hK hH Y cY) dv).2 rfl⟩
variable (hO : ObjAt) {j : ℕ} [IsLocalRing T]
include hO

omit hH in
theorem leg_two {J : HeckeCorrespondenceScheme c w (2 * Rank.r)} {s : c.O₀ →+* T} {z z' : Sp T ⟶ J.C} {u a b : NaiveModuliObject c.i T} {φ : Hom u.X a.X} {φ' : Hom u.X b.X}
    (h : J.Rep s z u a φ) (h' : J.Rep s z' u b φ') : z = z' := by
  have A := J.at₂ h
  have B := J.at₁ h
  have B' := J.at₁ h'
  obtain ⟨ty, lv⟩ := J.typ h
  obtain ⟨ty', lv'⟩ := J.typ h'
  have q := linearQuasiInvertible_of_atPlace hK ty.toAtW
  have q' := linearQuasiInvertible_of_atPlace hK ty'.toAtW
  obtain ⟨θ, ti, tl, tm, tc⟩ := (hK.fw _ _ c.L c.D.g T w 1 c.i.t (toAbelianSchemeWithAction u) (toAbelianSchemeWithAction a) (toAbelianSchemeWithAction b) (pcl u) (pcl a) (pcl b) φ φ' c.ht
    (pol_at hO B) (pol_at hO B')).2 ty.toAtW ty'.toAtW
      (Or.inl (eqv_zero hK q q' (dvdAt_id_of_typ hK ty) (dvdAt_id_of_typ hK ty')))
  have lvv := lvl_two tc (c.L.l ^ 1) (by rwa [pow_one]) (by rwa [pow_one])
  obtain ⟨-, nb⟩ := (hO c).2.2.2.2.1 T s _ _ a b θ 1 B B' ti tl tm lvv
  exact (J.eq_iff h (rep_tr h' (objectBaseChange_id hO A) nb (by rw [Category.id_comp, ← tc]; rfl))).2 rfl

theorem leg_one {J : HeckeCorrespondenceScheme c w (2 * Rank.r)} {s : c.O₀ →+* T} {z z' : Sp T ⟶ J.C} {u a b : NaiveModuliObject c.i T} {φ : Hom a.X u.X} {φ' : Hom b.X u.X}
    (h : J.Rep s z a u φ) (h' : J.Rep s z' b u φ') : z = z' := by
  have A := J.at₁ h
  have B := J.at₂ h
  have B' := J.at₂ h'
  obtain ⟨ty, lv⟩ := J.typ h
  obtain ⟨ty', lv'⟩ := J.typ h'
  obtain ⟨ψ, e₁, e₂, ha, hv⟩ := quasi hK hH ty
  obtain ⟨ψ', e₁', e₂', ha', hv'⟩ := quasi hK hH ty'
  have q := linearQuasiInvertible_of_atPlace hK ha
  have q' := linearQuasiInvertible_of_atPlace hK ha'
  have qm := isLinearQuasiInvertible_mul₂ hK w (toAbelianSchemeWithAction u) (pcl u) 2
  obtain ⟨θ, ti, tl, tm, tc⟩ := (hK.fw _ _ c.L c.D.g T w 1 c.i.t (toAbelianSchemeWithAction u) (toAbelianSchemeWithAction a) (toAbelianSchemeWithAction b) (pcl u) (pcl a) (pcl b) ψ ψ' c.ht
    (pol_at hO B) (pol_at hO B')).2 ha ha'
      (Or.inl ⟨dvdAt_trans_of_quasiInvertible hK q qm q'.1 hv.1 hv'.2, dvdAt_trans_of_quasiInvertible hK q' qm q.1 hv'.1 hv.2⟩)
  have lvv := lvl_one tc (c.L.l ^ 2) c.L.l e₁ e₁' lv lv'
  obtain ⟨-, nb⟩ := (hO c).2.2.2.2.1 T s _ _ a b θ 2 B B' ti tl tm lvv
  have ec : Hom.comp φ' θ = φ := ((hK.dv _ _ c.L c.D.g T).2.2.2.2.1 (toAbelianSchemeWithAction u) (toAbelianSchemeWithAction a) (toAbelianSchemeWithAction u) ψ _ _ q).1 (by
    rw [Hom.comp_assoc, tc]; exact e₂'.trans e₂.symm)
  exact (J.eq_iff h (rep_tr h' nb (objectBaseChange_id hO A) (by rw [Category.comp_id, ← ec]; rfl))).2 rfl

end kit

theorem mono_legs (hK : LocalIsogenyCalculus) (hH : Height) (hO : ObjAt) (hc : HeckeCorrLegsProper) {w : c.D.I} (J : HeckeCorrespondenceScheme c w (2 * Rank.r)) : Mono J.c₁ ∧ Mono J.c₂ := by
  obtain ⟨p₁, p₂⟩ := hc c w (2 * Rank.r) J
  have : Smooth c.S.f := SmoothOfRelativeDimension.smooth c.dm c.S.f
  have : IsLocallyNoetherian c.S.X := LocallyOfFiniteType.isLocallyNoetherian c.S.f
  refine ⟨etCount.1 _ _ J.c₁ fun T _ _ _ z z' e => ?_, etCount.1 _ _ J.c₂ fun T _ _ _ z z' e => ?_⟩
  · obtain ⟨s, hs⟩ := exists_ring ((z ≫ J.c₁) ≫ c.S.f)
    have a₂ : (z ≫ J.c₂) ≫ c.S.f = spm s := by rw [hs, Category.assoc, Category.assoc, J.ov]
    have b₂ : (z' ≫ J.c₂) ≫ c.S.f = spm s := by rw [hs, e, Category.assoc, Category.assoc, J.ov]
    obtain ⟨u, U⟩ := (hO c).1 T s _ hs.symm
    obtain ⟨a, A⟩ := (hO c).1 T s _ a₂
    obtain ⟨b, B⟩ := (hO c).1 T s _ b₂
    obtain ⟨φ, h⟩ := J.ex s z a u A U
    obtain ⟨φ', h'⟩ := J.ex s z' b u B (e ▸ U)
    exact leg_one hK hH hO h h'
  · obtain ⟨s, hs⟩ := exists_ring ((z ≫ J.c₂) ≫ c.S.f)
    have a₁ : (z ≫ J.c₁) ≫ c.S.f = spm s := by rw [hs, Category.assoc, Category.assoc, J.ov]
    have b₁ : (z' ≫ J.c₁) ≫ c.S.f = spm s := by rw [hs, e, Category.assoc, Category.assoc, J.ov]
    obtain ⟨u, U⟩ := (hO c).1 T s _ hs.symm
    obtain ⟨a, A⟩ := (hO c).1 T s _ a₁
    obtain ⟨b, B⟩ := (hO c).1 T s _ b₁
    obtain ⟨φ, h⟩ := J.ex s z u a U A
    obtain ⟨φ', h'⟩ := J.ex s z' u b (e ▸ U) B
    exact leg_two hK hO h h'
end TopCorrLegsMono
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG
namespace TopCorrIsoOfDense

theorem exists_central {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E} {l : ℕ} (h : DegOne v l) :
    ∃ δ : LocalGL₃ v, δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) (2 * Rank.r) := by
  have hv := h.2
  have h0 : (l : DefiniteUnitaryGroup.Ew E v) ≠ 0 := by
    intro e
    rw [e, map_zero] at hv
    exact WithZero.coe_ne_zero (Eq.symm hv)
  have hI : ∀ a b, Valued.v ((1 : LocalGL₃ v).val a b) ≤ 1 := fun a b => by
    by_cases e : a = b <;> simp [e]
  have hI' : ∀ a b, Valued.v ((1 : LocalGL₃ v)⁻¹.val a b) ≤ 1 := by simpa using hI
  refine ⟨Units.map (Matrix.scalar (Fin (2 * Rank.r))).toMonoidHom (Units.mk0 _ h0), 1, ⟨hI, hI'⟩, 1, ⟨hI, hI'⟩, _, hv, ?_⟩
  show Matrix.scalar (Fin (2 * Rank.r)) (l : DefiniteUnitaryGroup.Ew E v) = (1 : Matrix _ _ _) * Matrix.diagonal _ * 1
  rw [mul_one, one_mul, Matrix.scalar_apply]
  congr 1
  funext a
  exact (if_pos a.2).symm

theorem iso_of_dense {X C : SmallScheme₄} (a : C ⟶ X) [IsClosedImmersion a] [IsReduced X] (P : X → Prop)
    (hd : ∀ x, ∃ y, y ⤳ x ∧ P y) (h : ∀ y, P y → y ∈ Set.range a) : IsIso a := by
  have hs : Surjective a := ⟨fun x => by
    obtain ⟨y, hy, hP⟩ := hd x
    exact hy.mem_closed a.isClosedEmbedding.isClosed_range (h y hP)⟩
  exact isIso_of_isClosedImmersion_of_surjective a

theorem exists_geom {X : SmallScheme₄} {R : Type} [CommRing R] (f : X ⟶ Sp R) (y : X) (hy : (f.base y).asIdeal = ⊥) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (s : R →+* Ω) (x : Sp Ω ⟶ X), x ≫ f = spm s ∧ Function.Injective s ∧
      y ∈ Set.range x := by
  let κ := X.residueField y
  let Ω := AlgebraicClosure κ
  let x : Sp Ω ⟶ X := spm (algebraMap κ Ω) ≫ X.fromSpecResidueField y
  have hx : ∀ q, x q = y := fun q => by
    simp only [x, Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply _ _
  obtain ⟨s, hs⟩ := TopCorrLegsMono.exists_ring (x ≫ f)
  let q : ↥(Sp Ω) := closedPoint Ω
  refine ⟨Ω, inferInstance, inferInstance, s, x, hs.symm, ?_, ⟨q, hx _⟩⟩
  have h₁ : (x ≫ f) q = f y := by
    rw [Scheme.Hom.comp_apply]
    exact congrArg f (hx _)
  rw [← hs] at h₁
  have e : (spm s q).asIdeal = RingHom.ker s := by
    rw [RingHom.ker_eq_comap_bot, ← IsLocalRing.maximalIdeal_eq_bot (R := Ω)]
    rfl
  rw [RingHom.injective_iff_ker_eq_bot, ← e, h₁]
  exact hy

section
variable {c : Cx} {w : c.D.I} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

theorem eq_of_ofP {s : c.O₀ →+* Ω} (hs : IsUnit ((s.comp c.s₀) c.D.dis)) {p : InfiniteLevelPoint c.D (s.comp c.s₀)} {u : NaiveModuliObject c.i Ω}
    {x y : Sp Ω ⟶ c.S.X} (hp : IsImageAtLevel c.i p u) (A : c.IsObjectAtPoint s x u) (h : c.IsPointOfTowerPoint s p y) : y = x := by
  obtain ⟨u', L, A'⟩ := h
  have hi : u'.Iso u := ((Done.levelStructureCalculus_holds c.k c.D Ω (s.comp c.s₀) c.i hs).2.2 p p u' u L hp).2
    ⟨1, one_mem _, (Done.relCalc c.k c.D Ω (s.comp c.s₀)).1 p⟩
  have : Mono c.S.c := by have := c.S.cl; infer_instance
  rw [← cancel_mono c.S.c]
  exact A'.trans (((c.S.pt_iff s u' u).2 hi).trans A.symm)

theorem pt_in (hP : HeckeCorrGeometricPoints) (hO : ObjAt) (J : HeckeCorrespondenceScheme c w (2 * Rank.r)) {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}
    (lw : PELLocalDataAtPlace c.D c.L w v) (s : c.O₀ →+* Ω) (hi : Function.Injective s) (x : Sp Ω ⟶ c.S.X) (hx : x ≫ c.S.f = spm s) :
    (∃ z, z ≫ J.c₁ = x) ∧ ∃ z, z ≫ J.c₂ = x := by
  obtain ⟨u, A⟩ := (hO c).1 Ω s x hx
  have hu : IsUnit ((s.comp c.s₀) c.D.dis) := c.ok.2.2.map s
  have ad : u.Adm (s.comp c.s₀) := (c.S.adm s u hi).1 ⟨x, A⟩
  obtain ⟨p, hp⟩ := ((Done.levelStructureCalculus_holds c.k c.D Ω (s.comp c.s₀) c.i hu).1 u).1 ad
  obtain ⟨δ, hδ⟩ := exists_central lw.deg
  have H := hP c w (2 * Rank.r) J E v lw Ω s (by have := Rank.pos; omega) le_rfl hi δ hδ
  obtain ⟨p', r⟩ := Done.act c.k c.D Ω (s.comp c.s₀) p (lw.inc δ) hu
  obtain ⟨p'', r'⟩ := Done.act c.k c.D Ω (s.comp c.s₀) p (lw.inc δ)⁻¹ hu
  have r'' : Rel (lw.inc δ) p'' p := by
    have := (Done.relCalc c.k c.D Ω (s.comp c.s₀)).2.2.1 _ _ _ r'
    rwa [inv_inv] at this
  obtain ⟨z, hz, -⟩ := H.1 p p' r
  obtain ⟨z', hz', -⟩ := H.1 p'' p r''
  exact ⟨⟨z', eq_of_ofP hu hp A (H.2.1 z' p'' p hz').2⟩, ⟨z, eq_of_ofP hu hp A (H.2.1 z p p' hz).1⟩⟩
end
end TopCorrIsoOfDense

theorem heckeCorrTopLegsIso_of_height (hP : HeckeCorrGeometricPoints) (hc : HeckeCorrLegsProper) (hO : ObjAt) (hK : LocalIsogenyCalculus) (hH : Height) : HeckeCorrTopLegsIso := by
  intro c w J E _ _ v lw
  obtain ⟨m₁, m₂⟩ := TopCorrLegsMono.mono_legs hK hH hO hc J
  obtain ⟨p₁, p₂⟩ := hc c w (2 * Rank.r) J
  have i₁ : IsClosedImmersion J.c₁ := (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨p₁, m₁⟩
  have i₂ : IsClosedImmersion J.c₂ := (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨p₂, m₂⟩
  have : IsReduced c.S.X := c.S.red
  have : Flat c.S.f := c.S.flat
  have hd := ((_root_.UnitaryShimuraModels.clos_holds c.O₀ (FractionRing c.O₀)).2 c.S.X _ c.S.f _ _
    (IsPullback.of_hasPullback c.S.f (spm (algebraMap c.O₀ (FractionRing c.O₀))))).2.1
  have key : ∀ y : c.S.X, (c.S.f.base y).asIdeal = ⊥ → y ∈ Set.range J.c₁ ∧ y ∈ Set.range J.c₂ := fun y hy => by
    obtain ⟨Ω, _, _, s, x, hx, hi, q, rfl⟩ := TopCorrIsoOfDense.exists_geom c.S.f y hy
    have : CharZero Ω := charZero_of_injective_ringHom hi
    obtain ⟨⟨z₁, e₁⟩, z₂, e₂⟩ := TopCorrIsoOfDense.pt_in hP hO J lw s hi x hx
    exact ⟨⟨z₁ q, by rw [← e₁, Scheme.Hom.comp_apply]⟩, ⟨z₂ q, by rw [← e₂, Scheme.Hom.comp_apply]⟩⟩
  exact ⟨TopCorrIsoOfDense.iso_of_dense J.c₁ _ hd fun y h => (key y h).1, TopCorrIsoOfDense.iso_of_dense J.c₂ _ hd fun y h => (key y h).2⟩
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom HasQuasiInverse orderActionOnPoints IsFrob)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG
namespace IdempotentKernelIdeal
open TopCorrLegsMono

section ob
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents O W)

theorem e_idem (w : W) : ∃ b : O, (1 - L.e w) ^ 1 * L.e w = (L.l : O) * b := by
  classical
  obtain ⟨b, hb⟩ := L.e_sum
  have hd : (L.l : O) ∣ ∑ w' ∈ Finset.univ.erase w, L.e w * L.e w' := Finset.dvd_sum fun w' h => by
    obtain ⟨b', e⟩ := L.e_orth w w' (Finset.ne_of_mem_erase h).symm
    exact ⟨b', e⟩
  obtain ⟨B, hB⟩ := hd
  have h1 : L.e w * ∑ w', L.e w' = L.e w * L.e w + ∑ w' ∈ Finset.univ.erase w, L.e w * L.e w' := by
    rw [Finset.mul_sum, Finset.add_sum_erase _ (fun w' => L.e w * L.e w') (Finset.mem_univ w)]
  rw [hb, hB] at h1
  exact ⟨B - b * L.e w, by linear_combination h1⟩

variable {R : Type} [CommRing R] {g : ℕ} {S : SmallScheme₄} {t : S ⟶ Sp R}

theorem act_mul (X : AbelianSchemeWithAction O R g) (a b : O) (x : X.X.Pt t) : orderActionOnPoints X.i a (orderActionOnPoints X.i b x) = orderActionOnPoints X.i (a * b) x := by
  show Hom.app (End.h (X.i a)) t (Hom.app (End.h (X.i b)) t x) = Hom.app (End.h (X.i (a * b))) t x
  rw [map_mul]
  exact (Hom.comp_app _ _ t x).symm

theorem act_nat (X : AbelianSchemeWithAction O R g) (n : ℕ) (x : X.X.Pt t) : orderActionOnPoints X.i (n : O) x = n • x := by
  show Hom.app (End.h (X.i (n : O))) t x = n • x
  rw [map_natCast, ← nsmul_one n]
  exact Hom.app_nsmul_id n t x

theorem act_zero (X : AbelianSchemeWithAction O R g) (a : O) : orderActionOnPoints X.i a (0 : X.X.Pt t) = 0 :=
  map_zero (Hom.app (End.h (X.i a)) t)

theorem primary_idempotent_of_torsion (X : AbelianSchemeWithAction O R g) (w : W) (x : X.X.Pt t) (h : L.l • x = 0) : L.IsPrimaryPoint X w (orderActionOnPoints X.i (L.e w) x) := by
  obtain ⟨b, hb⟩ := e_idem L w
  have h0 : orderActionOnPoints X.i ((L.l : O) * b) x = 0 := by
    rw [mul_comm, ← act_mul, act_nat, h, act_zero]
  refine ⟨1, ?_, ?_⟩
  · rw [pow_one, ← act_nat X, act_mul, mul_comm, ← act_mul, act_nat, h, act_zero]
  · rw [act_mul, hb, h0]
end ob

variable {c : Cx} {T : Type} [CommRing T]

abbrev placeComponent (w : c.D.I) {X : AbelianSchemeWithAction c.D.O T c.D.g} {Y : AbS T c.D.g} (φ : Hom X.X Y) : Hom X.X Y :=
  Hom.comp φ (End.h (X.i (c.L.e w)))

theorem oLinear_placeComponent {w : c.D.I} {X Y : AbelianSchemeWithAction c.D.O T c.D.g} {φ : Hom X.X Y.X} (h : IsOrderLinearHom X.i Y.i φ) :
    IsOrderLinearHom X.i Y.i (placeComponent (c := c) w φ) := fun b => by
  have e : Hom.comp (End.h (X.i (c.L.e w))) (End.h (X.i b)) = Hom.comp (End.h (X.i b)) (End.h (X.i (c.L.e w))) := by
    show X.i (c.L.e w) * X.i b = X.i b * X.i (c.L.e w)
    rw [← map_mul, ← map_mul, mul_comm]
  rw [Hom.comp_assoc, e, ← Hom.comp_assoc, h b, Hom.comp_assoc]

section kit
variable [IsNoetherianRing T] (hK : LocalIsogenyCalculus) {w : c.D.I} {X X' Y : AbelianSchemeWithAction c.D.O T c.D.g}
include hK

theorem dvdAt_of_kills_placeComponent {F : Hom X.X X'.X} {φ : Hom X.X Y.X} (hF : IsLinearQuasiInvertible F) (hφ : IsOrderLinearHom X.i Y.i φ)
    (h : Kills F (placeComponent (c := c) w φ)) : c.L.DividesAtPlace w F φ := by
  have H := (hK.dv _ _ c.L c.D.g T).2.2.2.2.2 w X X' Y F (placeComponent (c := c) w φ) hF (oLinear_placeComponent hφ)
  obtain ⟨b, ρ, hb, e⟩ := H.1.2 fun A _ _ x hx => ⟨h A x hx.1, hx.2⟩
  have U := (hK.dv _ _ c.L c.D.g T).1 w
  refine ⟨c.L.e w * b, ρ, U.2.2.1 _ _ U.2.1 hb, ?_⟩
  rw [← e, Hom.comp_assoc]
  congr 1
  rw [map_mul]
  rfl

theorem kills_placeComponent_of_dvdAt {F : Hom X.X X'.X} {V : Hom X'.X X.X} {φ : Hom X.X Y.X} (hF : IsLinearQuasiInvertible F) (hφ : IsOrderLinearHom X.i Y.i φ)
    (hV : Hom.comp V F = c.L.mul X 1) (h : c.L.DividesAtPlace w F φ) : Kills F (placeComponent (c := c) w φ) := by
  intro A _ _ x hx
  have hl : c.L.l • x = 0 := by
    have e := Hom.comp_app V F _ x
    rw [hV, hx, map_zero, SplitPlaceIdempotents.mul, Hom.app_nsmul_id, pow_one] at e
    exact e
  have H := (hK.dv _ _ c.L c.D.g T).2.2.2.2.2 w X X' Y F φ hF hφ
  have hy : Hom.app F _ (orderActionOnPoints X.i (c.L.e w) x) = 0 := by
    have e := congrArg (fun q => Hom.app q _ x) (hF.1 (c.L.e w))
    simp only [Hom.comp_app] at e
    rw [e, hx, map_zero]
  rw [Hom.comp_app]
  exact (H.1.1 h A _ ⟨hy, primary_idempotent_of_torsion c.L X w x hl⟩).1
end kit

section rep
variable [IsNoetherianRing T] (hK : LocalIsogenyCalculus) (hO : ObjAt) {w : c.D.I} {j : ℕ} (J : HeckeCorrespondenceScheme c w j)
include hK hO

theorem rep_ex (hl : (c.L.l : T) = 0) (s : c.O₀ →+* T) (z : Sp T ⟶ J.C) (hz : (z ≫ J.c₂) ≫ c.S.f = spm s) :
    ∃ (u u' : NaiveModuliObject c.i T) (φ : Hom u.X u'.X) (X' : AbelianSchemeWithAction c.D.O T c.D.g) (_ : c.L.FrobeniusTwistData₃ 1 (toAbelianSchemeWithAction u) X'), J.Rep s z u u' φ := by
  have h₁ : (z ≫ J.c₁) ≫ c.S.f = spm s := by rw [← hz, Category.assoc, Category.assoc, J.ov]
  obtain ⟨u, U⟩ := (hO c).1 T s _ hz
  obtain ⟨u', U'⟩ := (hO c).1 T s _ h₁
  obtain ⟨φ, R⟩ := J.ex s z u u' U U'
  obtain ⟨X', ⟨τ⟩⟩ := (hK.tw _ _ c.L c.D.g T hl).1 1 (toAbelianSchemeWithAction u)
  exact ⟨u, u', φ, X', τ, R⟩

theorem kill_ideal (hl : (c.L.l : T) = 0) {s : c.O₀ →+* T} {z : Sp T ⟶ J.C} {u u' : NaiveModuliObject c.i T} {φ : Hom u.X u'.X}
    (R : J.Rep s z u u' φ) {X' : AbelianSchemeWithAction c.D.O T c.D.g} (τ : c.L.FrobeniusTwistData₃ 1 (toAbelianSchemeWithAction u) X') :
    ∃ I : Ideal T, ∀ (A : Type) [CommRing A] [IsNoetherianRing A] (σ : T →+* A) (v v' : NaiveModuliObject c.i A) (φ' : Hom v.X v'.X)
      (Y' : AbelianSchemeWithAction c.D.O A c.D.g) (τ' : c.L.FrobeniusTwistData₃ 1 (toAbelianSchemeWithAction v) Y'), J.Rep (σ.comp s) (spm σ ≫ z) v v' φ' →
      (Kills τ'.F (placeComponent (c := c) (X := toAbelianSchemeWithAction v) w φ') ↔ I ≤ RingHom.ker σ) := by
  obtain ⟨hi, -⟩ := _root_.UnitaryShimuraModels.isogOf_holds T c.D.g u.X X'.X τ.F τ.V (c.L.l ^ 1) (pow_pos c.L.prime.pos _) τ.VF
  obtain ⟨I, hI⟩ := (killsKernelIsClosed_holds T c.D.g u.X X'.X u'.X τ.F (placeComponent (c := c) (X := toAbelianSchemeWithAction u) w φ)).1 hi
  refine ⟨I, fun A _ _ σ v v' φ' Y' τ' R' => ?_⟩
  have hlA : (c.L.l : A) = 0 := by rw [← map_natCast σ, hl, map_zero]
  obtain ⟨g, hg⟩ := ((hO c).2.2.1 T A s σ _ u v (J.at₂ R)).1 (by
    have := J.at₂ R'
    rwa [Category.assoc] at this)
  obtain ⟨g', hg'⟩ := ((hO c).2.2.1 T A s σ _ u' v' (J.at₁ R)).1 (by
    have := J.at₁ R'
    rwa [Category.assoc] at this)
  obtain ⟨φ₂, e⟩ := _root_.UnitaryShimuraModels.IntegralPointsContraction.exists_hom_baseChange₂ hg.1 hg'.1 φ
  obtain rfl : φ₂ = φ' := (J.eq_iff (J.bc σ v v' φ₂ g g' R hg hg' e) R').1 rfl
  obtain ⟨X'', a', hX⟩ := (hK.bc _ _ c.L c.D.g T A σ).1 X'
  have ob : IsActionBaseChange σ (toAbelianSchemeWithAction u) (toAbelianSchemeWithAction v) g := ⟨hg.1, hg.2.1⟩
  obtain ⟨e', he, -, hF, -⟩ := ((hK.bc _ _ c.L c.D.g T A σ).2 (toAbelianSchemeWithAction u) X' X' (toAbelianSchemeWithAction v) X'' X'' g a' a' ob hX hX).2.1 hl 1 τ Y' τ'
  refine hI A σ v.X Y'.X v'.X g e' g' τ'.F _ hg.1 he.bc hg'.1 hF ?_
  simp only [Hom.comp_m, Category.assoc, e]
  rw [← Category.assoc, hg.2.1, Category.assoc]
end rep

def FrobeniusKernelKilled {w : c.D.I} {j : ℕ} (J : HeckeCorrespondenceScheme c w j) (z : Sp T ⟶ J.C) : Prop :=
  ∀ (s : c.O₀ →+* T) (u u' : NaiveModuliObject c.i T) (φ : Hom u.X u'.X), J.Rep s z u u' φ → ∀ (X' : AbelianSchemeWithAction c.D.O T c.D.g)
    (τ : c.L.FrobeniusTwistData₃ 1 (toAbelianSchemeWithAction u) X'), Kills τ.F (placeComponent (c := c) (X := toAbelianSchemeWithAction u) w φ)

theorem ring_inj {A B : Type} [CommRing A] [CommRing B] {s s' : A →+* B} (e : spm s = spm s') : s = s' :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective e)

theorem s_uniq (hO : ObjAt) {w : c.D.I} {j : ℕ} {J : HeckeCorrespondenceScheme c w j} {z : Sp T ⟶ J.C} {s s' : c.O₀ →+* T} {u u' v v' : NaiveModuliObject c.i T}
    {φ : Hom u.X u'.X} {φ' : Hom v.X v'.X} (R : J.Rep s z u u' φ) (R' : J.Rep s' z v v' φ') : s = s' :=
  ring_inj (((hO c).2.1 T s _ u (J.at₂ R)).symm.trans ((hO c).2.1 T s' _ v (J.at₂ R')))

section kq
variable [IsNoetherianRing T] (hK : LocalIsogenyCalculus) (hO : ObjAt) {w : c.D.I} {j : ℕ} (J : HeckeCorrespondenceScheme c w j)
include hK hO

theorem frobeniusKernelKilled_of_one (hl : (c.L.l : T) = 0) {s : c.O₀ →+* T} {z : Sp T ⟶ J.C} {u u' : NaiveModuliObject c.i T} {φ : Hom u.X u'.X}
    (R : J.Rep s z u u' φ) {X' : AbelianSchemeWithAction c.D.O T c.D.g} (τ : c.L.FrobeniusTwistData₃ 1 (toAbelianSchemeWithAction u) X')
    (h : Kills τ.F (placeComponent (c := c) (X := toAbelianSchemeWithAction u) w φ)) : FrobeniusKernelKilled J z := by
  obtain ⟨I, hI⟩ := kill_ideal hK hO J hl R τ
  have e : ∀ {s' : c.O₀ →+* T} {v v' : NaiveModuliObject c.i T} {φ' : Hom v.X v'.X}, J.Rep s' z v v' φ' →
      J.Rep ((RingHom.id T).comp s') (spm (RingHom.id T) ≫ z) v v' φ' := fun R' => by
    rwa [AbS.specMap_id₁₀, Category.id_comp, RingHom.id_comp]
  intro s' v v' φ' R' Y' τ'
  obtain rfl := s_uniq hO R R'
  exact (hI T (RingHom.id T) v v' φ' Y' τ' (e R')).2 ((hI T (RingHom.id T) u u' φ X' τ (e R)).1 h)

theorem frobeniusKernelKilled_iff_ideal_le (hl : (c.L.l : T) = 0) (s : c.O₀ →+* T) (z : Sp T ⟶ J.C) (hz : (z ≫ J.c₂) ≫ c.S.f = spm s) :
    ∃ I : Ideal T, ∀ (A : Type) [CommRing A] [IsNoetherianRing A] (σ : T →+* A), FrobeniusKernelKilled J (spm σ ≫ z) ↔ I ≤ RingHom.ker σ := by
  obtain ⟨u, u', φ, X', τ, R⟩ := rep_ex hK hO J hl s z hz
  obtain ⟨I, hI⟩ := kill_ideal hK hO J hl R τ
  refine ⟨I, fun A _ _ σ => ?_⟩
  have hlA : (c.L.l : A) = 0 := by rw [← map_natCast σ, hl, map_zero]
  have hzA : ((spm σ ≫ z) ≫ J.c₂) ≫ c.S.f = spm (σ.comp s) := by
    rw [AbS.specMap_comp₂₈, ← hz]
    simp only [Category.assoc]
  obtain ⟨v, v', φ', Y', τ', R'⟩ := rep_ex hK hO J hlA _ _ hzA
  refine ⟨fun h => (hI A σ v v' φ' Y' τ' R').1 (h _ v v' φ' R' Y' τ'), fun h s' b b' ψ R₂ Z τ₂ => ?_⟩
  obtain rfl := s_uniq hO R' R₂
  exact (hI A σ b b' ψ Z τ₂ R₂).2 h
end kq
end IdempotentKernelIdeal
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence.OrdinaryCMPointLift
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG
section
variable {T : Type} [CommRing T] {g : ℕ} {X Y : AbS T g}

def endConjugation (φ : Hom X Y) (ψ : Hom Y X) : End X →+ End Y :=
  AddMonoidHom.mk' (fun b => (Hom.comp φ (Hom.comp (End.h b) ψ) : Hom Y Y)) fun a b => by
    have e1 : Hom.comp (End.h (a + b)) ψ = Hom.comp (End.h a) ψ + Hom.comp (End.h b) ψ :=
      Subtype.ext (Hom.add_app a b _ ψ.1)
    rw [e1]
    exact Subtype.ext (map_add (Hom.app φ _) _ _)

theorem endConjugation_one {φ : Hom X Y} {ψ : Hom Y X} {n : ℕ} (h : Hom.comp φ ψ = n • Hom.id Y) :
    endConjugation φ ψ 1 = n • (1 : End Y) := by
  refine Eq.trans ?_ h
  exact Hom.ext' (by simp [endConjugation]; rfl)

theorem endConjugation_mul {φ : Hom X Y} {ψ : Hom Y X} {n : ℕ} (h : Hom.comp ψ φ = n • Hom.id X) (a b : End X) :
    endConjugation φ ψ a * endConjugation φ ψ b = n • endConjugation φ ψ (a * b) := by
  have e0 : endConjugation φ ψ a * endConjugation φ ψ b = endConjugation φ ψ (a * (show End X from Hom.comp ψ φ) * b) := by
    refine Hom.ext' ?_
    change Hom.m (Hom.comp (Hom.comp φ (Hom.comp (End.h a) ψ)) (Hom.comp φ (Hom.comp (End.h b) ψ))) =
      Hom.m (Hom.comp φ (Hom.comp (Hom.comp (Hom.comp (End.h a) (Hom.comp ψ φ)) (End.h b)) ψ))
    simp only [Hom.comp_m, Category.assoc]
  have e1 : (show End X from Hom.comp ψ φ) = n • (1 : End X) := h
  rw [e0, e1, ← map_nsmul, mul_smul_comm, mul_one, smul_mul_assoc]

theorem cm_transfer_isogeny {k : Type} [Field k] [NumberField k] (D : Dat k) (j : D.I) (m n : ℕ) (s : 𝓞 k →+* T)
    (X Y : AbS T D.g) (φ : Hom X Y) (ψ : Hom Y X) (h₁ : Hom.comp ψ φ = n • Hom.id X)
    (h₂ : Hom.comp φ ψ = n • Hom.id Y) (h : CMe D j m s X) : CMe D j (n * m) s Y := by
  obtain ⟨β, d, hβ, hd⟩ := h
  obtain ⟨⟨d'⟩, -⟩ := _root_.UnitaryShimuraModels.lieEx_holds T D.g Y
  obtain ⟨A, hA, -⟩ := _root_.UnitaryShimuraModels.lieD_holds T D.g D.g X Y d d' φ
  obtain ⟨B, hB, -⟩ := _root_.UnitaryShimuraModels.lieD_holds T D.g D.g Y X d' d ψ
  refine ⟨endConjugation φ ψ β, d', ?_, ?_⟩
  · have e := congrArg (fun x => n • endConjugation φ ψ x) hβ
    simp only [map_add, map_sub, map_zsmul, endConjugation_one h₂, map_zero, smul_zero] at e
    rw [endConjugation_mul h₁, ← e]
    push_cast
    module
  · have e2 := _root_.UnitaryShimuraModels.LevelGroupActionPolarization.dcomp_eq _root_.UnitaryShimuraModels.lieD_holds d' d ψ φ n B A hB hA h₂
    have e3 := _root_.UnitaryShimuraModels.LevelGroupActionPolarization.isDifferential_comp_hom d' d d' (Hom.comp (End.h β) ψ) φ _ A
      (_root_.UnitaryShimuraModels.LevelGroupActionPolarization.isDifferential_comp_hom d' d d ψ (End.h β) B _ hB hd) hA
    have e5 : (((n * m : ℕ) : T) * s (D.τ j (D.a : D.O))) • (LinearMap.id : d'.V →ₗ[T] d'.V) =
        A ∘ₗ (((m : T) * s (D.τ j (D.a : D.O))) • (LinearMap.id : d.V →ₗ[T] d.V)) ∘ₗ B := by
      refine LinearMap.ext fun v => ?_
      have e4 := LinearMap.congr_fun e2 v
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul] at e4 ⊢
      rw [e4]
      push_cast
      module
    rw [e5]
    exact e3

theorem sh_over₀ {k : Type} [Field k] [NumberField k] (D : Dat k) (i : Lev D) (R K : Type) [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (σ : K →+* ℂ)
    (hs₀ : Function.Injective s₀) (hok : i.Ok s₀) :
    ∃ (S' : Sh i ((σ.comp (algebraMap R K)).comp s₀)) (jM : S'.M ⟶ S.M) (j : S'.X ⟶ S.X),
      IsPullback j S'.f S.f (spm (σ.comp (algebraMap R K))) ∧
      j ≫ S.c = S'.c ≫ jM ∧ ∀ (T : Type) [CommRing T] (r : ℂ →+* T) (u : NaiveModuliObject i T),
        S'.pt r u ≫ jM = S.pt (r.comp (σ.comp (algebraMap R K))) u := by
  have : CharZero K := σ.charZero
  obtain ⟨S₁, jM₁, j₁, p₁, c₁, t₁⟩ := ((Done.shEx k D i R s₀ hs₀ hok).2 S).1 K (nonZeroDivisors R)
  obtain ⟨S₂, jM₂, j₂, p₂, c₂, t₂, -⟩ := shimuraField_holds k D i K ℂ σ _ S₁
    ((IsFractionRing.injective R K).comp hs₀)
  have e : spm (σ.comp (algebraMap R K)) = spm σ ≫ spm (algebraMap R K) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  refine ⟨S₂, jM₂ ≫ jM₁, j₂ ≫ j₁, ?_, ?_, fun T _ r u => ?_⟩
  · rw [e]; exact p₂.paste_horiz p₁
  · rw [Category.assoc, c₁, reassoc_of% c₂]
  · rw [← Category.assoc, t₂, t₁]; rfl

theorem lift_ex (R K L : Type) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [Field L]
    (s : R →+* L) (hs : Function.Injective s) : ∃ σ : K →+* L, σ.comp (algebraMap R K) = s :=
  ⟨IsFractionRing.lift hs, RingHom.ext fun x => IsFractionRing.lift_algebraMap hs x⟩

theorem sh_over₁ {k : Type} [Field k] [NumberField k] (D : Dat k) (i : Lev D) (R K : Type) [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (s : R →+* ℂ)
    (hs : Function.Injective s) (hs₀ : Function.Injective s₀) (hok : i.Ok s₀) :
    ∃ (S' : Sh i (s.comp s₀)) (jM : S'.M ⟶ S.M) (j : S'.X ⟶ S.X), IsPullback j S'.f S.f (spm s) ∧
      j ≫ S.c = S'.c ≫ jM ∧ ∀ (T : Type) [CommRing T] (r : ℂ →+* T) (u : NaiveModuliObject i T),
        S'.pt r u ≫ jM = S.pt (r.comp s) u := by
  obtain ⟨σ, rfl⟩ := lift_ex R K ℂ s hs
  exact sh_over₀ D i R K s₀ S σ hs₀ hok

end
end IwahoriModel.IsogenyCorrespondence.OrdinaryCMPointLift
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG

theorem cmOrb : CMPointsOfDenseHeckeOrbit := by
  intro k _ _ D i R _ _ s₀ S s p j m hs hs₀ hok hm hcm H Z h a hpb U hU hne
  obtain ⟨S', jM, j', hp, hc, ht⟩ := OrdinaryCMPointLift.sh_over₁ D i R (FractionRing R) s₀ S s hs hs₀ hok
  let e := hpb.isoIsPullback _ _ hp
  have e1 : e.hom ≫ j' = a := hpb.isoIsPullback_hom_fst _ _ hp
  have e2 : e.hom ≫ S'.f = h := hpb.isoIsPullback_hom_snd _ _ hp
  obtain ⟨x, hx⟩ := hne
  obtain ⟨δ, p', o, y, hrel, hlv, hy, hyc, hyU⟩ := H S' (e.inv ⁻¹' U) (hU.preimage e.inv.continuous)
    ⟨e.hom x, by simpa using hx⟩
  obtain ⟨m₁, hm₁, hΛ⟩ := D.G_commensurable δ⁻¹
  obtain ⟨φ, -, ⟨ψ, n, hn, hψ⟩, -, -⟩ :=
    (Done.relCalc k D ℂ (s.comp s₀)).2.2.2.2.1 δ p p' m₁ hrel hm₁ hΛ
  have hφ := (_root_.UnitaryShimuraModels.isogOf_holds ℂ D.g p.X p'.X φ ψ n hn hψ).2
  obtain ⟨θ, hθ, -, -, -, -⟩ := hlv
  obtain ⟨θ', hθ'⟩ := _root_.UnitaryShimuraModels.Lvc.exists_inv θ
  refine ⟨y ≫ e.inv, o, j, 1 * (n * m), ?_, hyU, ?_, by positivity, ?_⟩
  · rw [Category.assoc, ← e2, e.inv_hom_id_assoc, hy]
  · rw [← e1]
    simp only [Category.assoc, e.inv_hom_id_assoc]
    rw [hc, reassoc_of% hyc, ht]
    rfl
  · refine OrdinaryCMPointLift.cm_transfer_isogeny D j _ 1 _ p'.X o.X θ θ' ?_ ?_ (OrdinaryCMPointLift.cm_transfer_isogeny D j m n _ p.X p'.X φ ψ hψ hφ hcm)
    · exact Hom.ext' (by simp [hθ'])
    · exact Hom.ext' (by simp [hθ'])

theorem cmOrd (oc : OrdinaryCMPoints₂) (po : IwahoriModel.SG.PolOf) : CMPointOrdinaryAtSplitPrimes := by
  intro F _ _ _ c L κ _ _ s X j m hL hdis hK hm hlm hdisc h
  have hRk := ((po c.k c.D 1 ℤ).2.2.2 L κ s X hL hdis hK).1
  have hc : Fintype.card c.D.I * Rank.r = c.D.g := by
    rw [c.D.cardI, ← c.D.rk]; ring
  have l0 : (L.l : κ) = 0 := by
    have := hL.1
    rwa [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at this
  exact (oc c.D.O c.D.I L c.D.g κ l0 X hRk hc).1.1
    (OrdinaryCMPointLift.ord_core c.D L s X j m oc hL (OrdinaryCMPointLift.disc_neg c) hRk hc hm hlm hdisc h)
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing.KernelDivisibilityAtPoints
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence IwahoriModel.IsogenyCorrespondence.HeckeCorrLegLiftUnique

variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ} {X : FlagLevelScheme c (sJ Jf)} {T : Type} [CommRing T] [IsNoetherianRing T] [IsLocalRing T]
  {s : c.O₀ →+* T}

theorem eq_pts (hK : ModuliProblemHypotheses) {z z' : Sp T ⟶ X.C} (K : IsogenyChainsAtPoint X s z) (K' : IsogenyChainsAtPoint X s z') (θ : Hom K.u.X K'.u.X) (m : ℕ)
    (hi : IsIso (Hom.m θ)) (hl : IsOrderLinearHom K.u.ι K'.u.ι θ) (hm : IwahoriModel.Mult (pcl K.u) (pcl K'.u) θ 1)
    (hv : Lvl (c.L.l ^ m) K.u K'.u (c.L.l ^ m • θ))
    (hE : ∀ x ∈ sJ Jf, c.L.Eqv (c.w x.1) (X := toAbelianSchemeWithAction K.u) (Y₁ := ((K.C x.1).y x.2).Y) (Y₂ := ((K'.C x.1).y x.2).Y)
      ((K.C x.1).y x.2).f (Hom.comp ((K'.C x.1).y x.2).f θ)) : z = z' := by
  have oa := hK.objAt
  obtain ⟨hπ, nθ⟩ := (oa c.cx).2.2.2.2.1 T s _ _ K.u K'.u θ m K.hu K'.hu hi hl hm hv
  refine X.ext _ z z' hπ fun x hx => ?_
  obtain ⟨a, φ, ha, R, hy⟩ := K.rep x hx
  obtain ⟨a', φ', ha', R', hy'⟩ := K'.rep x hx
  have E := hE x hx
  generalize (K.C x.1).y x.2 = t at E hy
  generalize (K'.C x.1).y x.2 = t' at E hy'
  subst hy hy'
  have R'' : (c.SubgroupSchemeAtPlace x.1 x.2).Rep s (z' ≫ X.pr x hx) K.u a' (Hom.comp φ' θ) :=
    rep_tr R' nθ (objectBaseChange_refl oa ((c.SubgroupSchemeAtPlace x.1 x.2).at₁ R')) (by simp)
  obtain ⟨A, Lv, -⟩ := (c.SubgroupSchemeAtPlace x.1 x.2).atPlace₃ R
  obtain ⟨A', Lv', -⟩ := (c.SubgroupSchemeAtPlace x.1 x.2).atPlace₃ R''
  have Pa := ((oa c.cx).2.2.2.1 T s _ a ((c.SubgroupSchemeAtPlace x.1 x.2).at₁ R)).2.2
  have Pa' := ((oa c.cx).2.2.2.1 T s _ a' ((c.SubgroupSchemeAtPlace x.1 x.2).at₁ R')).2.2
  obtain ⟨ρ, iρ, lρ, mρ, cρ⟩ := (hK.basicHypotheses.fw _ _ c.L _ T (c.w x.1) 1 c.i.t (toAbelianSchemeWithAction K.u) (toAbelianSchemeWithAction a) (toAbelianSchemeWithAction a') (pcl K.u) (pcl a)
    (pcl a') φ (Hom.comp φ' θ) c.ht Pa Pa').2 A A' (Or.inl E)
  have lv := lvl_two cρ c.L.l Lv Lv'
  obtain ⟨-, nρ⟩ := (oa c.cx).2.2.2.2.1 T s _ _ a a' ρ 1 ((c.SubgroupSchemeAtPlace x.1 x.2).at₁ R) ((c.SubgroupSchemeAtPlace x.1 x.2).at₁ R') iρ lρ mρ
    (by rwa [pow_one])
  have R3 : (c.SubgroupSchemeAtPlace x.1 x.2).Rep s (z' ≫ X.pr x hx) K.u a φ :=
    rep_tr R' nθ nρ (by have e := congrArg Hom.m cρ; simpa using e)
  exact ((c.SubgroupSchemeAtPlace x.1 x.2).eq_iff R R3).2 rfl
end UnitaryVanishing.KernelDivisibilityAtPoints
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing.KernelDivisibilityAtPoints
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence IwahoriModel.IsogenyCorrespondence.HeckeCorrLegLiftUnique

variable {c : AllPlacesAboveLSetting} {T : Type} [CommRing T] [IsNoetherianRing T] [IsLocalRing T]

theorem frm_of (hK : ModuliProblemHypotheses) (hD : DK) (E : PlaceEmbeddings c.L c.O₀) (hE : ∀ j, E.χ j = c.s₀.comp (c.D.τ j)) (s : c.O₀ →+* T)
    {x : Sp T ⟶ c.S.X} {u : NaiveModuliObject c.i T} (hu : c.cx.IsObjectAtPoint s x u) : Nonempty (Frm (E.map s) (toAbelianSchemeWithAction u)) := by
  obtain ⟨E', hE', hF⟩ := hD.frEx c.k c.D c.L c.O₀ c.s₀ c.ov c.ok.2.2
  have e : E = E' := by
    cases E; cases E'; congr; funext j; exact (hE j).trans (hE' j).symm
  subst e
  have ko := ((hK.objAt c.cx).2.2.2.1 T s x u hu).1
  obtain ⟨f, hf, H⟩ := hF T s (toAbelianSchemeWithAction u) ⟨maximalIdeal T, inferInstance⟩ ko
  have nb := objectBaseChange_refl hK.objAt hu
  have := H T (RingHom.id T) (toAbelianSchemeWithAction u) (𝟙 _) (notMem_maximalIdeal.1 hf) ⟨nb.1, nb.2.1⟩
  simpa using this

def topVertexMul (u : NaiveModuliObject c.i T) (h : IwahoriModel.IsPol (toAbelianSchemeWithAction u) (pcl u) c.i.t) : IwahoriModel.Tgt (toAbelianSchemeWithAction u) c.i.t := ⟨toAbelianSchemeWithAction u, pcl u, h, c.L.mul (toAbelianSchemeWithAction u) 1⟩

theorem degree_mul_eq_height_of_rank (hK : ModuliProblemHypotheses) (w : c.D.I) (u : NaiveModuliObject c.i T) : c.L.HasKernelDegreeAtPlace w (c.L.mul (toAbelianSchemeWithAction u) 1) (2 * Rank.r) :=
  hK.height _ _ c.L c.D.g T w (toAbelianSchemeWithAction u) c.D.g_pos c.D.rk

theorem typ_topVertexMul (hK : ModuliProblemHypotheses) (w : c.D.I) (u : NaiveModuliObject c.i T) (h : IwahoriModel.IsPol (toAbelianSchemeWithAction u) (pcl u) c.i.t) :
    c.L.IsIsogenyOfHeckeType w (2 * Rank.r - 2 * Rank.r) (X := toAbelianSchemeWithAction u) (pcl u) (topVertexMul u h).c (topVertexMul u h).f where
  toAtW := (hK.basicHypotheses.atPlace₃ _ _ c.L _ T w (toAbelianSchemeWithAction u) (toAbelianSchemeWithAction u) (toAbelianSchemeWithAction u) (pcl u) (pcl u) (pcl u)).1 1
  dv := ⟨1, Hom.id _, ((hK.basicHypotheses.dv _ _ c.L c.D.g T).1 w).1, by rw [map_one]; exact (Hom.comp_id _).trans (Hom.id_comp _).symm⟩
  dg := by rw [Nat.sub_self, Nat.sub_zero]; exact degree_mul_eq_height_of_rank hK w u
  dgc := by rw [Nat.sub_self, Nat.add_zero]; exact degree_mul_eq_height_of_rank hK _ u

theorem iso_two (hK : ModuliProblemHypotheses) (a : c.ι) {j : ℕ} (J : HeckeCorrespondenceScheme c.cx (c.w a) j) (h : j = 2 * Rank.r) : IsIso J.c₂ := by
  subst h; exact (hK.cjFour c.cx (c.w a) J c.E (c.v a) (c.lw a)).2

end UnitaryVanishing.KernelDivisibilityAtPoints
end
end
