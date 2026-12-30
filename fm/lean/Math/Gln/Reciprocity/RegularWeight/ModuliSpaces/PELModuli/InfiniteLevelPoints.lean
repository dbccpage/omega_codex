import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.Statement
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.LiftExistence
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.DiscreteValuationCompletion
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.ReductionSystems
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.EndomorphismBaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ModuliScheme
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.NoetherianSpectrum
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.AmbientScheme
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.FrobeniusSymmetricTensors
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.SpecialFibre
import Gln.Reciprocity.RegularWeight.ModuliSpaces.ExtremeCell.OrdinaryLocus
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
set_option linter.style.haveILetI false
noncomputable section
namespace IwahoriModel.ModuliPoints.InfiniteLevelPointLifts
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open _root_.IwahoriModel _root_.IwahoriModel.IsogenyCorrespondence _root_.IwahoriModel.SG
variable (c : Cy)

theorem sep : IsSeparated c.S.f := by
  obtain ⟨m, i, hi, e⟩ := c.proj
  have h1 : IsSeparated c.fb := by rw [← e]; infer_instance
  rw [← c.jf]; infer_instance

theorem sec_eq {a b : Sp c.𝒪 ⟶ c.S.X} (h : a ≫ c.S.f = b ≫ c.S.f)
    (hg : spm c.𝒪.subtype ≫ a = spm c.𝒪.subtype ≫ b) : a = b :=
  haveI := sep c
  _root_.UnitaryShimuraModels.IntegralClosureCorrespondence.ext_gen c.S.f a b h hg

theorem s_inj : Function.Injective c.sΩ := c.𝒪.subtype_injective.comp c.rinj

theorem isUnit_discriminant_generic : IsUnit ((c.sΩ.comp c.s₀) c.D.dis) := c.ok.2.2.map c.sΩ

theorem sc_cancel {T : Type} [CommRing T] {x x' : Sp T ⟶ c.S.X} (h : x ≫ c.S.c = x' ≫ c.S.c) : x = x' :=
  haveI := c.S.cl
  (cancel_mono c.S.c).1 h

theorem at_eq {T : Type} [CommRing T] {s : c.O₀ →+* T} {x x' : Sp T ⟶ c.S.X} {u : NaiveModuliObject c.i T}
    (h : c.toCx.IsObjectAtPoint s x u) (h' : c.toCx.IsObjectAtPoint s x' u) : x = x' :=
  sc_cancel c (h.trans h'.symm)

theorem point_eq_of_rel_of_mem_levelGroup (lc : LevelStructureCalculus) {p p' : InfiniteLevelPoint c.D (c.sΩ.comp c.s₀)} {x x' : Sp c.Ω ⟶ c.S.X} {a : c.D.G} (ha : a ∈ c.i.K)
    (hr : Rel a p p') (h : c.toCx.IsPointOfTowerPoint c.sΩ p x) (h' : c.toCx.IsPointOfTowerPoint c.sΩ p' x') : x = x' := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨u', hu', e'⟩ := h'
  have := (lc c.k c.D c.Ω (c.sΩ.comp c.s₀) c.i (isUnit_discriminant_generic c)).2.2 p p' u u' hu hu'
  exact sc_cancel c (e.trans (((c.S.pt_iff c.sΩ u u').2 (this.2 ⟨a, ha, hr⟩)).trans e'.symm))

theorem lift_f (y : c.A.Lifts) : (y.1 ≫ c.a) ≫ c.S.f = spm c.r := by
  rw [Category.assoc, c.sq.w, ← Category.assoc, y.2, Category.id_comp]

theorem lift_ext {y y' : c.A.Lifts} (h : spm c.𝒪.subtype ≫ y.1 ≫ c.a = spm c.𝒪.subtype ≫ y'.1 ≫ c.a) : y = y' :=
  Subtype.ext (c.sq.hom_ext (sec_eq c ((lift_f c y).trans (lift_f c y').symm) h) (y.2.trans y'.2.symm))

theorem lift_ex {y : Sp c.𝒪 ⟶ c.S.X} (h : y ≫ c.S.f = spm c.r) : ∃ L : c.A.Lifts, L.1 ≫ c.a = y :=
  ⟨⟨c.sq.lift y (𝟙 _) (by rw [h, Category.id_comp]), c.sq.lift_snd _ _ _⟩, c.sq.lift_fst _ _ _⟩

theorem red_i (y : c.A.Lifts) : y.red.1 ≫ c.A.i = spm (residue c.𝒪) ≫ y.1 := c.A.sqs.lift_fst _ _ _

theorem pts_f (x : c.A.Pts) : x.1 ≫ c.A.i ≫ c.A.f = spm (residue c.𝒪) := by
  rw [c.A.sqs.w, ← Category.assoc, x.2, Category.id_comp]

theorem specMap_residueField_eq_comp : spm c.sκ = spm (residue c.𝒪) ≫ spm c.r := _root_.UnitaryShimuraModels.Cl.specMap_comp_eq₁₃ _ _

theorem pts_s (x : c.A.Pts) : (x.1 ≫ c.ia) ≫ c.S.f = spm c.sκ := by
  rw [specMap_residueField_eq_comp, ← pts_f c x]
  simp only [Cy.ia, Category.assoc, c.sq.w]

theorem pts_ext {x x' : c.A.Pts} (h : x.1 ≫ c.ia = x'.1 ≫ c.ia) : x = x' := by
  have w : x.1 ≫ c.A.i = x'.1 ≫ c.A.i := c.sq.hom_ext (by simpa only [Category.assoc, Cy.ia] using h)
    (by simpa only [Category.assoc] using (pts_f c x).trans (pts_f c x').symm)
  exact Subtype.ext (c.A.sqs.hom_ext w (x.2.trans x'.2.symm))

theorem lift_reduction_comp_inclusion (y : c.A.Lifts) : y.red.1 ≫ c.ia = spm (residue c.𝒪) ≫ y.1 ≫ c.a := by
  rw [Cy.ia, ← Category.assoc, red_i, Category.assoc]

theorem red_eq {y : c.A.Lifts} {x : c.A.Pts} (h : spm (residue c.𝒪) ≫ y.1 ≫ c.a = x.1 ≫ c.ia) : y.red = x :=
  pts_ext c ((lift_reduction_comp_inclusion c y).trans h)

theorem pts_lift (x : c.A.Pts) : ∃ y : c.A.Lifts, y.red = x := by
  haveI := c.S.flat
  haveI : Smooth c.S.f := SmoothOfRelativeDimension.smooth c.dm c.S.f
  let σ : c.O₀ →+* c.Ω := c.sΩ
  letI : Algebra c.O₀ c.Ω := σ.toAlgebra
  haveI : FaithfulSMul c.O₀ c.Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 (s_inj c)
  haveI : Algebra.IsAlgebraic c.O₀ c.Ω := by
    refine ⟨fun z => ?_⟩
    obtain ⟨P, hP0, hP⟩ := c.alg z
    obtain ⟨Q, hQ⟩ := Polynomial.map_surjective σ.rangeRestrict σ.rangeRestrict_surjective P
    refine ⟨Q, fun h0 => hP0 (by rw [← hQ, h0, Polynomial.map_zero]), ?_⟩
    rw [← hQ, Polynomial.aeval_def, Polynomial.eval₂_map] at hP
    exact hP
  obtain ⟨g, hg, hg'⟩ := _root_.UnitaryShimuraModels.SpecialisationLifting.exists_specializes_generic_of_flat c.O₀ c.S.X c.S.f ((x.1 ≫ c.ia).base (closedPoint _))
  obtain ⟨y, hy, hy'⟩ := _root_.UnitaryShimuraModels.specL_holds c.O₀ c.Ω c.𝒪 c.r rfl c.S.X c.S.f (x.1 ≫ c.ia) (pts_s c x) ⟨g, hg, hg'⟩
  obtain ⟨L, hL⟩ := lift_ex c hy
  exact ⟨L, red_eq c (by rw [hL, hy'])⟩
theorem lift_p (oa : ObjAt) (lc : LevelStructureCalculus) (y : c.A.Lifts) :
    ∃ q : InfiniteLevelPoint c.D (c.sΩ.comp c.s₀), c.toCx.IsPointOfTowerPoint c.sΩ q (spm c.𝒪.subtype ≫ y.1 ≫ c.a) := by
  have hf : (spm c.𝒪.subtype ≫ y.1 ≫ c.a) ≫ c.S.f = spm c.sΩ := by
    rw [Category.assoc, lift_f, ← _root_.UnitaryShimuraModels.Cl.specMap_comp_eq₁₃]
  obtain ⟨u, hu⟩ := (oa c.toCx).1 c.Ω c.sΩ _ hf
  have ad := (c.S.adm c.sΩ u (s_inj c)).1 ⟨_, hu⟩
  obtain ⟨q, hq⟩ := ((lc c.k c.D c.Ω (c.sΩ.comp c.s₀) c.i (isUnit_discriminant_generic c)).1 u).1 ad
  exact ⟨q, u, hq, hu⟩

end IwahoriModel.ModuliPoints.InfiniteLevelPointLifts
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.ModuliPoints.InfiniteLevelPointLifts
open _root_.MiddleDegreeVanishing (GenericallyEtaleCorrespondence)
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open _root_.MiddleDegreeVanishing (GenericallyEtaleCorrespondence)
open _root_.IwahoriModel _root_.IwahoriModel.IsogenyCorrespondence _root_.IwahoriModel.SG
variable {c : Cy} {w : c.D.I} {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E} {lw : PELLocalDataAtPlace c.D c.L w v}

abbrev gp (R : GoodReductionTowerPoints c w lw) (p : R.P) : Sp c.Ω ⟶ c.S.X := spm c.𝒪.subtype ≫ (R.pt p).1 ≫ c.a

theorem heckeSet_nonempty (j : ℕ) : (UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j).Nonempty := by
  obtain ⟨ϖ, h⟩ := UnitarySimilitudeShimura.CC.ex_unif v
  have h1 : (1 : LocalGL₃ v) ∈ UnitarySimilitudeShimura.IntegralGLSet v (2 * Rank.r) := by
    have : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E v)) := fun a b => by
      rw [Matrix.one_apply]; split_ifs <;> simp
    exact ⟨by simpa using this, by simpa using this⟩
  exact ⟨UnitarySimilitudeShimura.LocalHeckeLift.dj j (Units.mk0 ϖ (UnitarySimilitudeShimura.CC.unif_ne h)), 1, h1, 1, h1, ϖ, h, by simp [UnitarySimilitudeShimura.LocalHeckeLift.partialDiagonal_val]⟩

theorem rel_one_self (rc : RelCalc) (p : InfiniteLevelPoint c.D (c.sΩ.comp c.s₀)) : Rel 1 p p := (rc c.k c.D c.Ω (c.sΩ.comp c.s₀)).1 p

theorem inc_k (dc : IsogenyLatticeDictionary) (lw : PELLocalDataAtPlace c.D c.L w v) (a : LocalGL₃ v) : lw.inc a ∈ c.i.K ↔ a ∈ KLf v := by
  have hp := Rank.pos
  exact (dc c.k c.D c.i c.L w E v lw c.Ω (c.sΩ.comp c.s₀) 1 c.hn c.ht c.hm (isUnit_discriminant_generic c) le_rfl (by omega)).1 a
theorem act_k (dc : IsogenyLatticeDictionary) (lc : LevelStructureCalculus) (R : GoodReductionTowerPoints c w lw) (p : R.P) {a : LocalGL₃ v} (ha : a ∈ KLf v) :
    R.pt (R.act p a) = R.pt p :=
  lift_ext c (point_eq_of_rel_of_mem_levelGroup c lc ((inc_k dc lw a).2 ha) (R.rel p a) (R.gen p) (R.gen _)).symm

theorem pt_ex (oa : ObjAt) (lc : LevelStructureCalculus) (R : GoodReductionTowerPoints c w lw) (y : c.A.Lifts) : ∃ p, R.pt p = y := by
  obtain ⟨q, hq⟩ := lift_p c oa lc y
  obtain ⟨p, -, h⟩ := R.surj y q hq
  exact ⟨p, h⟩

section
variable {j : ℕ} (dc : IsogenyLatticeDictionary) (cp : HeckeCorrGeometricPoints) (lc : LevelStructureCalculus) (rc : RelCalc) (J : HeckeCorrespondenceScheme c.toCx w j) (R : GoodReductionTowerPoints c w lw)
  (h₁ : 1 ≤ j) (h₂ : j ≤ 2 * Rank.r)
include dc cp lc rc h₁ h₂

theorem z_ex (p : R.P) {δ : LocalGL₃ v} (hδ : δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j) :
    ∃ z, IsPt J c.sΩ (lw.inc δ) z (R.tpt p) (R.tpt (R.act p δ)) ∧ z ≫ J.c₂ = gp R p ∧
      z ≫ J.c₁ = gp R (R.act p δ) := by
  have P := cp c.toCx w j J E v lw c.Ω c.sΩ h₁ h₂ (s_inj c) δ hδ
  obtain ⟨z, hz, -⟩ := P.1 _ _ (R.rel p δ)
  obtain ⟨a, b⟩ := P.2.1 z _ _ hz
  exact ⟨z, hz, point_eq_of_rel_of_mem_levelGroup c lc c.i.K.one_mem (rel_one_self rc _) a (R.gen p), point_eq_of_rel_of_mem_levelGroup c lc c.i.K.one_mem (rel_one_self rc _) b (R.gen _)⟩

theorem same_z (p : R.P) {δ δ' : LocalGL₃ v} (hδ : δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j) (hδ' : δ' ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j) {z z' q q'}
    (hz : IsPt J c.sΩ (lw.inc δ) z (R.tpt p) q) (hz' : IsPt J c.sΩ (lw.inc δ') z' (R.tpt p) q') :
    z = z' ↔ δ⁻¹ * δ' ∈ KLf v := by
  rw [(cp c.toCx w j J E v lw c.Ω c.sΩ h₁ h₂ (s_inj c) δ hδ).2.2.2.2 δ' hδ' _ _ _ _ _ _ hz hz', ← inc_k dc lw,
    map_mul, map_inv]
  constructor
  · rintro ⟨a, ha, hr, h⟩
    obtain rfl := (rc c.k c.D c.Ω (c.sΩ.comp c.s₀)).2.2.2.2.2 c.i a _ ha hr
    simpa using h
  · exact fun h => ⟨1, c.i.K.one_mem, rel_one_self rc _, by simpa using h⟩

theorem z_all (p : R.P) (z : Sp c.Ω ⟶ J.C) (hz : z ≫ J.c₂ = gp R p) :
    ∃ δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j, IsPt J c.sΩ (lw.inc δ) z (R.tpt p) (R.tpt (R.act p δ)) ∧ z ≫ J.c₁ = gp R (R.act p δ) := by
  obtain ⟨δ₀, h₀⟩ := heckeSet_nonempty (v := v) j
  have hof : c.toCx.IsPointOfTowerPoint c.sΩ (R.tpt p) (z ≫ J.c₂) := hz ▸ R.gen p
  obtain ⟨δ, hδ, p', hI⟩ := (cp c.toCx w j J E v lw c.Ω c.sΩ h₁ h₂ (s_inj c) δ₀ h₀).2.2.2.1 z _ hof
  obtain ⟨z₁, hz₁, -, e⟩ := z_ex dc cp lc rc J R h₁ h₂ p hδ
  obtain rfl := (same_z dc cp lc rc J R h₁ h₂ p hδ hδ hz₁ hI).2 (by rw [inv_mul_cancel]; exact one_mem _)
  exact ⟨δ, hδ, hz₁, e⟩

theorem z_bij (p : R.P) : ∃ f : {δ : LocalGL₃ v ⧸ KLf v // δ.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j} → {z : Sp c.Ω ⟶ J.C // z ≫ J.c₂ = gp R p},
    Function.Bijective f ∧ ∀ d, (f d).1 ≫ J.c₁ = gp R (R.act p d.1.out) := by
  choose g hI h2 h1 using fun d : {δ : LocalGL₃ v ⧸ KLf v // δ.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j} => z_ex dc cp lc rc J R h₁ h₂ p d.2
  refine ⟨fun d => ⟨g d, h2 d⟩, ⟨fun d d' e => ?_, fun z => ?_⟩, h1⟩
  · have := (same_z dc cp lc rc J R h₁ h₂ p d.2 d'.2 (hI d) (hI d')).1 (congrArg Subtype.val e)
    exact Subtype.ext ((QuotientGroup.out_eq' _).symm.trans ((QuotientGroup.eq.2 this).trans (QuotientGroup.out_eq' _)))
  · obtain ⟨δ, hδ, hz, -⟩ := z_all dc cp lc rc J R h₁ h₂ p z.1 z.2
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (KLf v) δ
    have hm : (δ : LocalGL₃ v ⧸ KLf v).out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j := by rw [hk]; exact UnitarySimilitudeShimura.LocalHeckeLift.mul_mem_Tset_right k.2 hδ
    refine ⟨⟨_, hm⟩, Subtype.ext ((same_z dc cp lc rc J R h₁ h₂ p hm hδ (hI ⟨_, hm⟩) hz).2 ?_)⟩
    rw [hk, mul_inv_rev, inv_mul_cancel_right]
    exact inv_mem k.2

variable (co : HeckeCorrIntegralPoints) (oa : ObjAt) (T : GenericallyEtaleCorrespondence c.A) (hT : IsBaseChangeHeckeCorr J T)
include co

theorem z_int (p : R.P) {δ : LocalGL₃ v} (hδ : δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j) :
    ∃ z : Sp c.𝒪 ⟶ J.C, z ≫ J.c₂ = (R.pt p).1 ≫ c.a ∧ z ≫ J.c₁ = (R.pt (R.act p δ)).1 ≫ c.a ∧
      IsPt J c.sΩ (lw.inc δ) (spm c.𝒪.subtype ≫ z) (R.tpt p) (R.tpt (R.act p δ)) := by
  obtain ⟨z₀, hI, h2, h1⟩ := z_ex dc cp lc rc J R h₁ h₂ p hδ
  obtain ⟨z, ⟨e1, e2⟩, -⟩ := ((co c w j J E v lw h₁ h₂).2.2.2 z₀ ((R.pt p).1 ≫ c.a) (lift_f c _)).1 h2
  refine ⟨z, e2, sec_eq c ?_ ?_, e1 ▸ hI⟩
  · rw [Category.assoc, J.ov, ← Category.assoc, e2, lift_f, lift_f]
  · rw [← Category.assoc, e1]; exact h1

include hT

theorem count (p : R.P) : ∃ e : {y : Sp c.𝒪 ⟶ T.C // y ≫ T.c₂ = (R.pt p).1} ≃
    {δ : LocalGL₃ v ⧸ KLf v // δ.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j}, ∀ y, y.1 ≫ T.c₁ = (R.pt (R.act p (e y).1.out)).1 := by
  obtain ⟨e₁, he⟩ := ((co c w j J E v lw h₁ h₂).2.1 T hT).2 (R.pt p)
  obtain ⟨f, hf, h1⟩ := z_bij dc cp lc rc J R h₁ h₂ p
  refine ⟨e₁.trans (Equiv.ofBijective f hf).symm, fun y => (he y _).2 ?_⟩
  have e := h1 ((Equiv.ofBijective f hf).symm (e₁ y))
  have t : f ((Equiv.ofBijective f hf).symm (e₁ y)) = e₁ y := (Equiv.ofBijective f hf).apply_symm_apply _
  rw [t] at e
  exact e

include oa

theorem rel_iff (x' x : c.A.Pts) : T.Rel x' x ↔
    ∃ p, ∃ δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j, (R.pt p).red = x ∧ (R.pt (R.act p δ)).red = x' := by
  have hR := ((co c w j J E v lw h₁ h₂).2.1 T hT).1 x' x
  rw [hR]
  constructor
  · rintro ⟨z, e1, e2⟩
    obtain ⟨y, hy, hr⟩ := (co c w j J E v lw h₁ h₂).2.2.1 z (by rw [← Category.assoc, e2]; exact pts_s c x)
    obtain ⟨L, hL⟩ := lift_ex c (y := y ≫ J.c₂) (by rw [Category.assoc]; exact hy)
    obtain ⟨p, rfl⟩ := pt_ex oa lc R L
    obtain ⟨δ, hδ, -, h⟩ := z_all dc cp lc rc J R h₁ h₂ p (spm c.𝒪.subtype ≫ y) (by rw [Category.assoc, ← hL])
    have e : y ≫ J.c₁ = (R.pt (R.act p δ)).1 ≫ c.a := sec_eq c
      (by rw [Category.assoc, J.ov, hy, lift_f]) (by rw [← Category.assoc]; exact h)
    refine ⟨p, δ, hδ, red_eq c ?_, red_eq c ?_⟩
    · rw [hL, ← Category.assoc, hr, e2]
    · rw [← e, ← Category.assoc, hr, e1]
  · rintro ⟨p, δ, hδ, rfl, rfl⟩
    obtain ⟨z, e2, e1, -⟩ := z_int dc cp lc rc J R h₁ h₂ co p hδ
    exact ⟨spm (residue c.𝒪) ≫ z, by rw [Category.assoc, e1, lift_reduction_comp_inclusion], by rw [Category.assoc, e2, lift_reduction_comp_inclusion]⟩

theorem rep_iff (lw' : PELLocalDataAtPlace c.D c.L w v) (x' x : c.A.Pts) (u u' : NaiveModuliObject c.i c.κ) (hu : c.AtK x u) (hu' : c.AtK x' u') :
    T.Rel x' x ↔ ∃ z φ, J.Rep c.sκ z u u' φ ∧ TyL c.L w j u u' φ := by
  have hR := ((co c w j J E v lw' h₁ h₂).2.1 T hT).1 x' x
  rw [hR]
  constructor
  · rintro ⟨z, e1, e2⟩
    obtain ⟨φ, h⟩ := J.ex c.sκ z u u' (e2 ▸ hu) (e1 ▸ hu')
    exact ⟨z, φ, h, J.typ h⟩
  · rintro ⟨z, φ, h, -⟩
    exact ⟨z, at_eq c (J.at₁ h) hu', at_eq c (J.at₂ h) hu⟩
end
end IwahoriModel.ModuliPoints.InfiniteLevelPointLifts
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.AdelicLattices.LieEigenspaceSpecialisation
open _root_.IwahoriModel _root_.IwahoriModel.SG
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints KEq Nrm Ros)
open _root_.UnitaryShimuraModels.AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem isPol_polarisedObject {t : ℕ} {T : Type} [CommRing T] (x : PObj D t T) : IsPol x.ob x.cl t where
  ros b S s p q := by
    have h := (_root_.UnitaryShimuraModels.Md.rosati_iff_isRosatiFamily x.i x.inv).1 x.ros (star b) S s p q
    rw [star_star] at h
    exact h.symm
  ker T' _ _ p h := (x.ker T' p).1 ((_root_.UnitaryShimuraModels.Cl.inK_iff_pairing_eq_zero x.inv p).2 fun T'' ψ y => by
    rw [_root_.UnitaryShimuraModels.Cl.bil_comm]; exact h T'' ψ y)

theorem mult_iff {t : ℕ} {T : Type} [CommRing T] (x y : PObj D t T) (φ : Hom x.X y.X) (m : ℕ) :
    Mult x.cl y.cl φ m ↔ SameCl x.X (pb (Hom.m φ) y.L) (tp x.L m) := by
  rw [_root_.UnitaryShimuraModels.Cl.sameCl_iff (_root_.UnitaryShimuraModels.Cl.invertible_pullback _ y.inv) (_root_.UnitaryShimuraModels.Cl.invertible_tensorPower x.inv m)]
  refine forall_congr' fun S => forall_congr' fun s => forall_congr' fun p => forall_congr' fun q => ?_
  rw [_root_.UnitaryShimuraModels.Cl.cl_pullback₂ _ y.inv, _root_.UnitaryShimuraModels.Cl.bil_picPullback_eq_bil_app, _root_.UnitaryShimuraModels.Cl.cl_tensorPower x.inv, _root_.UnitaryShimuraModels.Cl.bil_nsmul]

theorem lineBundleIso_pullback_of_multiplier_one₂ {t : ℕ} {T : Type} [CommRing T] [IsNoetherianRing T] (x y : PObj D t T) (θ : Hom x.X y.X)
    (hl : IsOrderLinearHom x.i y.i θ) (hm : Mult x.cl y.cl θ 1) : LocallyIsomorphicOnBase x.X (pb (Hom.m θ) y.L) x.L := by
  have hs : SameCl x.X (pb (Hom.m θ) y.L) x.L := by
    rw [_root_.UnitaryShimuraModels.Cl.sameCl_iff (_root_.UnitaryShimuraModels.Cl.invertible_pullback _ y.inv) x.inv]
    intro S s p q
    rw [_root_.UnitaryShimuraModels.Cl.cl_pullback₂ _ y.inv, _root_.UnitaryShimuraModels.Cl.bil_picPullback_eq_bil_app]
    exact (hm S s p q).trans (one_smul _ _)
  exact ((_root_.UnitaryShimuraModels.Done.rosCalc T D.g x.X D.O x.i).2.2.2.2 (D.a : D.O) D.t₀ D.a.2 D.odd D.a_tr).1 _ _
    (_root_.UnitaryShimuraModels.Cl.invertible_pullback _ y.inv) x.inv hs (_root_.UnitaryShimuraModels.Hf.nrm_hom θ hl _ y.inv y.nrm) x.nrm

section lin
variable (L : SplitPlaceIdempotents D.O D.I) {κ : Type} [Field κ] (s : 𝓞 k →+* κ) {V : Type} [AddCommGroup V] [Module κ V]
  (E : D.O →+* Module.End κ V)

theorem E_int (n : ℤ) (v : V) : E (n : D.O) v = (n : κ) • v := by
  rw [map_intCast, Module.End.intCast_apply, Int.cast_smul_eq_zsmul]

theorem E_nat (n : ℕ) (v : V) : E (n : D.O) v = (n : κ) • v := by
  rw [map_natCast, Module.End.natCast_apply, Nat.cast_smul_eq_nsmul]

theorem l_zero (h : OvL L s) : (L.l : κ) = 0 := by
  simpa [maximalIdeal_eq_bot] using h.1

theorem s_e (h : OvL L s) (j : D.I) : s (D.τ j (L.e j)) = 1 := by
  have := h.2.2 j j
  simpa [maximalIdeal_eq_bot, sub_eq_zero] using this

theorem eig_e (h : OvL L s) (j : D.I) (v : V) :
    E D.α (E (L.e j) v) = s (D.τ j D.α) • E (L.e j) v := by
  obtain ⟨n, b, hb⟩ := L.split j D.α
  have hl := l_zero L s h
  have h1 : s (D.τ j D.α) = (n : κ) := by
    have := congrArg (fun z => s (D.τ j z)) hb
    simpa [s_e L s h j, hl] using this
  have h2 := congrArg (fun z => E z v) hb
  simp only [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply] at h2
  rw [h1, h2, E_int (κ := κ), E_nat (κ := κ), hl, zero_smul, add_zero]

theorem e_sum (h : OvL L s) (v : V) : ∑ j, E (L.e j) v = v := by
  obtain ⟨b, hb⟩ := L.e_sum
  have h2 := congrArg (fun z => E z v) hb
  simp only [map_sum, map_add, map_mul, map_one, LinearMap.add_apply, LinearMap.sum_apply,
    Module.End.mul_apply, Module.End.one_apply] at h2
  rw [h2, E_nat (κ := κ), l_zero L s h, zero_smul, add_zero]

theorem sep_s (h : IsUnit (s D.dis)) : Function.Injective fun j => s (D.τ j D.α) := by
  intro j j' e
  by_contra hne
  apply h.ne_zero
  rw [Dat.dis, map_mul, map_prod]
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_univ j'⟩) ?_
  rw [map_sub, sub_eq_zero]
  exact e

theorem eig (h : OvL L s) (hd : Function.Injective fun j => s (D.τ j D.α)) (j : D.I) (v : V) :
    E (L.e j) v = v ↔ E D.α v = s (D.τ j D.α) • v := by
  constructor
  · intro hv
    have := eig_e L s E h j v
    rwa [hv] at this
  · intro hv
    have off : ∀ j', j' ≠ j → E (L.e j') v = 0 := fun j' hj => by
      have h1 := eig_e L s E h j' v
      have h2 : E D.α (E (L.e j') v) = E (L.e j') (E D.α v) := by
        rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]
      rw [h2, hv, map_smul] at h1
      have h3 : (s (D.τ j D.α) - s (D.τ j' D.α)) • E (L.e j') v = 0 := by
        rw [sub_smul, h1, sub_self]
      exact (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 fun e => hj (hd e.symm))
    have := e_sum L s E h v
    rwa [Finset.sum_eq_single j (fun j' _ hj => off j' hj) (fun hj => (hj (Finset.mem_univ j)).elim)] at this
end lin

theorem lieAlgebraPart_eq_eigenspace (K : IwahoriModel.LocalIsogenyCalculus) (L : SplitPlaceIdempotents D.O D.I) {κ : Type} [Field κ] [IsAlgClosed κ] (s : 𝓞 k →+* κ)
    (h : OvL L s) (hd : Function.Injective fun j => s (D.τ j D.α)) (X : AbelianSchemeWithAction D.O κ D.g) (j : D.I) (d : X.X.Lie)
    (Dα : Module.End κ d.V) (hα : Lie.IsDifferentialOf d d (End.h (X.i D.α)) Dα) :
    L.LieAlgebraPart j X d = LinearMap.ker (Dα - s (D.τ j D.α) • (1 : Module.End κ d.V)) := by
  let E : D.O →+* Module.End κ d.V := (_root_.UnitaryShimuraModels.Adm.LieDifferentialRingHom d _root_.UnitaryShimuraModels.lieD_holds).comp X.i
  have hE : ∀ b, Lie.IsDifferentialOf d d (End.h (X.i b)) (E b) := fun b => _root_.UnitaryShimuraModels.Adm.isD_Dv d _root_.UnitaryShimuraModels.lieD_holds _
  have hl := l_zero L s h
  obtain ⟨X', ⟨τ⟩⟩ := (K.tw D.O D.I L D.g κ hl).1 1 X
  have hz := ((K.dz D.O D.I L D.g κ hl j X X' τ d).2.2 E hE).2
  have e : Dα = E D.α := _root_.UnitaryShimuraModels.Adm.eq_Dv_of_isD d _root_.UnitaryShimuraModels.lieD_holds _ _ hα
  ext v
  rw [hz, LinearMap.mem_ker, eig L s E h hd, e]
  simp [sub_eq_zero]

end IwahoriModel.AdelicLattices.LieEigenspaceSpecialisation

theorem IwahoriModel.SG.polarisation_of_height_rank (K : IwahoriModel.LocalIsogenyCalculus) (hH : IwahoriModel.Height) (hR : IwahoriModel.RkCalc) : IwahoriModel.SG.PolOf := by
  intro k _ _ D t T _ _
  refine ⟨IwahoriModel.AdelicLattices.LieEigenspaceSpecialisation.isPol_polarisedObject, IwahoriModel.AdelicLattices.LieEigenspaceSpecialisation.mult_iff, fun x y θ hi hl hm => ⟨hi, hl, IwahoriModel.AdelicLattices.LieEigenspaceSpecialisation.lineBundleIso_pullback_of_multiplier_one₂ x y θ hl hm⟩, ?_⟩
  intro L κ _ _ s X hs hu hk
  have hd := IwahoriModel.AdelicLattices.LieEigenspaceSpecialisation.sep_s s hu
  have hl := IwahoriModel.AdelicLattices.LieEigenspaceSpecialisation.l_zero L s hs
  have hW := fun j d Dα h => IwahoriModel.AdelicLattices.LieEigenspaceSpecialisation.lieAlgebraPart_eq_eigenspace K L s hs hd X j d Dα h
  obtain ⟨d, Dv, hD, hr⟩ := hk
  refine ⟨((hR D.O D.I L D.g κ hl X).1 d fun w => (hH D.O D.I L D.g κ w X D.g_pos D.rk)).1 fun w => ?_, hW⟩
  rw [hW w d _ (hD _)]
  have := hr w (IsLocalRing.closedPoint κ)
  rwa [Module.rankAtStalk_eq_finrank_of_free] at this

end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
open _root_.MiddleDegreeVanishing (GenericallyEtaleCorrespondence)
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open _root_.IwahoriModel.SG
namespace AmbientCorrespondenceLifts
attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc pullback.lift_snd_assoc
  IsPullback.lift_fst IsPullback.lift_snd IsPullback.lift_fst_assoc IsPullback.lift_snd_assoc
section
variable {A S B' B C T : SmallScheme₄} {a : A ⟶ S} {fA : A ⟶ B'} {fS : S ⟶ B} {b : B' ⟶ B}
  {c₁ c₂ : C ⟶ S} {bT : T ⟶ C} {t₁ t₂ : T ⟶ A}
theorem isPullback_other_leg (sq : IsPullback a fA fS b) (ov : c₁ ≫ fS = c₂ ≫ fS) (ovT : t₁ ≫ fA = t₂ ≫ fA)
    (hb : IsPullback bT t₂ c₂ a) (h1 : t₁ ≫ a = bT ≫ c₁) : IsPullback bT t₁ c₁ a := by
  have h := hb.paste_vert sq
  rw [← ov, ← ovT] at h
  exact h.of_bot h1.symm sq
theorem fin_lift (sq : IsPullback a fA fS b) (ov : c₁ ≫ fS = c₂ ≫ fS) (ovT : t₁ ≫ fA = t₂ ≫ fA)
    (hb : IsPullback bT t₂ c₂ a) (h1 : t₁ ≫ a = bT ≫ c₁) (hf : IsFinite (pullback.lift c₁ c₂ ov)) :
    IsFinite (pullback.lift t₁ t₂ ovT) := by
  let μ : pullback fA fA ⟶ pullback fS fS := pullback.lift (pullback.fst _ _ ≫ a) (pullback.snd _ _ ≫ a)
    (by simp only [Category.assoc, sq.w, pullback.condition_assoc])
  have hc : bT ≫ pullback.lift c₁ c₂ ov = pullback.lift t₁ t₂ ovT ≫ μ := by
    apply pullback.hom_ext <;> simp [μ, h1, hb.w]
  have P : IsPullback bT (pullback.lift t₁ t₂ ovT) (pullback.lift c₁ c₂ ov) μ := by
    refine ⟨⟨hc⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s => hb.lift s.fst (s.snd ≫ pullback.snd _ _) ?_) (fun s => hb.lift_fst _ _ _) ?_ ?_⟩⟩
    · have := congr($(s.condition) ≫ pullback.snd _ _)
      simpa [μ] using this
    · intro s
      have e₁ := congr($(s.condition) ≫ pullback.fst _ _)
      simp only [Category.assoc, pullback.lift_fst, μ] at e₁
      apply pullback.hom_ext
      · apply sq.hom_ext
        · simp [h1, e₁]
        · simp [ovT, pullback.condition]
      · simp
    · intro s m h₁ h₂
      apply hb.hom_ext
      · simpa using h₁
      · simp [← h₂]
  exact MorphismProperty.of_isPullback P hf
end
variable (c : Cy)
theorem specMap_algebraMap_comp_generic : spm (algebraMap c.𝒪 c.Ω) ≫ spm c.r = spm c.sΩ := by
  rw [← Spec.map_comp]; rfl
theorem eq_gen {y₁ y₂ : Sp c.𝒪 ⟶ c.S.X} (h₁ : y₁ ≫ c.S.f = y₂ ≫ c.S.f)
    (h : spm c.𝒪.subtype ≫ y₁ = spm c.𝒪.subtype ≫ y₂) : y₁ = y₂ := by
  have := c.proj.isProper
  have hu := (_root_.UnitaryShimuraModels.ReductionValuativeLifting.existsUnique_valuative_lift c.𝒪 c.fb (spm c.𝒪.subtype ≫ y₁ ≫ c.j) (y₁ ≫ c.S.f)
    (by simp [c.jf])).unique (y₁ := y₁ ≫ c.j) (y₂ := y₂ ≫ c.j)
    ⟨by simp [c.jf], by simp⟩ ⟨by simp [c.jf, h₁], by simp [reassoc_of% h]⟩
  exact (cancel_mono c.j).1 hu
theorem alg_sΩ : letI := c.sΩ.toAlgebra; Algebra.IsAlgebraic c.O₀ c.Ω := by
  let _ := c.sΩ.toAlgebra
  refine ⟨fun x => (c.alg x).of_ringHom_of_comp_eq c.sΩ.rangeRestrict (RingHom.id _)
    c.sΩ.rangeRestrict_surjective Function.injective_id ?_⟩
  rfl
variable {c} {w : c.D.I} {j : ℕ} (J : HeckeCorrespondenceScheme c.toCx w j)
theorem lift_closed (hp : IsProper J.c₂) (z : Sp c.κ ⟶ J.C) (hz : z ≫ J.c₂ ≫ c.S.f = spm c.sκ) :
    ∃ y : Sp c.𝒪 ⟶ J.C, y ≫ J.c₂ ≫ c.S.f = spm c.r ∧ spm (residue c.𝒪) ≫ y = z := by
  let _ := c.sΩ.toAlgebra
  have := J.flat
  have : LocallyOfFiniteType c.S.f := by
    have := c.proj.isProper
    rw [← c.jf]; infer_instance
  have hinj : Function.Injective c.sΩ := Subtype.val_injective.comp c.rinj
  have : FaithfulSMul c.O₀ c.Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have := alg_sΩ c
  have hg := ((_root_.UnitaryShimuraModels.clos_holds c.O₀ (FractionRing c.O₀)).2 J.C _ (J.c₂ ≫ c.S.f) _ _
    (IsPullback.of_hasPullback _ (spm (algebraMap c.O₀ (FractionRing c.O₀))))).2.1 (z (closedPoint _))
  exact _root_.UnitaryShimuraModels.specL_holds c.O₀ c.Ω c.𝒪 c.r rfl J.C (J.c₂ ≫ c.S.f) z hz hg
theorem exists_baseChangeHeckeCorr (hp : IsProper J.c₁ ∧ IsProper J.c₂) (het : ∀ (Ce : SmallScheme₄) (gC : Ce ⟶ J.C) (d : Ce ⟶ c.A.Xe),
    IsPullback gC d J.c₂ (c.A.g ≫ c.a) → IsFinite d ∧ Etale d) : ∃ T : GenericallyEtaleCorrespondence c.A, IsBaseChangeHeckeCorr J T := by
  have hb := IsPullback.of_hasPullback J.c₂ c.a
  obtain ⟨h₁, h₂⟩ := hp
  have hw : (pullback.fst J.c₂ c.a ≫ J.c₁) ≫ c.S.f = (pullback.snd J.c₂ c.a ≫ c.A.f) ≫ spm c.r := by
    simp only [Category.assoc, J.ov, ← c.sq.w]
    rw [← Category.assoc, hb.w, Category.assoc]
  have e₁ := c.sq.lift_fst _ _ hw
  have ov := c.sq.lift_snd _ _ hw
  have L := isPullback_other_leg c.sq J.ov ov hb e₁
  have Q := IsPullback.of_hasPullback (pullback.snd J.c₂ c.a) c.A.g
  obtain ⟨f, e⟩ := het _ _ _ (Q.paste_horiz hb)
  have hd : (pullback.fst (pullback.snd J.c₂ c.a) c.A.g ≫ c.sq.lift _ _ hw) ≫ c.A.f =
      (pullback.snd (pullback.snd J.c₂ c.a) c.A.g ≫ c.A.fe) ≫ spm (algebraMap c.𝒪 c.Ω) := by
    rw [Category.assoc, ov, ← Category.assoc, Q.w, Category.assoc, Category.assoc, c.A.sqe.w]
  exact ⟨{ C := _, c₁ := c.sq.lift _ _ hw, c₂ := pullback.snd J.c₂ c.a, ov := ov,
           fin := fin_lift c.sq J.ov ov hb e₁ J.fin, pr₁ := MorphismProperty.of_isPullback L h₁,
           pr₂ := MorphismProperty.of_isPullback hb h₂, Ce := _, gC := pullback.fst _ c.A.g,
           d₁ := c.A.sqe.lift _ _ hd, d₂ := pullback.snd _ c.A.g, sq₂ := Q, w₁ := c.A.sqe.lift_fst _ _ hd,
           fin₂ := f, et₂ := e }, _, hb, e₁⟩
theorem pts_f (x : c.A.Pts) : x.1 ≫ c.A.i ≫ c.A.f = spm (residue c.𝒪) := by
  rw [c.A.sqs.w, ← Category.assoc, x.2, Category.id_comp]
theorem rel_iff {T : GenericallyEtaleCorrespondence c.A} (hT : IsBaseChangeHeckeCorr J T) (x' x : c.A.Pts) : T.Rel x' x ↔
    ∃ z : Sp c.κ ⟶ J.C, z ≫ J.c₁ = x'.1 ≫ c.ia ∧ z ≫ J.c₂ = x.1 ≫ c.ia := by
  obtain ⟨b, hb, e₁⟩ := hT
  constructor
  · rintro ⟨z, h₁, h₂⟩
    exact ⟨z ≫ b, by rw [Category.assoc, ← e₁, reassoc_of% h₁], by rw [Category.assoc, hb.w, reassoc_of% h₂]⟩
  · rintro ⟨z, h₁, h₂⟩
    have hl : z ≫ J.c₂ = (x.1 ≫ c.A.i) ≫ c.a := by simpa using h₂
    refine ⟨hb.lift z _ hl, ?_, hb.lift_snd _ _ hl⟩
    apply c.sq.hom_ext
    · rw [Category.assoc, e₁, hb.lift_fst_assoc, h₁]; simp
    · rw [Category.assoc, T.ov, hb.lift_snd_assoc]; simp [pts_f]
theorem lifts_eq (hp : IsProper J.c₂) {T : GenericallyEtaleCorrespondence c.A} (hT : IsBaseChangeHeckeCorr J T) (y : c.A.Lifts) :
    ∃ e : {z : Sp c.𝒪 ⟶ T.C // z ≫ T.c₂ = y.1} ≃
        {z : Sp c.Ω ⟶ J.C // z ≫ J.c₂ = spm c.𝒪.subtype ≫ y.1 ≫ c.a},
      ∀ z (y' : c.A.Lifts), z.1 ≫ T.c₁ = y'.1 ↔ (e z).1 ≫ J.c₁ = spm c.𝒪.subtype ≫ y'.1 ≫ c.a := by
  obtain ⟨b, hb, e₁⟩ := hT
  have hz : ∀ z : {z : Sp c.𝒪 ⟶ T.C // z ≫ T.c₂ = y.1}, (z.1 ≫ b) ≫ J.c₂ = y.1 ≫ c.a := fun z => by
    rw [Category.assoc, hb.w, reassoc_of% z.2]
  let F : {z : Sp c.𝒪 ⟶ T.C // z ≫ T.c₂ = y.1} →
      {z : Sp c.Ω ⟶ J.C // z ≫ J.c₂ = spm c.𝒪.subtype ≫ y.1 ≫ c.a} :=
    fun z => ⟨spm c.𝒪.subtype ≫ z.1 ≫ b, by rw [Category.assoc, hz z]⟩
  have inj : Function.Injective F := fun z z' h => Subtype.ext (hb.hom_ext
    ((_root_.UnitaryShimuraModels.ReductionValuativeLifting.existsUnique_valuative_lift c.𝒪 J.c₂ (F z).1 (y.1 ≫ c.a) (F z).2).unique ⟨hz z, rfl⟩
      ⟨hz z', (congrArg Subtype.val h).symm⟩) (z.2.trans z'.2.symm))
  have surj : Function.Surjective F := fun u => by
    obtain ⟨y₀, ⟨h₁, h₂⟩, -⟩ := _root_.UnitaryShimuraModels.ReductionValuativeLifting.existsUnique_valuative_lift c.𝒪 J.c₂ u.1 (y.1 ≫ c.a) u.2
    exact ⟨⟨hb.lift y₀ y.1 h₁, hb.lift_snd _ _ h₁⟩, Subtype.ext (by simp [F, h₂])⟩
  refine ⟨Equiv.ofBijective F ⟨inj, surj⟩, fun z y' => ⟨fun h => ?_, fun h => ?_⟩⟩
  · change (spm c.𝒪.subtype ≫ z.1 ≫ b) ≫ J.c₁ = _
    rw [← h]; simp [e₁]
  · change (spm c.𝒪.subtype ≫ z.1 ≫ b) ≫ J.c₁ = _ at h
    have hf : z.1 ≫ T.c₁ ≫ c.A.f = y'.1 ≫ c.A.f := by
      rw [T.ov, reassoc_of% z.2, y.2, y'.2]
    refine c.sq.hom_ext (eq_gen c ?_ ?_) (by simpa using hf)
    · simp only [Category.assoc, c.sq.w]; rw [reassoc_of% hf]
    · simpa [e₁] using h
end AmbientCorrespondenceLifts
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
theorem ambEx : AmbientSchemeExists := AmbientCorrespondenceLifts.ambientSchemeExists₂
theorem heckeCorrIntegralPoints_of_proper_of_finiteEtale (hP : HeckeCorrLegsProper) (hE : HeckeCorrLegsFiniteEtale) : HeckeCorrIntegralPoints := by
  intro c w j J E _ _ v lw h1 h4
  obtain ⟨p₁, p₂⟩ := hP c.toCx w j J
  refine ⟨AmbientCorrespondenceLifts.exists_baseChangeHeckeCorr J ⟨p₁, p₂⟩ fun Ce gC d h => ?_, fun T hT => ⟨AmbientCorrespondenceLifts.rel_iff J hT, AmbientCorrespondenceLifts.lifts_eq J p₂ hT⟩,
    AmbientCorrespondenceLifts.lift_closed J p₂, fun z y _ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have pb := c.A.sqe.paste_horiz c.sq
    rw [AmbientCorrespondenceLifts.specMap_algebraMap_comp_generic] at pb
    exact hE c.toCx w j J E v lw c.Ω c.sΩ c.A.Xe Ce (c.A.g ≫ c.a) c.A.fe gC d h1 h4
      (Subtype.val_injective.comp c.rinj) pb (Or.inl h)
  · obtain ⟨z', ⟨a, b⟩, u⟩ := _root_.UnitaryShimuraModels.ReductionValuativeLifting.existsUnique_valuative_lift c.𝒪 J.c₂ z y h
    exact ⟨z', ⟨b, a⟩, fun q hq => u q ⟨hq.2, hq.1⟩⟩
  · obtain ⟨z', ⟨a, b⟩, u⟩ := _root_.UnitaryShimuraModels.ReductionValuativeLifting.existsUnique_valuative_lift c.𝒪 J.c₁ z y h
    exact ⟨z', ⟨b, a⟩, fun q hq => u q ⟨hq.2, hq.1⟩⟩
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace IwahoriModel.ModuliPoints.IsogenyCompositionLemmas
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints IsFrob)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel _root_.IwahoriModel.IsogenyCorrespondence

section
variable {R : Type} [CommRing R] {g : ℕ}

theorem comp_assoc' {X Y Z V : AbS R g} (h : Hom Z V) (f : Hom Y Z) (e : Hom X Y) :
    Hom.comp h (Hom.comp f e) = Hom.comp (Hom.comp h f) e := Hom.ext' (by simp)

theorem comp_id' {X Y : AbS R g} (f : Hom X Y) : Hom.comp f (Hom.id X) = f := Hom.ext' (Category.id_comp _)

theorem id_comp' {X Y : AbS R g} (f : Hom X Y) : Hom.comp (Hom.id Y) f = f := Hom.ext' (Category.comp_id _)

theorem app_zero' {X Y : AbS R g} {T : SmallScheme₄} (t : T ⟶ Sp R) (x : X.Pt t) : Hom.app (0 : Hom X Y) t x = 0 :=
  map_zero (Pt.res Y x.1 x.2)

theorem app_nsmul {X Y : AbS R g} (n : ℕ) (f : Hom X Y) {T : SmallScheme₄} (t : T ⟶ Sp R) (x : X.Pt t) :
    Hom.app (n • f) t x = n • Hom.app f t x := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, Hom.add_app, ih, succ_nsmul]

theorem app_id {X : AbS R g} {T : SmallScheme₄} (t : T ⟶ Sp R) (x : X.Pt t) : Hom.app (Hom.id X) t x = x :=
  Subtype.ext (Category.comp_id _)

theorem comp_nsmul {X Y Z : AbS R g} (n : ℕ) (h : Hom Y Z) (f : Hom X Y) :
    Hom.comp h (n • f) = n • Hom.comp h f := by
  induction n with
  | zero => exact Subtype.ext (map_zero (Hom.app h X.f))
  | succ n ih => rw [succ_nsmul, succ_nsmul, ← ih]; exact Subtype.ext (map_add (Hom.app h X.f) _ _)

theorem nsmul_comp {X Y Z : AbS R g} (n : ℕ) (h : Hom Y Z) (f : Hom X Y) :
    Hom.comp (n • h) f = n • Hom.comp h f := by
  apply Subtype.ext
  show Hom.app (n • h) X.f f.1 = (n • Hom.comp h f).1
  rw [app_nsmul]
  induction n with
  | zero => rfl
  | succ n ih => rw [succ_nsmul, succ_nsmul, AddSubgroup.coe_add, ← ih]; rfl

end

theorem specMap_comp₅ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (φ : A →+* B) (ψ : B →+* C) :
    spm ψ ≫ spm φ = spm (ψ.comp φ) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

section dv
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type}
  [Fintype W] {R : Type} [CommRing R] {g : ℕ}

theorem isUnitAt_mul₂ (K : LocalIsogenyCalculus) (L : SplitPlaceIdempotents O W) (w : W) {b b' : O} (h : L.IsUnitAtPlace w b) (h' : L.IsUnitAtPlace w b') :
    L.IsUnitAtPlace w (b * b') := ((K.dv O W L 0 ℤ).1 w).2.2.1 b b' h h'

theorem dividesAt_place_trans (K : LocalIsogenyCalculus) (L : SplitPlaceIdempotents O W) (w : W) {X Y₁ Y₂ Y₃ : AbelianSchemeWithAction O R g} {f₁ : Hom X.X Y₁.X}
    {f₂ : Hom X.X Y₂.X} {f₃ : Hom X.X Y₃.X} (h : L.DividesAtPlace w f₁ f₂) (h' : L.DividesAtPlace w f₂ f₃) : L.DividesAtPlace w f₁ f₃ := by
  obtain ⟨b, ρ, hb, e⟩ := h
  obtain ⟨b', ρ', hb', e'⟩ := h'
  refine ⟨b' * b, Hom.comp ρ' ρ, isUnitAt_mul₂ K L w hb' hb, ?_⟩
  have : End.h (X.i (b' * b)) = Hom.comp (End.h (X.i b')) (End.h (X.i b)) := by rw [map_mul]; rfl
  rw [this, comp_assoc', e', ← comp_assoc', e, comp_assoc']

theorem eqv_trans (K : LocalIsogenyCalculus) (L : SplitPlaceIdempotents O W) (w : W) {X Y₁ Y₂ Y₃ : AbelianSchemeWithAction O R g} {f₁ : Hom X.X Y₁.X}
    {f₂ : Hom X.X Y₂.X} {f₃ : Hom X.X Y₃.X} (h : L.Eqv w f₁ f₂) (h' : L.Eqv w f₂ f₃) : L.Eqv w f₁ f₃ :=
  ⟨dividesAt_place_trans K L w h.1 h'.1, dividesAt_place_trans K L w h'.2 h.2⟩

theorem eqv_symm {L : SplitPlaceIdempotents O W} {w : W} {X Y₁ Y₂ : AbelianSchemeWithAction O R g} {f₁ : Hom X.X Y₁.X}
    {f₂ : Hom X.X Y₂.X} (h : L.Eqv w f₁ f₂) : L.Eqv w f₂ f₁ := ⟨h.2, h.1⟩

end dv

section cy
variable (c : Cy)

theorem l_zero : (c.L.l : c.κ) = 0 := by
  rw [← map_natCast c.sκ, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff]
  exact map_nonunit c.r _ c.ov.1

theorem specialFibre_inclusion_comp_structure₂ : c.ia ≫ c.S.f = c.A.fs ≫ spm c.sκ := by
  rw [Cy.ia, Category.assoc, c.sq.w, ← Category.assoc, c.A.sqs.w, Category.assoc, specMap_comp₅]

theorem specialFibre_hom_ext₂ {Z : SmallScheme₄} (y y' : Z ⟶ c.A.Xs) (h : y ≫ c.ia = y' ≫ c.ia) (h' : y ≫ c.A.fs = y' ≫ c.A.fs) :
    y = y' := by
  refine c.A.sqs.hom_ext (c.sq.hom_ext ?_ ?_) h'
  · simpa [Cy.ia] using h
  · rw [Category.assoc, Category.assoc, c.A.sqs.w, ← Category.assoc, h', Category.assoc]

theorem pt_f {T : Type} [CommRing T] [Algebra c.κ T] (x : Sp T ⟶ c.A.Xs) (h : x ≫ c.A.fs = spm (algebraMap c.κ T)) :
    x ≫ c.ia ≫ c.S.f = spm (c.sT T) := by
  rw [specialFibre_inclusion_comp_structure₂, ← Category.assoc, h, specMap_comp₅]

end cy
end IwahoriModel.ModuliPoints.IsogenyCompositionLemmas
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace IwahoriModel.ModuliPoints.IsogenyCompositionLemmas
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints IsFrob)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel _root_.IwahoriModel.IsogenyCorrespondence

section gen
variable {R : Type} [CommRing R] {g : ℕ}

theorem specMap_algebraMap_self₃ : spm (algebraMap R R) = 𝟙 (Sp R) := by
  rw [Algebra.algebraMap_self]; exact Spec.map_id _

theorem frob_sec {X X' : AbS R g} {σ : R →+* R} {Q : ℕ} {gA : X'.A ⟶ X.A} {F : Hom X X'} (hF : IsFrob gA Q F)
    (hB : _root_.UnitaryShimuraModels.AbS.IsBC σ X X' gA) (hσ : ∀ a, σ a = a ^ Q) (x : X.Pt (𝟙 _)) (x' : X'.Pt (𝟙 _))
    (h : x'.1 ≫ gA = spm σ ≫ x.1) : Hom.app F _ x = x' := by
  have e : 𝟙 (Sp R) ≫ 𝟙 (Sp R) = spm (algebraMap R R) := by rw [specMap_algebraMap_self₃, Category.comp_id]
  have k := hF R σ (Pt.res X (𝟙 _) e x) hσ
  rw [Hom.app_res, Pt.res_val, Pt.res_val, Category.id_comp, Category.id_comp] at k
  apply Subtype.ext
  refine hB.pb.hom_ext (k.trans h.symm) ?_
  rw [(Hom.app F _ x).2, x'.2]

theorem mult_comp {X Y Z : AbS R g} {c : _root_.UnitaryShimuraModels.Cl.Pic X.A} {c' : _root_.UnitaryShimuraModels.Cl.Pic Y.A}
    {c'' : _root_.UnitaryShimuraModels.Cl.Pic Z.A} {f : Hom X Y} {h : Hom Y Z} {m n : ℕ} (hf : Mult c c' f m) (hh : Mult c' c'' h n) :
    Mult c c'' (Hom.comp h f) (n * m) := by
  intro T s x y
  rw [Hom.comp_app, Hom.comp_app, hh, hf, smul_smul]

theorem mult_tr {X Y : AbS R g} {c : _root_.UnitaryShimuraModels.Cl.Pic X.A} {c₁ c₂ : _root_.UnitaryShimuraModels.Cl.Pic Y.A} {f : Hom X Y} {m : ℕ}
    (hf : Mult c c₁ f m) (h : ∀ (T : SmallScheme₄) (s : T ⟶ Sp R) (x y : Y.Pt s), _root_.UnitaryShimuraModels.Cl.bil c₁ x y = _root_.UnitaryShimuraModels.Cl.bil c₂ x y) :
    Mult c c₂ f m := fun T s x y => by rw [← h, hf]

end gen

section obj
variable {k : Type} [Field k] [NumberField k] {D : IwahoriModel.SG.Dat k} {i : IwahoriModel.SG.Lev D}

theorem pairing_class_baseChange {T : Type} [CommRing T] [IsNoetherianRing T] {σ : T →+* T} {u v : IwahoriModel.SG.NaiveModuliObject i T}
    {gv : v.X.A ⟶ u.X.A} (hN : IsBaseChangeUpToLocallyTrivial σ u v gv) (S : SmallScheme₄) (s : S ⟶ Sp T) (x y : v.X.Pt s) :
    _root_.UnitaryShimuraModels.Cl.bil (_root_.UnitaryShimuraModels.Cl.pbc gv (pcl u)) x y = _root_.UnitaryShimuraModels.Cl.bil (pcl v) x y := by
  have h1 := (_root_.UnitaryShimuraModels.Done.clCalc T D.g D.g v.X v.X).2.1 _ _ (_root_.UnitaryShimuraModels.Cl.invertible_pullback gv u.u.pol_isInvertible)
    v.u.pol_isInvertible hN.2.2.1
  rw [_root_.UnitaryShimuraModels.Cl.sameCl_iff (_root_.UnitaryShimuraModels.Cl.invertible_pullback gv u.u.pol_isInvertible) v.u.pol_isInvertible] at h1
  rw [pcl, pcl, ← _root_.UnitaryShimuraModels.Cl.cl_pullback₂ gv u.u.pol_isInvertible (_root_.UnitaryShimuraModels.Cl.invertible_pullback gv u.u.pol_isInvertible)]
  exact h1 S s x y

end obj
end IwahoriModel.ModuliPoints.IsogenyCompositionLemmas
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace IwahoriModel.ModuliPoints.IsogenyCompositionLemmas
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints IsFrob)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel _root_.IwahoriModel.IsogenyCorrespondence

section gen
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type}
  [Fintype W] {R : Type} [CommRing R] {g : ℕ}

omit [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] in
theorem mul_add' (L : SplitPlaceIdempotents O W) (X : AbelianSchemeWithAction O R g) (a b : ℕ) :
    L.mul X (a + b) = Hom.comp (L.mul X a) (L.mul X b) := by
  rw [SplitPlaceIdempotents.mul, SplitPlaceIdempotents.mul, nsmul_comp, comp_nsmul, comp_id', smul_smul, pow_add]

omit [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] in
theorem isLinearQuasiInvertible_mul (L : SplitPlaceIdempotents O W) (X : AbelianSchemeWithAction O R g) (r : ℕ) : IsLinearQuasiInvertible (X := X) (Y := X) (L.mul X r) :=
  ⟨fun b => by rw [SplitPlaceIdempotents.mul, nsmul_comp, comp_nsmul, comp_id', id_comp'],
    Hom.id X.X, L.l ^ r, pow_pos L.prime.pos r, id_comp' _⟩

theorem dividesAt_place_refl (L : SplitPlaceIdempotents O W) (w : W) {X Y : AbelianSchemeWithAction O R g} (f : Hom X.X Y.X) (K : LocalIsogenyCalculus) : L.DividesAtPlace w f f :=
  ⟨1, Hom.id Y.X, ((K.dv O W L 0 ℤ).1 w).1, by
    rw [map_one]; exact (comp_id' f).trans (id_comp' f).symm⟩

variable [IsNoetherianRing R] [IsLocalRing R]

theorem degreeAt_of_equivAt (K : LocalIsogenyCalculus) (L : SplitPlaceIdempotents O W) (w : W) {X Y Z : AbelianSchemeWithAction O R g} {f : Hom X.X Y.X} {f' : Hom X.X Z.X}
    (hf : IsLinearQuasiInvertible f) (hf' : IsLinearQuasiInvertible f') (h : L.Eqv w f f') {d : ℕ} (hd : L.HasKernelDegreeAtPlace w f d) : L.HasKernelDegreeAtPlace w f' d := by
  obtain ⟨d', hd'⟩ := (K.dg O W L g R w X Z Y f' hf').1
  have a := ((K.dg O W L g R w X Y Z f hf).2.2.2.1 f' d d' hf' hd hd' h.1).1
  have b := ((K.dg O W L g R w X Z Y f' hf').2.2.2.1 f d' d hf hd' hd h.2).1
  rwa [le_antisymm a b]

theorem degreeAt_of_comp_right (K : LocalIsogenyCalculus) (L : SplitPlaceIdempotents O W) (w : W) {X Y Z : AbelianSchemeWithAction O R g} {f : Hom X.X Y.X} {f' : Hom Y.X Z.X}
    (hf : IsLinearQuasiInvertible f) (hf' : IsLinearQuasiInvertible f') {d d' : ℕ} (hd : L.HasKernelDegreeAtPlace w f d) (h : L.HasKernelDegreeAtPlace w (Hom.comp f' f) (d + d')) : L.HasKernelDegreeAtPlace w f' d' := by
  obtain ⟨e, he⟩ := (K.dg O W L g R w Y Z X f' hf').1
  have k := (K.dg O W L g R w X Y Z f hf).2.2.1 f' d e hf' hd he
  have := (K.dg O W L g R w X Z Z _ ((K.dv O W L g R).2.2.1 X Y Z f f' hf hf')).2.1 _ _ k h
  rwa [show e = d' by omega] at he

theorem degreeAt_comp_add (K : LocalIsogenyCalculus) (L : SplitPlaceIdempotents O W) (w : W) {X Y Z : AbelianSchemeWithAction O R g} {f : Hom X.X Y.X} {f' : Hom Y.X Z.X}
    (hf : IsLinearQuasiInvertible f) (hf' : IsLinearQuasiInvertible f') {d d' : ℕ} (hd : L.HasKernelDegreeAtPlace w f d) (hd' : L.HasKernelDegreeAtPlace w f' d') : L.HasKernelDegreeAtPlace w (Hom.comp f' f) (d + d') :=
  (K.dg O W L g R w X Y Z f hf).2.2.1 f' d d' hf' hd hd'

theorem equivAt_of_dividesAt_of_degreeAt_eq (K : LocalIsogenyCalculus) (L : SplitPlaceIdempotents O W) (w : W) {X Y Z : AbelianSchemeWithAction O R g} {f : Hom X.X Y.X} {f' : Hom X.X Z.X}
    (hf : IsLinearQuasiInvertible f) (hf' : IsLinearQuasiInvertible f') {d : ℕ} (hd : L.HasKernelDegreeAtPlace w f d) (hd' : L.HasKernelDegreeAtPlace w f' d) (h : L.DividesAtPlace w f f') : L.Eqv w f f' :=
  ⟨h, ((K.dg O W L g R w X Y Z f hf).2.2.2.1 f' d d hf' hd hd' h).2 rfl⟩

theorem degreeAt_mul_two (K : LocalIsogenyCalculus) (Ht : Height) (L : SplitPlaceIdempotents O W) (w : W) (X : AbelianSchemeWithAction O R g) (hg : 0 < g)
    (hr : Rank.r * Module.finrank ℤ O = g) : L.HasKernelDegreeAtPlace w (L.mul X 2) (2 * Rank.r + 2 * Rank.r) := by
  have h1 := Ht O W L g R w X hg hr
  rw [show (2 : ℕ) = 1 + 1 from rfl, mul_add']
  exact degreeAt_comp_add K L w (isLinearQuasiInvertible_mul L X 1) (isLinearQuasiInvertible_mul L X 1) h1 h1
end gen
end IwahoriModel.ModuliPoints.IsogenyCompositionLemmas
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace IwahoriModel.ModuliPoints.IsogenyCompositionLemmas
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints IsFrob)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel _root_.IwahoriModel.IsogenyCorrespondence _root_.IwahoriModel.SG

section side
variable (K : LocalIsogenyCalculus) (c : Cx) (w : c.D.I) {T : Type} [CommRing T] [IsNoetherianRing T]

theorem exTw (hl : (c.L.l : T) = 0) {σ : T →+* T} (hσ : ∀ a, σ a = a ^ c.L.l) {u v : NaiveModuliObject c.i T}
    {gv : v.X.A ⟶ u.X.A} (hN : IsBaseChangeUpToLocallyTrivial σ u v gv) : ∃ τ : c.L.FrobeniusTwistData₃ 1 (toAbelianSchemeWithAction u) (toAbelianSchemeWithAction v), τ.gA = gv ∧ τ.σ = σ := by
  have hσ' : ∀ a, σ a = a ^ c.L.l ^ 1 := fun a => by rw [hσ, pow_one]
  obtain ⟨F, hF, -, ⟨V, hV⟩, -⟩ := _root_.UnitaryShimuraModels.frob_holds T c.L.l 1 c.D.g σ u.X v.X gv c.L.prime hl hσ' hN.1
  exact ⟨⟨σ, hσ', gv, hN.1, hN.2.1, F, V, hF, hV⟩, rfl, rfl⟩

end side
section side2
variable (c : Cx) (w : c.D.I) {T : Type} [CommRing T] [IsNoetherianRing T] [IsLocalRing T]

theorem side (K : LocalIsogenyCalculus) (Ht : Height) (hl : (c.L.l : T) = 0) {σ : T →+* T} (hσ : ∀ a, σ a = a ^ c.L.l) {u u' v : NaiveModuliObject c.i T}
    {φ : Hom u.X u'.X} (hFT : FTy c w u u' φ) (hLv : Lvl c.L.l u u' φ) {gv : v.X.A ⟶ u.X.A} (hN : IsBaseChangeUpToLocallyTrivial σ u v gv)
    {Z' : AbelianSchemeWithAction c.D.O T c.D.g} (τ' : c.L.FrobeniusTwistData₃ 1 (toAbelianSchemeWithAction u') Z') (hτ' : τ'.σ = σ) :
    ∃ f : Hom u'.X v.X, IsLinearQuasiInvertible (X := toAbelianSchemeWithAction u') (Y := toAbelianSchemeWithAction v) f ∧
      (∃ g' : Hom v.X u'.X, Hom.comp g' f = c.L.mul (toAbelianSchemeWithAction u') 3) ∧ Mult (pcl u') (pcl v) f (c.L.l ^ 3) ∧
      c.L.Eqv w (X := toAbelianSchemeWithAction u') (Y₁ := toAbelianSchemeWithAction v) (Y₂ := toAbelianSchemeWithAction u') f (c.L.mul (toAbelianSchemeWithAction u') 2) ∧
      (∀ a, a ≠ w → a ≠ c.L.c w →
        c.L.Eqv a (X := toAbelianSchemeWithAction u') (Y₁ := toAbelianSchemeWithAction v) (Y₂ := Z') f (Hom.comp (c.L.mul Z' 1) τ'.F)) ∧
      (∀ j, c.L.l • Hom.app f _ (show u'.X.Pt (𝟙 _) from u'.u.P j) = c.L.l ^ 2 • (show v.X.Pt (𝟙 _) from v.u.P j)) ∧
      ∀ s, c.L.l • Hom.app f _ (u'.Q s) = c.L.l ^ 2 • v.Q s := by
  obtain ⟨τ, hτ, hτσ⟩ := exTw c hl hσ hN
  have hTy := hFT.1
  have hAt := hTy.toAtW
  obtain ⟨ψ, hψφ⟩ := hAt.qi
  have hψφ' : Hom.comp ψ φ = c.L.l ^ 2 • Hom.id u.X := hψφ
  have A := (K.atPlace₃ _ _ c.L c.D.g T w (toAbelianSchemeWithAction u) (toAbelianSchemeWithAction u') (toAbelianSchemeWithAction u) (pcl u) (pcl u') (pcl u)).2 1 φ hAt
  have hAψ := A.2.2.2.2.2.1 ψ hψφ
  have hQψ := ((K.atPlace₃ _ _ c.L c.D.g T w (toAbelianSchemeWithAction u') (toAbelianSchemeWithAction u) (toAbelianSchemeWithAction u') (pcl u') (pcl u) (pcl u')).2 1 ψ hAψ).1
  have TW := (K.tw _ _ c.L c.D.g T hl).2.2 1 (toAbelianSchemeWithAction u) (toAbelianSchemeWithAction v) τ
  have hQF := TW.1
  have hφψ : Hom.comp φ ψ = c.L.l ^ 2 • Hom.id u'.X :=
    ((K.dv _ _ c.L c.D.g T).2.2.2.1 (toAbelianSchemeWithAction u) (toAbelianSchemeWithAction u') φ ψ (c.L.l ^ 2) (pow_pos c.L.prime.pos 2) hAt.lin hψφ').2
  have hEq := hFT.2 (toAbelianSchemeWithAction v) τ
  have hFP : ∀ (x : u.X.Pt (𝟙 _)) (x' : v.X.Pt (𝟙 _)), x'.1 ≫ gv = spm σ ≫ x.1 → Hom.app τ.F _ x = x' :=
    fun x x' h => frob_sec τ.frob τ.bc τ.hσ x x' (by rw [hτ, hτσ]; exact h)
  have lv : ∀ (x : u.X.Pt (𝟙 _)) (q : u'.X.Pt (𝟙 _)) (x' : v.X.Pt (𝟙 _)), Hom.app φ _ x = c.L.l • q →
      x'.1 ≫ gv = spm σ ≫ x.1 → c.L.l • Hom.app (Hom.comp τ.F ψ) _ q = c.L.l ^ 2 • x' := by
    intro x q x' h1 h2
    rw [← map_nsmul, ← h1, Hom.comp_app, ← Hom.comp_app ψ φ, hψφ', app_nsmul, app_id, map_nsmul, hFP x x' h2]
  refine ⟨Hom.comp τ.F ψ, (K.dv _ _ c.L c.D.g T).2.2.1 (toAbelianSchemeWithAction u') (toAbelianSchemeWithAction u) (toAbelianSchemeWithAction v) ψ τ.F hQψ hQF, ?_, ?_, ?_, ?_,
    fun j => lv _ _ _ (hLv.1 j) (hN.2.2.2.1 j), fun s => lv _ _ _ (hLv.2 s) (hN.2.2.2.2 s)⟩
  · refine ⟨Hom.comp φ τ.V, ?_⟩
    rw [← comp_assoc', comp_assoc' τ.V, τ.VF, SplitPlaceIdempotents.mul, nsmul_comp, id_comp', comp_nsmul, hφψ, smul_smul,
      SplitPlaceIdempotents.mul, ← pow_add]
  · have hm := (TW.2.2.2.1 (pcl u)).1
    rw [hτ] at hm
    have := mult_comp hAψ.mult (mult_tr hm (pairing_class_baseChange hN))
    rw [show c.L.l ^ 3 = c.L.l ^ 1 * c.L.l ^ (2 * 1) by ring]
    exact this
  · have hQφ := A.1
    have hφ2 : c.L.HasKernelDegreeAtPlace w (X := toAbelianSchemeWithAction u) φ Rank.r := by
      have := hTy.dg
      rwa [show 2 * Rank.r - Rank.r = Rank.r by omega] at this
    have hF2 := degreeAt_of_equivAt K c.L w hQφ hQF hEq hφ2
    have h8 : c.L.HasKernelDegreeAtPlace w (X := toAbelianSchemeWithAction u) (Hom.comp ψ φ) (Rank.r + 3 * Rank.r) := by
      rw [hψφ, show Rank.r + 3 * Rank.r = 2 * Rank.r + 2 * Rank.r by omega]
      exact degreeAt_mul_two K Ht c.L w (toAbelianSchemeWithAction u) c.D.g_pos c.D.rk
    have hψ6 := degreeAt_of_comp_right K c.L w hQφ hQψ hφ2 h8
    have hf8 := degreeAt_comp_add K c.L w hQψ hQF hψ6 hF2
    obtain ⟨b, ρ, hb, e⟩ := hEq.1
    have hdv : c.L.DividesAtPlace w (X := toAbelianSchemeWithAction u') (Y₁ := toAbelianSchemeWithAction u') (Y₂ := toAbelianSchemeWithAction v) (c.L.mul (toAbelianSchemeWithAction u') 2) (Hom.comp τ.F ψ) :=
      ⟨b, ρ, hb, by rw [← comp_assoc', hQψ.1 b, comp_assoc', e, ← comp_assoc', hφψ]⟩
    exact eqv_symm (equivAt_of_dividesAt_of_degreeAt_eq K c.L w (isLinearQuasiInvertible_mul c.L (toAbelianSchemeWithAction u') 2)
      ((K.dv _ _ c.L c.D.g T).2.2.1 (toAbelianSchemeWithAction u') (toAbelianSchemeWithAction u) (toAbelianSchemeWithAction v) ψ τ.F hQψ hQF)
      (degreeAt_mul_two K Ht c.L w (toAbelianSchemeWithAction u') c.D.g_pos c.D.rk)
      (by rw [show 2 * Rank.r + 2 * Rank.r = 3 * Rank.r + Rank.r by omega]; exact hf8) hdv)
  · intro a ha hc
    have TW' := (K.tw _ _ c.L c.D.g T hl).2.2 1 (toAbelianSchemeWithAction u') Z' τ'
    have M8 := TW'.2.2.2.2.2.2.2 (toAbelianSchemeWithAction u) (toAbelianSchemeWithAction v) τ
    obtain ⟨ψ', hM⟩ := M8.1 ψ
    have hC := (M8.2.2 ψ ψ' hM).1
    have hO' : IsActionBaseChange σ (toAbelianSchemeWithAction u') Z' τ'.gA := ⟨hτ' ▸ τ'.bc, τ'.lin⟩
    have hO : IsActionBaseChange σ (toAbelianSchemeWithAction u) (toAbelianSchemeWithAction v) gv := ⟨hN.1, hN.2.1⟩
    have BC := ((K.bc _ _ c.L c.D.g T T σ).2 (toAbelianSchemeWithAction u') (toAbelianSchemeWithAction u) (toAbelianSchemeWithAction u') Z' (toAbelianSchemeWithAction v) Z' τ'.gA gv τ'.gA
      hO' hO hO').2.2 ψ ψ' (by rw [← hτ]; exact hM)
    have hQψ' := BC.2.1 hQψ
    have hoff := (BC.2.2.2.2.1 w 1 _ _ hAψ).off a ha hc
    have DV := (K.dv _ _ c.L c.D.g T).2.2.2.2.2
    have hQm := isLinearQuasiInvertible_mul c.L Z' 1
    rw [hC]
    exact ⟨((DV a Z' (toAbelianSchemeWithAction v) Z' ψ' _ hQψ' hQm.1).2.1 (toAbelianSchemeWithAction u') τ'.F TW'.1).2 hoff.1,
      ((DV a Z' Z' (toAbelianSchemeWithAction v) _ ψ' hQm hQψ'.1).2.1 (toAbelianSchemeWithAction u') τ'.F TW'.1).2 hoff.2⟩
end side2
end IwahoriModel.ModuliPoints.IsogenyCompositionLemmas
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace IwahoriModel.ModuliPoints.IsogenyCompositionLemmas
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints IsFrob)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel _root_.IwahoriModel.IsogenyCorrespondence _root_.IwahoriModel.SG

theorem combine (K : LocalIsogenyCalculus) (Ht : Height) (c : Cx) (w : c.D.I) {T : Type} [CommRing T] [IsNoetherianRing T]
    [IsLocalRing T] (hl : (c.L.l : T) = 0) {σ : T →+* T} (hσ : ∀ a, σ a = a ^ c.L.l) {u₁ u₂ u' v₁ v₂ : NaiveModuliObject c.i T}
    {φ₁ : Hom u₁.X u'.X} {φ₂ : Hom u₂.X u'.X} (h₁ : FTy c w u₁ u' φ₁) (h₂ : FTy c w u₂ u' φ₂)
    (hL₁ : Lvl c.L.l u₁ u' φ₁) (hL₂ : Lvl c.L.l u₂ u' φ₂) {g₁ : v₁.X.A ⟶ u₁.X.A} {g₂ : v₂.X.A ⟶ u₂.X.A}
    (hN₁ : IsBaseChangeUpToLocallyTrivial σ u₁ v₁ g₁) (hN₂ : IsBaseChangeUpToLocallyTrivial σ u₂ v₂ g₂) (hP₁ : IsPol (toAbelianSchemeWithAction v₁) (pcl v₁) c.i.t)
    (hP₂ : IsPol (toAbelianSchemeWithAction v₂) (pcl v₂) c.i.t) :
    ∃ θ : Hom v₁.X v₂.X, IsIso (Hom.m θ) ∧ IsOrderLinearHom v₁.ι v₂.ι θ ∧ Mult (pcl v₁) (pcl v₂) θ 1 ∧
      Lvl (c.L.l ^ 2) v₁ v₂ (c.L.l ^ 2 • θ) := by
  obtain ⟨Z', ⟨τ'⟩⟩ := (K.tw _ _ c.L c.D.g T hl).1 1 (toAbelianSchemeWithAction u')
  have hτ' : τ'.σ = σ := RingHom.ext fun a => by rw [τ'.hσ, hσ, pow_one]
  obtain ⟨f₁, hQ₁, ⟨k₁, hk₁⟩, hM₁, hw₁, ho₁, hj₁, hs₁⟩ := side c w K Ht hl hσ h₁ hL₁ hN₁ τ' hτ'
  obtain ⟨f₂, hQ₂, ⟨k₂, hk₂⟩, hM₂, hw₂, ho₂, hj₂, hs₂⟩ := side c w K Ht hl hσ h₂ hL₂ hN₂ τ' hτ'
  have hIso := ((K.fw _ _ c.L c.D.g T w 3 c.i.t (toAbelianSchemeWithAction u') (toAbelianSchemeWithAction v₁) (toAbelianSchemeWithAction v₂) (pcl u') (pcl v₁) (pcl v₂) f₁ f₂
    c.ht hP₁ hP₂).1 k₁ k₂ hQ₁.1 hQ₂.1 hk₁ hk₂ hM₁ hM₂).2 (fun a => by
      by_cases ha : a = w
      · subst ha; exact Or.inl (eqv_trans K c.L a hw₁ (eqv_symm hw₂))
      by_cases hc : a = c.L.c w
      · subst hc; rw [c.L.cc]; exact Or.inr (eqv_trans K c.L w hw₁ (eqv_symm hw₂))
      · exact Or.inl (eqv_trans K c.L a (ho₁ a ha hc) (eqv_symm (ho₂ a ha hc))))
  obtain ⟨θ, hI, hO, hM, hC⟩ := hIso
  refine ⟨θ, hI, hO, hM, fun j => ?_, fun s => ?_⟩
  · rw [app_nsmul, ← map_nsmul, ← hj₁ j, ← hj₂ j, map_nsmul, ← Hom.comp_app, hC]
  · rw [app_nsmul, ← map_nsmul, ← hs₁ s, ← hs₂ s, map_nsmul, ← Hom.comp_app, hC]

end IwahoriModel.ModuliPoints.IsogenyCompositionLemmas
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace IwahoriModel.ModuliPoints.IsogenyCompositionLemmas
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints IsFrob)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel _root_.IwahoriModel.IsogenyCorrespondence

section cor
variable {κ : Type} [Field κ] {T : Type} [CommRing T] [Algebra κ T] (π : T →ₐ[κ] κ) {g : ℕ}
  {X : AbS T g} {X₀ : AbS κ g} {a : X₀.A ⟶ X.A} (hB : IsBC π.toRingHom X X₀ a)
  {A : Type} [CommRing A] [Algebra κ A] [Algebra T A] (hA : algebraMap T A = (algebraMap κ A).comp π.toRingHom)
include hA

theorem specMap_algebraMap_comp_algHom : spm (algebraMap κ A) ≫ spm π.toRingHom = spm (algebraMap T A) := by rw [specMap_comp₅, hA]

include hB
theorem cor_ex (x : X.P A) : ∃ x₀ : X₀.P A, x₀.1 ≫ a = x.1 :=
  ⟨⟨hB.pb.lift x.1 (spm (algebraMap κ A)) (by rw [x.2, specMap_algebraMap_comp_algHom π hA]), hB.pb.lift_snd _ _ _⟩, hB.pb.lift_fst _ _ _⟩

omit hA in
theorem cor_inj {x₀ y₀ : X₀.P A} {x : X.P A} (h : x₀.1 ≫ a = x.1) (h' : y₀.1 ≫ a = x.1) : x₀ = y₀ :=
  Subtype.ext (hB.pb.hom_ext (h.trans h'.symm) (x₀.2.trans y₀.2.symm))

theorem cor_zero : (0 : X₀.P A).1 ≫ a = (0 : X.P A).1 := by
  obtain ⟨e, he⟩ := _root_.UnitaryShimuraModels.bcPt_holds T κ π.toRingHom g X X₀ a hB (Sp A) (spm (algebraMap κ A))
  have h1 := he 0
  rw [map_zero] at h1
  rw [← h1, _root_.UnitaryShimuraModels.Cl.zero_val, _root_.UnitaryShimuraModels.Cl.zero_val, specMap_algebraMap_comp_algHom π hA]

theorem cor_eq_zero {x₀ : X₀.P A} {x : X.P A} (h : x₀.1 ≫ a = x.1) : x₀ = 0 ↔ x = 0 :=
  ⟨fun h0 => Subtype.ext (by rw [← h, h0, cor_zero π hB hA]),
    fun h0 => cor_inj π hB h (by rw [cor_zero π hB hA, h0])⟩

omit hA in
theorem cor_nsmul (n : ℕ) {x₀ : X₀.P A} {x : X.P A} (h : x₀.1 ≫ a = x.1) : (n • x₀).1 ≫ a = (n • x).1 := by
  obtain ⟨bh, hb⟩ := _root_.UnitaryShimuraModels.bcHom_holds T κ π.toRingHom g g X X₀ a X X₀ a hB hB
  have hid : bh (Hom.id X) = Hom.id X₀ :=
    ((hb (Hom.id X)).2 (Hom.id X₀) (show 𝟙 _ ≫ a = a ≫ 𝟙 _ by rw [Category.id_comp, Category.comp_id])).symm
  have key := (hb (n • Hom.id X)).1
  rw [map_nsmul, hid] at key
  rw [← app_id _ x₀, ← app_nsmul, ← app_id _ x, ← app_nsmul, Hom.app_val, Hom.app_val, Category.assoc, key,
    ← Category.assoc, h]

end cor
end IwahoriModel.ModuliPoints.IsogenyCompositionLemmas
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace IwahoriModel.ModuliPoints.IsogenyCompositionLemmas
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints IsFrob)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel _root_.IwahoriModel.IsogenyCorrespondence

section ring
variable {κ : Type} [Field κ] {T : Type} [CommRing T] [Algebra κ T] (π : T →ₐ[κ] κ)

theorem noeth_T [Module.Finite κ T] : IsNoetherianRing T := isNoetherian_of_isNoetherianRing_of_finite κ T |> fun h =>
  isNoetherian_of_tower κ h

theorem pi_alg (c : κ) : π (algebraMap κ T c) = c := π.commutes c

theorem pi_surj : Function.Surjective π := fun c => ⟨algebraMap κ T c, pi_alg π c⟩

variable [IsLocalRing T]

theorem ker_pi (t : T) : π t = 0 ↔ t ∈ maximalIdeal T := by
  have : (RingHom.ker π.toRingHom).IsMaximal := RingHom.ker_isMaximal_of_surjective _ (pi_surj π)
  rw [← IsLocalRing.eq_maximalIdeal this]; rfl

theorem unit_of_pi {t : T} (h : π t ≠ 0) : IsUnit t := by
  by_contra k
  exact h ((ker_pi π t).2 k)

theorem nil_T [Module.Finite κ T] : ∃ N : ℕ, maximalIdeal T ^ N = ⊥ := by
  have : IsArtinianRing T := IsArtinianRing.of_finite κ T
  have h := IsArtinianRing.isNilpotent_jacobson_bot (R := T)
  rwa [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at h

theorem alg_eq {A : Type} [CommRing A] [Algebra κ A] [Algebra T A] [IsScalarTower κ T A]
    (hk : ∀ t ∈ maximalIdeal T, algebraMap T A t = 0) :
    algebraMap T A = (algebraMap κ A).comp π.toRingHom := by
  ext t
  have h : t - algebraMap κ T (π t) ∈ maximalIdeal T := (ker_pi π _).1 (by simp [pi_alg])
  have := hk _ h
  rw [map_sub, sub_eq_zero] at this
  rw [this, ← IsScalarTower.algebraMap_apply]; rfl

end ring

section kw
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents O W) {κ : Type} [Field κ] {T : Type}
  [CommRing T] [Algebra κ T] (π : T →ₐ[κ] κ) {g : ℕ} {A : Type} [CommRing A] [Algebra κ A] [Algebra T A]
  (hA : algebraMap T A = (algebraMap κ A).comp π.toRingHom)
include hA

theorem primary_of_actionBaseChange {X : AbelianSchemeWithAction O T g} {X₀ : AbelianSchemeWithAction O κ g} {a : X₀.X.A ⟶ X.X.A} (hX : IsActionBaseChange π.toRingHom X X₀ a) (w : W)
    {x₀ : X₀.X.P A} {x : X.X.P A} (h : x₀.1 ≫ a = x.1) (hp : L.IsPrimaryPoint X w x) : L.IsPrimaryPoint X₀ w x₀ := by
  obtain ⟨n, h1, h2⟩ := hp
  refine ⟨n, (cor_eq_zero π hX.bc hA (cor_nsmul π hX.bc _ h)).2 h1, (cor_eq_zero π hX.bc hA ?_).2 h2⟩
  show (x₀.1 ≫ Hom.m (End.h (X₀.i _))) ≫ a = x.1 ≫ Hom.m _
  rw [Category.assoc, hX.lin, ← Category.assoc, h]

theorem kernelAt_of_baseChange {X Y : AbelianSchemeWithAction O T g} {X₀ Y₀ : AbelianSchemeWithAction O κ g} {a : X₀.X.A ⟶ X.X.A} {b : Y₀.X.A ⟶ Y.X.A}
    (hX : IsActionBaseChange π.toRingHom X X₀ a) (hY : IsActionBaseChange π.toRingHom Y Y₀ b) {f : Hom X.X Y.X} {f₀ : Hom X₀.X Y₀.X}
    (hf : Hom.m f₀ ≫ b = a ≫ Hom.m f) (w : W) {x₀ : X₀.X.P A} {x : X.X.P A} (h : x₀.1 ≫ a = x.1)
    (hk : L.KernelAtPlace w f A x) : L.KernelAtPlace w f₀ A x₀ :=
  ⟨(cor_eq_zero π hY.bc hA (by rw [Hom.app_val, Hom.app_val, Category.assoc, hf, ← Category.assoc, h])).2 hk.1,
    primary_of_actionBaseChange L π hA hX w h hk.2⟩

theorem kernelAt_mul_one_of_baseChange {X : AbelianSchemeWithAction O T g} {X₀ : AbelianSchemeWithAction O κ g} {a : X₀.X.A ⟶ X.X.A} (hX : IsActionBaseChange π.toRingHom X X₀ a) (w : W)
    {x₀ : X₀.X.P A} {x : X.X.P A} (h : x₀.1 ≫ a = x.1) (hk : L.KernelAtPlace w (L.mul X 1) A x) :
    L.KernelAtPlace w (L.mul X₀ 1) A x₀ := by
  refine ⟨?_, primary_of_actionBaseChange L π hA hX w h hk.2⟩
  have := hk.1
  rw [SplitPlaceIdempotents.mul, app_nsmul, app_id] at this ⊢
  exact (cor_eq_zero π hX.bc hA (cor_nsmul π hX.bc _ h)).2 this

end kw
end IwahoriModel.ModuliPoints.IsogenyCompositionLemmas
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace IwahoriModel.ModuliPoints.IsogenyCompositionLemmas
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints IsFrob)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel _root_.IwahoriModel.IsogenyCorrespondence

section pmap
variable {R : Type} [CommRing R] {g : ℕ} {X : AbS R g} {A B C : Type} [CommRing A] [Algebra R A] [CommRing B]
  [Algebra R B] [CommRing C] [Algebra R C]

theorem pmap_val (h : A →ₐ[R] B) (x : X.P A) : (P.map X h x).1 = spm h.toRingHom ≫ x.1 := rfl

theorem pmap_id (x : X.P A) : P.map X (AlgHom.id R A) x = x := by
  apply Subtype.ext
  rw [pmap_val]
  have : spm (AlgHom.id R A).toRingHom = 𝟙 _ := Spec.map_id _
  rw [this, Category.id_comp]

theorem pmap_comp (h₂ : B →ₐ[R] C) (h₁ : A →ₐ[R] B) (x : X.P A) :
    P.map X (h₂.comp h₁) x = P.map X h₂ (P.map X h₁ x) := by
  apply Subtype.ext
  rw [pmap_val, pmap_val, pmap_val, ← Category.assoc, IwahoriModel.ModuliPoints.IsogenyCompositionLemmas.specMap_comp₅]
  rfl

theorem app_pmap {g' : ℕ} {Y : AbS R g'} (f : Hom X Y) (h : A →ₐ[R] B) (x : X.P A) :
    Hom.app f _ (P.map X h x) = P.map Y h (Hom.app f _ x) := Hom.app_res _ _ _ _

theorem surj_of_univ {xw : X.P A} {xF : X.P B} [Module.Finite R B] (q : A →ₐ[R] B)
    (inj : ∀ (Z : Type) [CommRing Z] [Algebra R Z] (h h' : B →ₐ[R] Z), P.map X h xF = P.map X h' xF → h = h')
    (hq : P.map X q xw = xF) : Function.Surjective q := by
  have hE : Epi (CommRingCat.ofHom q.toRingHom) := ⟨fun {Z} g₁ g₂ e => by
    let _ : Algebra R Z := (g₁.hom.comp (algebraMap R B)).toAlgebra
    have e' : ∀ y, g₁.hom (q y) = g₂.hom (q y) := fun y => congr(($e).hom y)
    let a₁ : B →ₐ[R] Z := { g₁.hom with commutes' := fun r => rfl }
    have c₂ : ∀ r, g₂.hom (algebraMap R B r) = algebraMap R Z r := fun r => by
      show g₂.hom (algebraMap R B r) = g₁.hom (algebraMap R B r)
      rw [← q.commutes r]; exact (e' _).symm
    let a₂ : B →ₐ[R] Z := { g₂.hom with commutes' := c₂ }
    have hc : a₁.comp q = a₂.comp q := AlgHom.ext e'
    have h12 : a₁ = a₂ := inj Z a₁ a₂ (by rw [← hq, ← pmap_comp, ← pmap_comp, hc])
    ext y
    exact congr($h12 y)⟩
  have hf : (CommRingCat.ofHom q.toRingHom).hom.Finite := by
    refine RingHom.Finite.of_comp_finite (f := algebraMap R A) ?_
    have : (CommRingCat.ofHom q.toRingHom).hom.comp (algebraMap R A) = algebraMap R B := q.comp_algebraMap
    rw [this]
    exact RingHom.finite_algebraMap.2 inferInstance
  exact RingHom.surjective_of_epi_of_finite _ hf

theorem inf_le_mul (q : A →ₐ[R] B) (hs : Function.Surjective q) [Module.Projective R B] (m : Ideal R) :
    m.map (algebraMap R A) ⊓ RingHom.ker q ≤ m.map (algebraMap R A) * RingHom.ker q := by
  obtain ⟨s, hs'⟩ := Module.projective_lifting_property q.toLinearMap LinearMap.id hs
  have hq : ∀ z, q (s z) = z := fun z => congr($hs' z)
  let Pj : A →ₗ[R] A := LinearMap.id - s ∘ₗ q.toLinearMap
  have hPI : ∀ z, Pj z ∈ RingHom.ker q := fun z => by
    simp [Pj, RingHom.mem_ker, hq]
  rintro y ⟨hyJ, hyI⟩
  have hy : y ∈ m • (⊤ : Submodule R A) := by rw [Ideal.smul_top_eq_map]; exact hyJ
  have h2 : Pj y ∈ (m • (⊤ : Submodule R A)).map Pj := Submodule.mem_map_of_mem hy
  rw [Submodule.map_smul''] at h2
  have hPy : Pj y = y := by
    have : q y = 0 := hyI
    simp [Pj, this]
  rw [hPy] at h2
  have h3 : m • (⊤ : Submodule R A).map Pj ≤ (m.map (algebraMap R A) * RingHom.ker q).restrictScalars R := by
    refine Submodule.smul_le.2 fun c hc z hz => ?_
    obtain ⟨z', -, rfl⟩ := hz
    rw [Submodule.restrictScalars_mem, Algebra.smul_def]
    exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hc) (hPI z')
  exact h3 h2

end pmap
end IwahoriModel.ModuliPoints.IsogenyCompositionLemmas
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace IwahoriModel.ModuliPoints.IsogenyCompositionLemmas
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints IsFrob)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel _root_.IwahoriModel.IsogenyCorrespondence

section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {T : Type} [CommRing T] [IsLocalRing T] [Algebra κ T]
  [Module.Finite κ T] (π : T →ₐ[κ] κ)

theorem loc_kill (K : LocalIsogenyCalculus) (NC : NilCalc) (w : W) (X X' : AbelianSchemeWithAction O T g) (X₀ : AbelianSchemeWithAction O κ g) (a : X₀.X.A ⟶ X.X.A)
    (τ : L.FrobeniusTwistData₃ 1 X X') (hl : (L.l : κ) = 0) (hX : IsActionBaseChange π.toRingHom X X₀ a) (hRk : L.HasHeightAndDimension X₀) (hOrd : L.IsOrdinaryAtPlace₂ w X₀)
    {Bw BF : Type} [CommRing Bw] [Algebra T Bw] [Module.Finite T Bw] [CommRing BF] [Algebra T BF]
    (xw : X.X.P Bw) (xF : X.X.P BF)
    (Uw : ∀ (A : Type) [CommRing A] [Algebra T A] (x : X.X.P A),
      L.KernelAtPlace w (L.mul X 1) A x ↔ ∃ h : Bw →ₐ[T] A, P.map X.X h xw = x)
    (Iw : ∀ (A : Type) [CommRing A] [Algebra T A] (h h' : Bw →ₐ[T] A), P.map X.X h xw = P.map X.X h' xw → h = h')
    (UF : ∀ (A : Type) [CommRing A] [Algebra T A] (x : X.X.P A),
      L.KernelAtPlace w τ.F A x ↔ ∃ h : BF →ₐ[T] A, P.map X.X h xF = x)
    (q : Bw →ₐ[T] BF) (hq : P.map X.X q xw = xF) (ε : Bw →ₐ[T] T) (hε : P.map X.X ε xw = 0) (y : Bw) (hy : q y = 0) :
    ∃ t : Bw, π (ε t) ≠ 0 ∧ t * y ∈ (maximalIdeal T).map (algebraMap T Bw) := by
  have hlT : (L.l : T) = 0 := by rw [← map_natCast (algebraMap κ T), hl, map_zero]
  haveI := noeth_T (κ := κ) (T := T)
  letI iκ : Algebra κ Bw := ((algebraMap T Bw).comp (algebraMap κ T)).toAlgebra
  haveI : IsScalarTower κ T Bw := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Module.Finite κ Bw := Module.Finite.trans T Bw
  set J : Ideal Bw := (maximalIdeal T).map (algebraMap T Bw) with hJ
  let χ : Bw →+* κ := π.toRingHom.comp ε.toRingHom
  have hχ1 : ∀ c : T, χ (algebraMap T Bw c) = π c := fun c => by
    show π (ε (algebraMap T Bw c)) = π c
    rw [ε.commutes]; rfl
  have hχJ : ∀ b ∈ J, χ b = 0 := by
    have : J ≤ RingHom.ker χ := Ideal.map_le_iff_le_comap.2 fun c hc => by
      show χ (algebraMap T Bw c) = 0
      rw [hχ1]; exact (ker_pi π c).2 hc
    exact fun b hb => this hb
  let χb : (Bw ⧸ J) →+* κ := Ideal.Quotient.lift J χ hχJ
  have hχb : ∀ b, χb (Ideal.Quotient.mk J b) = χ b := fun b => Ideal.Quotient.lift_mk J χ hχJ
  have hχs : Function.Surjective χb := fun c => ⟨Ideal.Quotient.mk J (algebraMap T Bw (algebraMap κ T c)), by
    rw [hχb, hχ1, pi_alg]⟩
  let 𝔫 : Ideal (Bw ⧸ J) := RingHom.ker χb
  haveI h𝔫 : 𝔫.IsMaximal := RingHom.ker_isMaximal_of_surjective χb hχs
  haveI : 𝔫.IsPrime := h𝔫.isPrime
  let A₀ := Localization.AtPrime 𝔫
  haveI : IsArtinianRing (Bw ⧸ J) := IsArtinianRing.of_finite κ _
  have hsurj : Function.Surjective (algebraMap (Bw ⧸ J) A₀) := IsArtinianRing.localization_surjective 𝔫.primeCompl A₀
  haveI : Module.Finite κ A₀ :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom κ (Bw ⧸ J) A₀).toLinearMap hsurj
  have hk : ∀ t ∈ maximalIdeal T, algebraMap T A₀ t = 0 := fun t ht => by
    have e : algebraMap T (Bw ⧸ J) t = Ideal.Quotient.mk J (algebraMap T Bw t) := rfl
    rw [IsScalarTower.algebraMap_apply T (Bw ⧸ J) A₀, e,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ht), map_zero]
  have hA := alg_eq π hk
  let ι₀ : Bw →ₐ[T] A₀ := (IsScalarTower.toAlgHom T (Bw ⧸ J) A₀).comp (Ideal.Quotient.mkₐ T J)
  have hι : ∀ b, ι₀ b = algebraMap (Bw ⧸ J) A₀ (Ideal.Quotient.mk J b) := fun b => rfl
  let xA : X.X.P A₀ := P.map X.X ι₀ xw
  have hKW : L.KernelAtPlace w (L.mul X 1) A₀ xA := (Uw A₀ xA).2 ⟨ι₀, rfl⟩
  obtain ⟨x₀, hx₀⟩ := cor_ex π hX.bc hA xA
  have hK₀ := kernelAt_mul_one_of_baseChange L π hA hX w hx₀ hKW
  have hun : ∀ s : 𝔫.primeCompl, IsUnit (χb s) := fun s => isUnit_iff_ne_zero.2 s.2
  let ρr : A₀ →+* κ := IsLocalization.lift hun
  have hρ : ∀ b, ρr (algebraMap (Bw ⧸ J) A₀ b) = χb b := fun b => IsLocalization.lift_eq hun b
  have hρc : ∀ c : κ, ρr (algebraMap κ A₀ c) = c := fun c => by
    rw [IsScalarTower.algebraMap_apply κ (Bw ⧸ J) A₀, hρ]
    have e : algebraMap κ (Bw ⧸ J) c = Ideal.Quotient.mk J (algebraMap T Bw (algebraMap κ T c)) := rfl
    rw [e, hχb, hχ1, pi_alg]
  let ρ : A₀ →ₐ[κ] κ := { ρr with commutes' := hρc }
  letI iT : Algebra T κ := π.toRingHom.toAlgebra
  have hAκ : algebraMap T κ = (algebraMap κ κ).comp π.toRingHom := rfl
  let πA : T →ₐ[T] κ := Algebra.ofId T κ
  have hred : P.map X₀.X ρ x₀ = 0 := by
    refine (cor_eq_zero π hX.bc hAκ (x := P.map X.X (πA.comp ε) xw) ?_).2 ?_
    · have e : ρ.toRingHom.comp ι₀.toRingHom = (πA.comp ε).toRingHom := RingHom.ext fun b => by
        show ρr (ι₀ b) = π (ε b)
        rw [hι, hρ, hχb]; rfl
      rw [pmap_val, Category.assoc, hx₀, pmap_val, pmap_val, ← Category.assoc, IwahoriModel.ModuliPoints.IsogenyCompositionLemmas.specMap_comp₅, e]
    · rw [pmap_comp, hε, map_zero]
  obtain ⟨X₀'', ⟨τ₀⟩⟩ := (K.tw O W L g κ hl).1 1 X₀
  obtain ⟨⟨d⟩, -⟩ := _root_.UnitaryShimuraModels.lieEx_holds κ g X₀''.X
  have hF₀ := ((NC O W L g κ hl w X₀ hRk).2.1 X₀'' τ₀ d).2.2.2 hOrd A₀ x₀ ρ hK₀ hred
  have BC := K.bc O W L g T κ π.toRingHom
  obtain ⟨X'₀, b', hb'⟩ := BC.1 X'
  obtain ⟨e', he', -, hFe, -⟩ := (BC.2 X X' X X₀ X'₀ X₀ a b' a hX hb' hX).2.1 hlT 1 τ X₀'' τ₀
  have hFx : Hom.app τ.F _ xA = 0 := (cor_eq_zero π he'.bc hA (by
    rw [Hom.app_val, Hom.app_val, Category.assoc, hFe, ← Category.assoc, hx₀])).1 hF₀
  obtain ⟨k, hk'⟩ := (UF A₀ xA).1 ⟨hFx, hKW.2⟩
  have hι' : ι₀ = k.comp q := Iw A₀ _ _ (by
    show xA = P.map X.X (k.comp q) xw
    rw [pmap_comp k q, hq, hk'])
  have hy0 : algebraMap (Bw ⧸ J) A₀ (Ideal.Quotient.mk J y) = 0 := by
    rw [← hι, hι']
    show k (q y) = 0
    rw [hy, map_zero]
  obtain ⟨⟨m, hm⟩, hm0⟩ := (IsLocalization.map_eq_zero_iff 𝔫.primeCompl A₀ _).1 hy0
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective m
  refine ⟨t, fun h => hm ?_, Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_mul]; exact hm0)⟩
  show χb _ = 0
  rw [hχb]; exact h

end
end IwahoriModel.ModuliPoints.IsogenyCompositionLemmas
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace IwahoriModel.ModuliPoints.IsogenyCompositionLemmas
open _root_.DerivedPatching.IsogenyCompositionLemmas (exists_kill)
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints IsFrob)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel _root_.IwahoriModel.IsogenyCorrespondence

section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {T : Type} [CommRing T] [IsLocalRing T] [Algebra κ T]
  [Module.Finite κ T] (π : T →ₐ[κ] κ)

theorem ordConn (K : LocalIsogenyCalculus) (NC : NilCalc) (w : W) (X X' : AbelianSchemeWithAction O T g) (X₀ : AbelianSchemeWithAction O κ g) (a : X₀.X.A ⟶ X.X.A)
    (τ : L.FrobeniusTwistData₃ 1 X X') (hl : (L.l : κ) = 0) (hX : IsActionBaseChange π.toRingHom X X₀ a) (hRk : L.HasHeightAndDimension X₀) (hOrd : L.IsOrdinaryAtPlace₂ w X₀)
    (A : Type) [CommRing A] [Algebra T A] (x : X.X.P A) (hx : L.KernelAtPlace w (L.mul X 1) A x)
    (hred : ∀ M : Ideal A, M.IsMaximal → P.map X.X (Ideal.Quotient.mkₐ T M) x = 0) : Hom.app τ.F _ x = 0 := by
  have hlT : (L.l : T) = 0 := by rw [← map_natCast (algebraMap κ T), hl, map_zero]
  have := noeth_T (κ := κ) (T := T)
  have hQF := ((K.tw O W L g T hlT).2.2 1 X X' τ).1
  obtain ⟨d, hd⟩ := (K.dg O W L g T w X X X (L.mul X 1) (isLinearQuasiInvertible_mul L X 1)).1
  obtain ⟨d', hd'⟩ := (K.dg O W L g T w X X' X τ.F hQF).1
  obtain ⟨Bw, _, _, xw, finw, freew, -, U⟩ := hd
  obtain ⟨BF, _, _, xF, finF, freeF, -, V⟩ := hd'
  have Uw : ∀ (A : Type) [CommRing A] [Algebra T A] (x : X.X.P A),
      L.KernelAtPlace w (L.mul X 1) A x ↔ ∃ h : Bw →ₐ[T] A, P.map X.X h xw = x := fun A _ _ x => (U A x).1
  have Iw : ∀ (A : Type) [CommRing A] [Algebra T A] (h h' : Bw →ₐ[T] A), P.map X.X h xw = P.map X.X h' xw → h = h' :=
    fun A _ _ => (U A 0).2
  have UF : ∀ (A : Type) [CommRing A] [Algebra T A] (x : X.X.P A),
      L.KernelAtPlace w τ.F A x ↔ ∃ h : BF →ₐ[T] A, P.map X.X h xF = x := fun A _ _ x => (V A x).1
  have hFK : L.KernelAtPlace w τ.F BF xF := (UF BF xF).2 ⟨AlgHom.id T BF, pmap_id xF⟩
  have hM1 : L.KernelAtPlace w (L.mul X 1) BF xF := ⟨by rw [← τ.VF, Hom.comp_app, hFK.1, map_zero], hFK.2⟩
  obtain ⟨q, hq⟩ := (Uw BF xF).1 hM1
  have hs : Function.Surjective q := surj_of_univ q (fun Z _ _ => (V Z 0).2) hq
  have hIJ := inf_le_mul q hs (maximalIdeal T)
  have : IsNoetherianRing Bw := isNoetherian_of_tower T (isNoetherian_of_isNoetherianRing_of_finite T Bw)
  have h0 : L.KernelAtPlace w (L.mul X 1) T (0 : X.X.P T) := ⟨map_zero _, 0, by simp, map_zero _⟩
  obtain ⟨ε, hε⟩ := (Uw T 0).1 h0
  obtain ⟨N, hN⟩ := nil_T (κ := κ) (T := T)
  have hJN : ((maximalIdeal T).map (algebraMap T Bw)) ^ N = ⊥ := by rw [← Ideal.map_pow, hN, Ideal.map_bot]
  obtain ⟨t, ht, hkill⟩ := exists_kill (π.toRingHom.comp ε.toRingHom) (RingHom.ker q) _ N hJN hIJ
    (fun y hy => loc_kill L π K NC w X X' X₀ a τ hl hX hRk hOrd xw xF Uw Iw UF q hq ε hε y hy)
  obtain ⟨h, hh⟩ := (Uw A x).1 hx
  have hu : IsUnit (h t) := by
    by_contra hn
    obtain ⟨M, hM, hmem⟩ := exists_max_ideal_of_mem_nonunits hn
    have e : (Ideal.Quotient.mkₐ T M).comp h = (Algebra.ofId T (A ⧸ M)).comp ε :=
      Iw _ _ _ (by rw [pmap_comp, hh, hred M hM, pmap_comp, hε, map_zero])
    have e1 : Ideal.Quotient.mk M (h t) = algebraMap T (A ⧸ M) (ε t) := congr($e t)
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hmem] at e1
    have hu' : IsUnit (algebraMap T (A ⧸ M) (ε t)) := (unit_of_pi π ht).map (algebraMap T (A ⧸ M))
    rw [← e1] at hu'
    haveI := Ideal.Quotient.nontrivial_iff.2 hM.ne_top
    exact not_isUnit_zero hu'
  have hk : ∀ y ∈ RingHom.ker q, h y = 0 := fun y hy => by
    have e : h t * h y = 0 := by rw [← map_mul, hkill y hy, map_zero]
    exact (hu.mul_right_eq_zero).1 e
  let k : BF →ₐ[T] A := (Ideal.Quotient.liftₐ (RingHom.ker q) h hk).comp
    (Ideal.quotientKerAlgEquivOfSurjective hs).symm.toAlgHom
  have hkq : k.comp q = h := AlgHom.ext fun y => by
    show Ideal.Quotient.liftₐ (RingHom.ker q) h hk ((Ideal.quotientKerAlgEquivOfSurjective hs).symm (q y)) = h y
    rw [show (Ideal.quotientKerAlgEquivOfSurjective hs).symm (q y) = Ideal.Quotient.mk _ y from
      (AlgEquiv.symm_apply_eq _).2 rfl]
    rfl
  rw [← hh, ← hkq, pmap_comp, hq, app_pmap, hFK.1, map_zero]

end
end IwahoriModel.ModuliPoints.IsogenyCompositionLemmas
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace IwahoriModel.ModuliPoints.IsogenyCompositionLemmas
open _root_.DerivedPatching.IsogenyCompositionLemmas (frob_ker_field)
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints IsFrob)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel _root_.IwahoriModel.IsogenyCorrespondence

section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {T : Type} [CommRing T] [IsLocalRing T] [Algebra κ T]
  [Module.Finite κ T] (π : T →ₐ[κ] κ)

theorem field_zero (K : LocalIsogenyCalculus) (w : W) {X Y : AbelianSchemeWithAction O T g} {X₀ Y₀ X₂ : AbelianSchemeWithAction O κ g} {a : X₀.X.A ⟶ X.X.A}
    {b : Y₀.X.A ⟶ Y.X.A} {c₀ : _root_.UnitaryShimuraModels.Cl.Pic X₀.X.A} {c₁ : _root_.UnitaryShimuraModels.Cl.Pic Y₀.X.A} {φ : Hom X.X Y.X}
    {φ₀ : Hom X₀.X Y₀.X} (τ₀ : L.FrobeniusTwistData₃ 1 X₀ X₂) (hl : (L.l : κ) = 0) (hX : IsActionBaseChange π.toRingHom X X₀ a)
    (hY : IsActionBaseChange π.toRingHom Y Y₀ b) (hφ : Hom.m φ₀ ≫ b = a ≫ Hom.m φ) (hFT : L.IsFrobeniusType w c₀ c₁ φ₀)
    (F : Type) [Field F] [Algebra T F] [Algebra κ F] [IsScalarTower κ T F] [Algebra.IsIntegral κ F]
    (x : X.X.P F) (hk : L.KernelAtPlace w φ F x) : x = 0 := by
  have hkm : ∀ t ∈ maximalIdeal T, algebraMap T F t = 0 := fun t ht => by
    obtain ⟨N, hN⟩ := nil_T (κ := κ) (T := T)
    have h1 : t ^ N ∈ maximalIdeal T ^ N := Ideal.pow_mem_pow ht N
    rw [hN, Ideal.mem_bot] at h1
    have h2 : (algebraMap T F t) ^ N = 0 := by rw [← map_pow, h1, map_zero]
    exact IsReduced.eq_zero _ ⟨N, h2⟩
  have hA := alg_eq π hkm
  obtain ⟨x₀, hx₀⟩ := cor_ex π hX.bc hA x
  have hk₀ := kernelAt_of_baseChange L π hA hX hY hφ w hx₀ hk
  have hQφ₀ : IsLinearQuasiInvertible φ₀ := ((K.atPlace₃ O W L g κ w X₀ Y₀ X₀ c₀ c₁ c₀).2 1 φ₀ hFT.1.toAtW).1
  have hQF₀ := ((K.tw O W L g κ hl).2.2 1 X₀ X₂ τ₀).1
  have hDV := ((K.dv O W L g κ).2.2.2.2.2 w X₀ Y₀ X₂ φ₀ τ₀.F hQφ₀ hQF₀.1).1.1 (hFT.2 X₂ τ₀).1
  have h0 := frob_ker_field L.prime hl τ₀.frob F x₀ (hDV F x₀ hk₀).1
  exact (cor_eq_zero π hX.bc hA hx₀).1 h0

end
end IwahoriModel.ModuliPoints.IsogenyCompositionLemmas
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints IsFrob)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel _root_.IwahoriModel.IsogenyCorrespondence _root_.IwahoriModel.SG _root_.IwahoriModel.ModuliPoints.IsogenyCompositionLemmas

theorem IwahoriModel.IsogenyCorrespondence.frF (K : LocalIsogenyCalculus) (Ht : Height) (OA : ObjAt) : FrobeniusRadicial := by
  intro c w J Φ T _ _ _ _ σ x₁ x₂ hσ h₁ h₂ hF
  have hl : (c.L.l : T) = 0 := by rw [← map_natCast (algebraMap c.κ T), l_zero, map_zero]
  have hT := OA c.toCx
  have hx' : (x₁ ≫ Φ.F) ≫ c.A.fs = spm (algebraMap c.κ T) := by rw [Category.assoc, Φ.ov, h₁]
  obtain ⟨u₁, hu₁⟩ := hT.1 T (c.sT T) (x₁ ≫ c.ia) (by rw [Category.assoc]; exact pt_f c x₁ h₁)
  obtain ⟨u₂, hu₂⟩ := hT.1 T (c.sT T) (x₂ ≫ c.ia) (by rw [Category.assoc]; exact pt_f c x₂ h₂)
  obtain ⟨u', hu'⟩ := hT.1 T (c.sT T) ((x₁ ≫ Φ.F) ≫ c.ia) (by rw [Category.assoc]; exact pt_f c _ hx')
  have e₂ : ∀ x : Sp T ⟶ c.A.Xs, (x ≫ Φ.sF) ≫ J.c₂ = x ≫ c.ia := fun x => by rw [Category.assoc, Φ.s₂]
  have e₁ : ∀ x : Sp T ⟶ c.A.Xs, (x ≫ Φ.sF) ≫ J.c₁ = (x ≫ Φ.F) ≫ c.ia := fun x => by
    rw [Category.assoc, Φ.s₁, Category.assoc]
  obtain ⟨φ₁, hR₁⟩ := J.ex (c.sT T) (x₁ ≫ Φ.sF) u₁ u' (by rw [e₂]; exact hu₁) (by rw [e₁]; exact hu')
  obtain ⟨φ₂, hR₂⟩ := J.ex (c.sT T) (x₂ ≫ Φ.sF) u₂ u' (by rw [e₂]; exact hu₂) (by rw [e₁, ← hF]; exact hu')
  have hy : ∀ x : Sp T ⟶ c.A.Xs, x ≫ c.A.fs = spm (algebraMap c.κ T) →
      (spm σ ≫ x ≫ c.ia) ≫ c.S.f = spm (σ.comp (c.sT T)) := fun x h => by
    rw [Category.assoc, Category.assoc, pt_f c x h, IwahoriModel.ModuliPoints.IsogenyCompositionLemmas.specMap_comp₅]
  obtain ⟨v₁, hv₁⟩ := hT.1 T (σ.comp (c.sT T)) _ (hy x₁ h₁)
  obtain ⟨v₂, hv₂⟩ := hT.1 T (σ.comp (c.sT T)) _ (hy x₂ h₂)
  obtain ⟨g₁, hN₁⟩ := (hT.2.2.1 T T (c.sT T) σ _ u₁ v₁ hu₁).1 hv₁
  obtain ⟨g₂, hN₂⟩ := (hT.2.2.1 T T (c.sT T) σ _ u₂ v₂ hu₂).1 hv₂
  obtain ⟨θ, hI, hO, hM, hLv⟩ := combine K Ht c.toCx w hl hσ (Φ.ft T x₁ u₁ u' φ₁ hR₁) (Φ.ft T x₂ u₂ u' φ₂ hR₂)
    (J.atPlace₃ hR₁).2.1 (J.atPlace₃ hR₂).2.1 hN₁ hN₂ (hT.2.2.2.1 T _ _ v₁ hv₁).2.2 (hT.2.2.2.1 T _ _ v₂ hv₂).2.2
  have := (hT.2.2.2.2.1 T _ _ _ v₁ v₂ θ 2 hv₁ hv₂ hI hO hM hLv).1
  exact specialFibre_hom_ext₂ c _ _ (by simpa only [Category.assoc] using this) (by rw [Category.assoc, Category.assoc, h₁, h₂])


theorem IwahoriModel.IsogenyCorrespondence.fOpen (K : LocalIsogenyCalculus) (NC : NilCalc) (RC : RkCalc) : OrdinaryKernelConditionOpen := by
  intro O _ _ _ _ _ W _ L g κ _ _ T _ _ _ _ π w X Y X₀ Y₀ a b c c' φ φ₀ hl hX hY hφ hRk hOrd hTy hFT
  refine ⟨hTy, fun X' τ => ?_⟩
  have hlT : (L.l : T) = 0 := by rw [← map_natCast (algebraMap κ T), hl, map_zero]
  have := noeth_T (κ := κ) (T := T)
  have hQφ : IsLinearQuasiInvertible φ := ((K.atPlace₃ O W L g T w X Y X c c' c).2 1 φ hTy.toAtW).1
  have hQF := ((K.tw O W L g T hlT).2.2 1 X X' τ).1
  obtain ⟨X₂, ⟨τ₀⟩⟩ := (K.tw O W L g κ hl).1 1 X₀
  have hQF₀ := ((K.tw O W L g κ hl).2.2 1 X₀ X₂ τ₀).1
  have BC := K.bc O W L g T κ π.toRingHom
  obtain ⟨X'₀, b', hb'⟩ := BC.1 X'
  obtain ⟨e', he', -, hFe, -⟩ := (BC.2 X X' X X₀ X'₀ X₀ a b' a hX hb' hX).2.1 hlT 1 τ X₂ τ₀
  have hφ2 : L.HasKernelDegreeAtPlace w φ Rank.r := by
    have := hTy.dg
    rwa [show 2 * Rank.r - Rank.r = Rank.r by omega] at this
  obtain ⟨d, hd⟩ := (K.dg O W L g T w X X' X τ.F hQF).1
  have hd₀ := ((BC.2 X X' X X₀ X₂ X₀ a e' a hX he' hX).2.2 τ.F τ₀.F hFe).2.2.2.1 w d inferInstance hd
  have hR := ((RC O W L g κ hl X₀).2 hRk).2.2 w 1 X₂ τ₀
  have hd2 : d = Rank.r * 1 := (K.dg O W L g κ w X₀ X₂ X₀ τ₀.F hQF₀).2.1 d (Rank.r * 1) hd₀ hR.1
  have hF2 : L.HasKernelDegreeAtPlace w τ.F Rank.r := by
    rw [hd2, mul_one] at hd
    exact hd
  have hKW1 := ((K.dv O W L g T).2.2.2.2.2 w X Y X φ (L.mul X 1) hQφ (isLinearQuasiInvertible_mul L X 1).1).1.1 hTy.dv
  obtain ⟨B, _, _, xφ, finφ, freeφ, -, U⟩ := id hφ2
  have hxφ : L.KernelAtPlace w φ B xφ := ((U B xφ).1).2 ⟨AlgHom.id T B, pmap_id xφ⟩
  have hred : ∀ M : Ideal B, M.IsMaximal → P.map X.X (Ideal.Quotient.mkₐ T M) xφ = 0 := fun M hM => by
    letI iκ : Algebra κ B := ((algebraMap T B).comp (algebraMap κ T)).toAlgebra
    haveI : IsScalarTower κ T B := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : Module.Finite κ B := Module.Finite.trans T B
    letI : Field (B ⧸ M) := Ideal.Quotient.field M
    haveI : Module.Finite κ (B ⧸ M) := Module.Finite.of_surjective (Ideal.Quotient.mkₐ κ M).toLinearMap
      Ideal.Quotient.mk_surjective
    exact field_zero L π K w τ₀ hl hX hY hφ hFT (B ⧸ M) _ ((U _ _).1.2 ⟨_, rfl⟩)
  have hF0 := ordConn L π K NC w X X' X₀ a τ hl hX hRk hOrd B xφ (hKW1 B xφ hxφ) hred
  have hle : (L.KernelAtPlace w φ).le (L.KernelAtPlace w τ.F) := fun A _ _ x hx => by
    obtain ⟨h, rfl⟩ := (U A x).1.1 hx
    exact ⟨by rw [app_pmap, hF0, map_zero], hx.2⟩
  exact equivAt_of_dividesAt_of_degreeAt_eq K L w hQφ hQF hφ2 hF2
    (((K.dv O W L g T).2.2.2.2.2 w X Y X' φ τ.F hQφ hQF.1).1.2 hle)

end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
open _root_.IwahoriModel.ModuliPoints.InfiniteLevelPointLifts

theorem IwahoriModel.IsogenyCorrespondence.heckeLiftsAndCounts_of_calculus (dc : IwahoriModel.IsogenyCorrespondence.IsogenyLatticeDictionary) (cp : IwahoriModel.IsogenyCorrespondence.HeckeCorrGeometricPoints) (co : IwahoriModel.IsogenyCorrespondence.HeckeCorrIntegralPoints) (oa : IwahoriModel.IsogenyCorrespondence.ObjAt) (lc : IwahoriModel.SG.LevelStructureCalculus)
    (rc : IwahoriModel.SG.RelCalc) : IwahoriModel.IsogenyCorrespondence.HeckeLiftsAndCounts := by
  intro c w E _ _ v G
  have hy := pt_ex oa lc G.R
  refine ⟨fun p a ha => act_k dc lc G.R p ha, hy, fun x => ?_, fun j h₁ h₂ => ?_⟩
  · obtain ⟨y, rfl⟩ := pts_lift c x
    obtain ⟨p, rfl⟩ := hy y
    exact ⟨p, rfl⟩
  · have := G.hT j h₁ h₂
    exact ⟨count dc cp lc rc _ G.R h₁ h₂ co _ this,
      fun p δ hδ => z_int dc cp lc rc _ G.R h₁ h₂ co p hδ,
      rel_iff dc cp lc rc _ G.R h₁ h₂ co oa _ this,
      fun x' x u u' hu hu' => rep_iff dc cp lc rc _ h₁ h₂ co oa _ this G.lw x' x u u' hu hu'⟩

end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.ModuliPoints.OrdinaryConjugatePlace
open _root_.MiddleDegreeVanishing (lc)
open _root_.MiddleDegreeVanishing (lc)
open _root_.IwahoriModel _root_.IwahoriModel.IsogenyCorrespondence _root_.IwahoriModel.SG

theorem ord_conj (rl : ReductionSystemExists) (rs : ReductionSystemSubspaces) (hn : NilCalc) (oa : ObjAt) (lc : LevelStructureCalculus) (c : Cy) (w : c.D.I)
    {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E} (lw : PELLocalDataAtPlace c.D c.L w v) {x : c.A.Pts} {u : NaiveModuliObject c.i c.κ}
    (h : c.AtK x u) : c.L.IsOrdinaryAtPlace₂ w (toAbelianSchemeWithAction u) ↔ c.L.IsOrdinaryAtPlace₂ (c.L.c w) (toAbelianSchemeWithAction u) := by
  obtain ⟨R⟩ := rl c w E v lw
  obtain ⟨y, rfl⟩ := IwahoriModel.ModuliPoints.InfiniteLevelPointLifts.pts_lift c x
  obtain ⟨q, hq⟩ := IwahoriModel.ModuliPoints.InfiniteLevelPointLifts.lift_p c oa lc y
  obtain ⟨p, -, rfl⟩ := R.surj y q hq
  have e := (rs _ _ c.L _ c.κ E v w c.i.t R.sys (IwahoriModel.ModuliPoints.ClosedPointObjects.lz c) lw.deg c.ht p).2.2.2.1
  have a := IwahoriModel.ModuliPoints.ClosedPointObjects.str_iff oa hn h (R.holds_at_field p)
  exact (a w).1.symm.trans (e.trans (a (c.L.c w)).1)
end IwahoriModel.ModuliPoints.OrdinaryConjugatePlace
namespace IwahoriModel.IsogenyCorrespondence
open _root_.MiddleDegreeVanishing (lc)
theorem ordSymC (rl : ReductionSystemExists) (rs : ReductionSystemSubspaces) (hn : NilCalc) (oa : ObjAt) (lc : IwahoriModel.SG.LevelStructureCalculus) : OrdSymC := by
  intro c w x u h
  obtain ⟨E, _, _, v, ⟨lw⟩⟩ := c.lws w
  exact IwahoriModel.ModuliPoints.OrdinaryConjugatePlace.ord_conj rl rs hn oa lc c w lw h
end IwahoriModel.IsogenyCorrespondence
end
end
