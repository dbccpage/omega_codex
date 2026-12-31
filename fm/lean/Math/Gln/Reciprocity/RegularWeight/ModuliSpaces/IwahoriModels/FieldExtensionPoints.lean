import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.TowerPoints
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.Statement
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.StandardFlag
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.Main
import Gln.Reciprocity.RegularWeight.ModuliSpaces.AutomorphyFactor.CoframeAction
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.IsogeniesAtPoint
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.FlatClosure
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.AmbientScheme
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.BaseSchemes
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.InfiniteLevelPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ValuativeReduction
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
open scoped TensorProduct
namespace UnitaryVanishing
namespace LevelStructureBaseChange
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.ShimuraModelAssembly
open IwahoriModel.SG IwahoriModel.SG.TowerPointBaseChange
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : IwahoriModel.SG.Dat k}
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] {s : 𝓞 k →+* Ω} {σ : Ω →+* Ω'}

theorem isLevelImageBy_baseChange {i : Lev D} {p : InfiniteLevelPoint D s} {p' : InfiniteLevelPoint D (σ.comp s)} {u : NaiveModuliObject i Ω} {u' : NaiveModuliObject i Ω'}
    {g : u'.X.A ⟶ u.X.A} {gp : p'.X.A ⟶ p.X.A} (hp1 : p.toPObj.IsPolarisedBaseChange σ p'.toPObj gp)
    (hp2 : ∀ y, (p'.μ.η y).1 ≫ gp = spm σ ≫ (p.μ.η y).1) (hu : u.IsNaiveObjectBaseChange σ u' g) {θ : Hom p.X u.X}
    {θ' : Hom p'.X u'.X} (hw : Hom.m θ' ≫ g = gp ≫ Hom.m θ) (h : IwahoriModel.IsogenyCorrespondence.IsLevelImageBy i p u θ) : IwahoriModel.IsogenyCorrespondence.IsLevelImageBy i p' u' θ' := by
  obtain ⟨hu1, hu2, ⟨eL⟩, hu4, hu5⟩ := hu
  obtain ⟨hiso, hl, hL, h4, h5⟩ := h
  have hU : Inv (A := u.X.A) u.u.pol := u.u.pol_isInvertible
  have hU' : Inv (A := u'.X.A) u'.u.pol := u'.u.pol_isInvertible
  refine ⟨isIso_baseChange hp1.1 hu1 θ _ hw hiso, oLinear_baseChange hu1 hp1.2.1 hu2 hw hl, ?_,
    fun j => marked_point_image_baseChange hu1 hp2 hw _ (u.u.P j) (u'.u.P j) (hu4 j) (h4 j),
    fun r => marked_point_image_baseChange hu1 hp2 hw _ (u.Q r) (u'.Q r) (hu5 r) (h5 r)⟩
  have c1 := (lIso_iff_cl_eq (invertible_pullback _ hU) (invertible_tensorPower p.inv _)).1 hL
  have c2 := (lIso_iff_cl_eq (invertible_pullback gp p.inv) p'.inv).1 hp1.2.2
  have c3 : cl _ (invertible_pullback g hU) = cl _ hU' := cl_eq.2 ⟨eL⟩
  rw [lIso_iff_cl_eq (invertible_pullback _ hU') (invertible_tensorPower p'.inv _), cl_pullback₂ _ hU', ← c3, cl_pullback₂ g hU, picPullback_comp, hw, ← picPullback_comp,
    ← cl_pullback₂ (Hom.m θ) hU (invertible_pullback _ hU), c1, cl_tensorPower p.inv, map_nsmul, cl_tensorPower p'.inv, ← c2, cl_pullback₂ gp p.inv]

end LevelStructureBaseChange
end UnitaryVanishing
end
end
end
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace IsoOfLocalIso

theorem nonempty_iso_of_locIsoOnBase₂ {Ω' : Type} [Field Ω'] {A : EtaleCohomologyTheory.SmallScheme₂} (f : A ⟶ EtaleCohomologyTheory.Sp Ω') {M N : A.Modules}
    (h : Polarisation.LocIsoOnBase f M N) : Nonempty (M ≅ N) := by
  obtain ⟨U, hs, ⟨e⟩⟩ := h (IsLocalRing.closedPoint Ω')
  have hU : U = ⊤ := top_unique fun x _ => by
    have : x = IsLocalRing.closedPoint Ω' := Subsingleton.elim (α := PrimeSpectrum Ω') _ _
    rw [this]; exact hs
  subst hU
  have : IsIso (f ⁻¹ᵁ ⊤).ι := isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by simp)
  exact IwahoriModel.MarkingTwist.nonempty_iso_of_pullback_iso _ e

end IsoOfLocalIso

theorem exists_isPt_fieldExtension {c : AllPlacesAboveLSetting} (h : ModuliProblemHypotheses) {w : c.D.I} {j₀ : ℕ} (J : HeckeCorrespondenceScheme c.cx w j₀) {Ω Ω' : Type} [Field Ω] [IsAlgClosed Ω]
    [CharZero Ω] [Field Ω'] [IsAlgClosed Ω'] [CharZero Ω'] (s : c.O₀ →+* Ω) (σ : Ω →+* Ω') (δ : c.D.G)
    (zJ : Sp Ω ⟶ J.C) (p p' : InfiniteLevelPoint c.D (s.comp c.s₀)) (p₁ : InfiniteLevelPoint c.D ((σ.comp s).comp c.s₀)) (hp₁ : InfiniteLevelPoint.IsPointBaseChange σ p p₁)
    (hp : IsPt J s δ zJ p p') : ∃ p₁', IsPt J (σ.comp s) δ (spm σ ≫ zJ) p₁ p₁' := by
  obtain ⟨hrel, u, u', φ, ⟨θ, θ', hθ, hθ', hid⟩, hR⟩ := hp
  have T := IwahoriModel.SG.Done.towerPointCalculus_holds c.k c.D Ω Ω' (s.comp c.s₀) ((σ.comp s).comp c.s₀) σ rfl
    (IwahoriModel.IsogenyCorrespondence.HeckeCorrLegsFinite.isUnit_comp_dis c.cx s)
  obtain ⟨p₁', hp₁'⟩ := T.1 p'
  have hrel1 := (T.2.1 p p' p₁ p₁' δ hp₁ hp₁').1 hrel
  have a2 := J.at₂ hR
  have a1 := J.at₁ hR
  have e2 : (spm σ ≫ zJ ≫ J.c₂) ≫ c.cx.S.f = spm (σ.comp s) := by
    rw [Category.assoc, (h.objAt c.cx).2.1 Ω s _ u a2]
    simp only [spm, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have e1 : (spm σ ≫ zJ ≫ J.c₁) ≫ c.cx.S.f = spm (σ.comp s) := by
    rw [Category.assoc, (h.objAt c.cx).2.1 Ω s _ u' a1]
    simp only [spm, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  obtain ⟨v, hv⟩ := (h.objAt c.cx).1 Ω' (σ.comp s) _ e2
  obtain ⟨v', hv'⟩ := (h.objAt c.cx).1 Ω' (σ.comp s) _ e1
  obtain ⟨g, hg⟩ := ((h.objAt c.cx).2.2.1 Ω Ω' s σ _ u v a2).1 hv
  obtain ⟨g', hg'⟩ := ((h.objAt c.cx).2.2.1 Ω Ω' s σ _ u' v' a1).1 hv'
  obtain ⟨b, hb⟩ := _root_.UnitaryShimuraModels.bcHom_holds Ω Ω' σ _ _ u.X v.X g u'.X v'.X g' hg.1 hg'.1
  have hR' := J.bc σ v v' (b φ) g g' hR hg hg' (hb φ).1
  obtain ⟨gp, hp1, hp2⟩ := id hp₁
  obtain ⟨gp', hp1', hp2'⟩ := id hp₁'
  obtain ⟨b1, hb1⟩ := _root_.UnitaryShimuraModels.bcHom_holds Ω Ω' σ _ _ p.X p₁.X gp u.X v.X g hp1.1 hg.1
  obtain ⟨b2, hb2⟩ := _root_.UnitaryShimuraModels.bcHom_holds Ω Ω' σ _ _ p'.X p₁'.X gp' u'.X v'.X g' hp1'.1 hg'.1
  have L1 := LevelStructureBaseChange.isLevelImageBy_baseChange hp1 hp2 ⟨hg.1, hg.2.1, IsoOfLocalIso.nonempty_iso_of_locIsoOnBase₂ _ hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2⟩ (hb1 θ).1 hθ
  have L2 := LevelStructureBaseChange.isLevelImageBy_baseChange hp1' hp2' ⟨hg'.1, hg'.2.1, IsoOfLocalIso.nonempty_iso_of_locIsoOnBase₂ _ hg'.2.2.1, hg'.2.2.2.1, hg'.2.2.2.2⟩
    (hb2 θ').1 hθ'
  refine ⟨p₁', hrel1, v, v', b φ, ⟨b1 θ, b2 θ', L1, L2, fun y => ?_⟩, hR'⟩
  have e0 := congrArg Subtype.val (hid y)
  simp only [Hom.app_val] at e0
  have k1 : Hom.m (b1 θ) ≫ Hom.m (b φ) ≫ g' = gp ≫ Hom.m θ ≫ Hom.m φ := by
    rw [(hb φ).1, ← Category.assoc, (hb1 θ).1, Category.assoc]
  have k2 : Hom.m (b2 θ') ≫ g' = gp' ≫ Hom.m θ' := (hb2 θ').1
  apply Subtype.ext
  simp only [Hom.app_val]
  refine hg'.1.pb.hom_ext ?_ ?_
  · simp only [Category.assoc]
    rw [k1, k2, ← Category.assoc, hp2, ← Category.assoc _ gp', hp2', Category.assoc, Category.assoc]
    simp only [Category.assoc] at e0
    rw [e0]
  · simp only [Category.assoc, Hom.over]
    rw [(p₁.μ.η _).2, (p₁'.μ.η _).2]
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
open CorrespondenceModelLegs
namespace CorrespondenceClosureExistence
variable {c : AllPlacesAboveLSetting} {S S' : Set (c.ι × ℕ)} (X : FlagLevelScheme c S) (X' : FlagLevelScheme c S') (a : c.ι) (j : ℕ) (hj : j ≤ 2 * Rank.r)

def γW : XC₀ X X' a j hj where
  C := WW X X' (c.J a j hj)
  c₁ := w₁ X X' _
  c₂ := w₂ X X' _
  m := wm X X' _
  m₁ := m₁ X X' _
  m₂ := m₂ X X' _
  ov := ov X X' _

abbrev IsogenyPullbackStructureMap : WW X X' (c.J a j hj) ⟶ Sp c.O₀ := w₂ X X' _ ≫ X.toXL₀.f

def G (g : LocalGL₃ (c.v a)) : Set (WW X X' (c.J a j hj)) :=
  {t | ((IsogenyPullbackStructureMap X X' a j hj).base t).asIdeal = ⊥ ∧ ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : c.O₀ →+* Ω)
    (q : Sp Ω ⟶ WW X X' (c.J a j hj)), Function.Injective s → q ≫ IsogenyPullbackStructureMap X X' a j hj = spm s →
    q.base (closedPoint Ω) = t → ∃ p p', (γW X X' a j hj).IsCorrespondencePointOf g s q p p'}

theorem spm_closedPoint_asIdeal_eq_bot₂ {O Ω : Type} [CommRing O] [Field Ω] (s : O →+* Ω) (hs : Function.Injective s) :
    ((spm s).base (closedPoint Ω)).asIdeal = ⊥ := by
  change Ideal.comap s (closedPoint Ω).asIdeal = ⊥
  rw [@Ideal.eq_bot_of_prime Ω _ _ (closedPoint Ω).isPrime]
  exact Ideal.comap_bot_of_injective _ hs

theorem stab (h : ModuliProblemHypotheses) (h1 : TorsInv) (h2 : KerPt) (h3 : LocalGroupProperties) (hS : S ⊆ SIw c.ι) (hS' : S' ⊆ SIw c.ι) (hj1 : 1 ≤ j)
    (g : LocalGL₃ (c.v a)) (hg : g ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ (c.v a) (2 * Rank.r) j) {t₁ t₂ : WW X X' (c.J a j hj)}
    (ht : t₁ ⤳ t₂ ∨ t₂ ⤳ t₁) (Ω₁ Ω₂ : Type) [Field Ω₁] [IsAlgClosed Ω₁]
    [CharZero Ω₁] [Field Ω₂] [IsAlgClosed Ω₂] [CharZero Ω₂] (s₁ : c.O₀ →+* Ω₁) (s₂ : c.O₀ →+* Ω₂)
    (q₁ : Sp Ω₁ ⟶ WW X X' (c.J a j hj)) (q₂ : Sp Ω₂ ⟶ WW X X' (c.J a j hj)) (hs₁ : Function.Injective s₁)
    (hs₂ : Function.Injective s₂) (e₁ : q₁ ≫ IsogenyPullbackStructureMap X X' a j hj = spm s₁) (e₂ : q₂ ≫ IsogenyPullbackStructureMap X X' a j hj = spm s₂)
    (hq₁ : q₁.base (closedPoint Ω₁) = t₁) (hq₂ : q₂.base (closedPoint Ω₂) = t₂)
    (hp : ∃ p p', (γW X X' a j hj).IsCorrespondencePointOf g s₁ q₁ p p') : ∃ p p', (γW X X' a j hj).IsCorrespondencePointOf g s₂ q₂ p p' :=
  CorrespondenceSpecialisationStability.main X X' a j hj h h1 h2 h3 hS hS' hj1 g hg ht Ω₁ Ω₂ s₁ s₂ q₁ q₂ hs₁ hs₂ e₁ e₂ hq₁ hq₂ hp

theorem gen_any {O Ω : Type} [CommRing O] [Field Ω] (s : O →+* Ω) (hs : Function.Injective s) (t : Sp Ω) :
    ((spm s).base t).asIdeal = ⊥ := by
  change Ideal.comap s t.asIdeal = ⊥
  rw [@Ideal.eq_bot_of_prime Ω _ _ t.isPrime]
  exact Ideal.comap_bot_of_injective _ hs

theorem nonempty_iso_of_locIsoOnBase₃ {Ω' : Type} [Field Ω'] {A : EtaleCohomologyTheory.SmallScheme₂} (f : A ⟶ EtaleCohomologyTheory.Sp Ω') {M N : A.Modules}
    (h : Polarisation.LocIsoOnBase f M N) : Nonempty (M ≅ N) := by
  obtain ⟨U, hs, ⟨e⟩⟩ := h (IsLocalRing.closedPoint Ω')
  have hU : U = ⊤ := top_unique fun x _ => by
    have : x = IsLocalRing.closedPoint Ω' := Subsingleton.elim (α := PrimeSpectrum Ω') _ _
    rw [this]; exact hs
  subst hU
  have : IsIso (f ⁻¹ᵁ ⊤).ι := isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by simp)
  exact IwahoriModel.MarkingTwist.nonempty_iso_of_pullback_iso _ e

theorem ofP_baseChange (h : ModuliProblemHypotheses) {Ω Ω' : Type} [Field Ω] [Field Ω'] (s : c.O₀ →+* Ω) (σ : Ω →+* Ω')
    (y : Sp Ω ⟶ c.cx.S.X) (p : InfiniteLevelPoint c.D (s.comp c.s₀)) (p₁ : InfiniteLevelPoint c.D ((σ.comp s).comp c.s₀)) (hp₁ : InfiniteLevelPoint.IsPointBaseChange σ p p₁)
    (hy : c.cx.IsPointOfTowerPoint s p y) : c.cx.IsPointOfTowerPoint (σ.comp s) p₁ (spm σ ≫ y) := by
  obtain ⟨u, hu, hA⟩ := hy
  have ey := (h.objAt c.cx).2.1 Ω s y u hA
  have e2 : (spm σ ≫ y) ≫ c.cx.S.f = spm (σ.comp s) := by
    rw [Category.assoc, ey]
    simp only [spm, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  obtain ⟨v, hv⟩ := (h.objAt c.cx).1 Ω' (σ.comp s) (spm σ ≫ y) e2
  obtain ⟨g, hg⟩ := ((h.objAt c.cx).2.2.1 Ω Ω' s σ y u v hA).1 hv
  exact ⟨v, IwahoriModel.SG.TowerPointBaseChange.levelImage_baseChange _root_.UnitaryShimuraModels.bcHom_holds hp₁ ⟨hg.1, hg.2.1, nonempty_iso_of_locIsoOnBase₃ _ hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2⟩ hu, hv⟩

theorem exists_isPt_baseChange (h : ModuliProblemHypotheses) {w : c.D.I} {j₀ : ℕ} (J : HeckeCorrespondenceScheme c.cx w j₀) {Ω Ω' : Type} [Field Ω] [IsAlgClosed Ω]
    [CharZero Ω] [Field Ω'] [IsAlgClosed Ω'] [CharZero Ω'] (s : c.O₀ →+* Ω) (σ : Ω →+* Ω') (δ : c.D.G)
    (zJ : Sp Ω ⟶ J.C) (p p' : InfiniteLevelPoint c.D (s.comp c.s₀)) (p₁ : InfiniteLevelPoint c.D ((σ.comp s).comp c.s₀)) (hp₁ : InfiniteLevelPoint.IsPointBaseChange σ p p₁)
    (hp : IsPt J s δ zJ p p') : ∃ p₁', IsPt J (σ.comp s) δ (spm σ ≫ zJ) p₁ p₁' :=
  exists_isPt_fieldExtension h J s σ δ zJ p p' p₁ hp₁ hp

theorem exists_stdAt_baseChange (h : ModuliProblemHypotheses) (h3 : LocalGroupProperties) {S₀ : Set (c.ι × ℕ)} (hS : S₀ ⊆ SIw c.ι) {Ω Ω' : Type} [Field Ω] [IsAlgClosed Ω]
    [CharZero Ω] [Field Ω'] [IsAlgClosed Ω'] [CharZero Ω'] (s : c.O₀ →+* Ω) (s' : c.O₀ →+* Ω')
    (hs : Function.Injective s) (hs' : Function.Injective s') (y : Sp Ω ⟶ c.cx.S.X)
    (z : ∀ x ∈ S₀, Sp Ω ⟶ (c.SubgroupSchemeAtPlace x.1 x.2).C) (p : InfiniteLevelPoint c.D (s.comp c.s₀)) (t : Sp Ω' ⟶ Sp Ω) (e : t ≫ spm s = spm s')
    (hp : StdAt c S₀ s y z p) : ∃ p', StdAt c S₀ s' (t ≫ y) (fun x hx => t ≫ z x hx) p' := by
  let σ : Ω →+* Ω' := (Spec.preimage t).hom
  have ht : spm σ = t := Spec.map_preimage t
  have hse : s' = σ.comp s := by
    have e3 : Spec.map (CommRingCat.ofHom s') = Spec.map (CommRingCat.ofHom (σ.comp s)) := by
      change spm s' = spm (σ.comp s)
      rw [← e, ← ht]
      simp only [spm, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective e3)
  subst hse
  obtain ⟨p₁, hp₁⟩ := (IwahoriModel.SG.Done.towerPointCalculus_holds c.k c.D Ω Ω' (s.comp c.s₀) ((σ.comp s).comp c.s₀) σ rfl
    (IwahoriModel.IsogenyCorrespondence.HeckeCorrLegsFinite.isUnit_comp_dis c.cx s)).1 p
  refine ⟨p₁, ?_, fun x hx => ?_⟩
  · rw [← ht]; exact ofP_baseChange h s σ y p p₁ hp₁ hp.1
  · obtain ⟨p', hp'⟩ := hp.2 x hx
    rw [← ht]
    exact exists_isPt_baseChange h _ s σ _ _ p p' p₁ hp₁ hp'

theorem ptX (h : ModuliProblemHypotheses) (h3 : LocalGroupProperties) (h6 : LevelModelGeometricPoints) {S₀ : Set (c.ι × ℕ)} (X₀ : FlagLevelScheme c S₀) (hS : S₀ ⊆ SIw c.ι) (Ω : Type)
    [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : c.O₀ →+* Ω) (hs : Function.Injective s) (p : InfiniteLevelPoint c.D (s.comp c.s₀)) :
    ∃ x : Sp Ω ⟶ X₀.C, X₀.toXL₀.IsLevelPointOf s x p := by
  obtain ⟨y, z, hst⟩ := (h6 c S₀ hS Ω s hs).1 p
  have ey : y ≫ c.cx.S.f = spm s := by
    obtain ⟨u, -, hu⟩ := hst.1
    exact (h.objAt c.cx).2.1 Ω s y u hu
  have ez : ∀ x hx, z x hx ≫ (c.SubgroupSchemeAtPlace x.1 x.2).c₂ = y := by
    intro x hx
    obtain ⟨p', hp'⟩ := hst.2 x hx
    have hx' := hS hx
    have hlt : x.2 < 2 * Rank.r := hx'.2
    have hb : x.2 ≤ 2 * Rank.r := le_of_lt hlt
    have P := h.cjPts c.cx (c.w x.1) _ (c.SubgroupSchemeAtPlace x.1 x.2) c.E (c.v x.1) (c.lw x.1) Ω s (by omega) (Nat.sub_le _ _) hs
      (c.dl x.1 x.2) ((h3 c).1 x.1 x.2 hb).1
    exact IwahoriModel.IsogenyCorrespondence.HeckeCorrLegsFinite.ofP_eq_of_rel c.i.K.one_mem (IwahoriModel.IsogenyCorrespondence.HeckeCorrLegsFinite.rel_one p) (P.2.1 _ p p' hp').1 hst.1
  obtain ⟨m, hm1, hm2⟩ := X₀.lift (Sp Ω) y z inferInstance
    (fun t => ⟨t, specializes_refl t, by rw [ey]; exact gen_any s hs t⟩) ez
    (fun Ω' _ _ _ s' t hs' e => exists_stdAt_baseChange h h3 hS s s' hs hs' y z p t (by rw [← e, ey]) hst)
  refine ⟨m, ?_⟩
  have hz : (fun x hx => m ≫ X₀.pr x hx) = z := funext fun x => funext fun hx => hm2 x hx
  show StdAt c S₀ s (m ≫ X₀.π) (fun x hx => m ≫ X₀.pr x hx) p
  rw [hm1, hz]
  exact hst

theorem exW (h : ModuliProblemHypotheses) (h2 : KerPt) (h3 : LocalGroupProperties) (h6 : LevelModelGeometricPoints) (hS : S ⊆ SIw c.ι) (hS' : S' ⊆ SIw c.ι) (hj1 : 1 ≤ j)
    (g : LocalGL₃ (c.v a)) (hg : g ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ (c.v a) (2 * Rank.r) j) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    (s : c.O₀ →+* Ω) (p p' : InfiniteLevelPoint c.D (s.comp c.s₀)) (hs : Function.Injective s) (hr : Rel ((c.lw a).inc g) p p') :
    ∃ q : Sp Ω ⟶ WW X X' (c.J a j hj), q ≫ IsogenyPullbackStructureMap X X' a j hj = spm s ∧ (γW X X' a j hj).IsCorrespondencePointOf g s q p p' := by
  obtain ⟨x, hx⟩ := ptX h h3 h6 X hS Ω s hs p
  obtain ⟨x', hx'⟩ := ptX h h3 h6 X' hS' Ω s hs p'
  have P := h.cjPts c.cx (c.w a) j (c.J a j hj) c.E (c.v a) (c.lw a) Ω s hj1 hj hs g hg
  obtain ⟨zJ, hzJ, -⟩ := P.1 p p' hr
  have hO := P.2.1 zJ p p' hzJ
  have e₂ : zJ ≫ (c.J a j hj).c₂ = x ≫ X.π :=
    IwahoriModel.IsogenyCorrespondence.HeckeCorrLegsFinite.ofP_eq_of_rel c.i.K.one_mem (IwahoriModel.IsogenyCorrespondence.HeckeCorrLegsFinite.rel_one p) hO.1 hx.1
  have e₁ : zJ ≫ (c.J a j hj).c₁ = x' ≫ X'.π :=
    IwahoriModel.IsogenyCorrespondence.HeckeCorrLegsFinite.ofP_eq_of_rel c.i.K.one_mem (IwahoriModel.IsogenyCorrespondence.HeckeCorrLegsFinite.rel_one p') hO.2 hx'.1
  let qA : Sp Ω ⟶ pullback (c.J a j hj).c₂ X.π := pullback.lift zJ x e₂
  have eA : qA ≫ pullback.fst (c.J a j hj).c₂ X.π ≫ (c.J a j hj).c₁ = x' ≫ X'.π := by
    simp only [qA, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]; exact e₁
  let q : Sp Ω ⟶ WW X X' (c.J a j hj) := pullback.lift qA x' eA
  have q₁ : q ≫ w₁ X X' (c.J a j hj) = x' := by simp only [q, w₁, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
  have q₂ : q ≫ w₂ X X' (c.J a j hj) = x := by simp only [q, qA, w₂, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
  have qm : q ≫ wm X X' (c.J a j hj) = zJ := by simp only [q, qA, wm, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
  obtain ⟨u, -, hu⟩ := hx.1
  have ef : x ≫ X.π ≫ c.cx.S.f = spm s := (h.objAt c.cx).2.1 Ω s _ u hu
  refine ⟨q, ?_, ?_⟩
  · simp only [IsogenyPullbackStructureMap, XL₀.f, ← Category.assoc, q₂]; simpa only [Category.assoc] using ef
  · show X.toXL₀.IsLevelPointOf s (q ≫ w₂ X X' _) p ∧ X'.toXL₀.IsLevelPointOf s (q ≫ w₁ X X' _) p' ∧
      IsPt (c.J a j hj) s ((c.lw a).inc g) (q ≫ wm X X' _) p p'
    rw [q₁, q₂, qm]
    exact ⟨hx, hx', hzJ⟩

theorem genEt_of_specialisation_stable {H Y : SmallScheme₄} (m : H ⟶ Y) (f : Y ⟶ Sp c.O₀) [IsReduced Y] [LocallyOfFiniteType f] [QuasiCompact (m ≫ f)]
    [LocallyOfFiniteType (m ≫ f)] (hm : GenEt c m f) {C : SmallScheme₄} (i : C ⟶ H) [IsClosedImmersion i] [IsReduced C]
    (hst : ∀ a b : H, a ⤳ b → ((m ≫ f).base a).asIdeal = ⊥ → ((m ≫ f).base b).asIdeal = ⊥ →
      (a ∈ Set.range i.base ↔ b ∈ Set.range i.base)) : GenEt c i (m ≫ f) :=
  GenericallyEtaleClosure.genEt_of_genericFibre_specialisation_stable m f hm i hst

end CorrespondenceClosureExistence
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
open CorrespondenceModelLegs CorrespondenceClosureExistence
namespace CorrespondenceModelExistence
variable {c : AllPlacesAboveLSetting} {S S' : Set (c.ι × ℕ)} (X : FlagLevelScheme c S) (X' : FlagLevelScheme c S') (a : c.ι) (j : ℕ) (hj : j ≤ 2 * Rank.r)

theorem qc_f (h : ModuliProblemHypotheses) : QuasiCompact (IsogenyPullbackStructureMap X X' a j hj) := by
  haveI := isProper_snd_leg X X' (c.J a j hj) h
  haveI := X.isProperProj
  haveI := IwahoriModel.IsogenyCorrespondence.AmbientCorrespondenceLifts.qcS c.cx
  show QuasiCompact (w₂ X X' _ ≫ X.π ≫ c.cx.S.f)
  infer_instance

theorem locallyOfFiniteType_Wf (h : ModuliProblemHypotheses) : LocallyOfFiniteType (IsogenyPullbackStructureMap X X' a j hj) := by
  haveI := isProper_snd_leg X X' (c.J a j hj) h
  haveI := X.isProperProj
  haveI := _root_.UnitaryShimuraModels.ShimuraModelExistence.locallyOfFiniteType_of_qProj c.cx.S.π c.cx.S.qp
  haveI := c.cx.S.cl
  haveI : LocallyOfFiniteType c.cx.S.f := inferInstanceAs (LocallyOfFiniteType (c.cx.S.c ≫ c.cx.S.π))
  show LocallyOfFiniteType (w₂ X X' _ ≫ X.π ≫ c.cx.S.f)
  infer_instance

theorem locallyOfFiniteType_levelScheme {S₁ : Set (c.ι × ℕ)} (Z : FlagLevelScheme c S₁) : LocallyOfFiniteType Z.toXL₀.f := by
  haveI := Z.isProperProj
  haveI := _root_.UnitaryShimuraModels.ShimuraModelExistence.locallyOfFiniteType_of_qProj c.cx.S.π c.cx.S.qp
  haveI := c.cx.S.cl
  haveI : LocallyOfFiniteType c.cx.S.f := inferInstanceAs (LocallyOfFiniteType (c.cx.S.c ≫ c.cx.S.π))
  show LocallyOfFiniteType (Z.π ≫ c.cx.S.f)
  infer_instance

theorem mem_G (h : ModuliProblemHypotheses) (h1 : TorsInv) (h2 : KerPt) (h3 : LocalGroupProperties) (hS : S ⊆ SIw c.ι) (hS' : S' ⊆ SIw c.ι) (hj1 : 1 ≤ j)
    (g : LocalGL₃ (c.v a)) (hg : g ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ (c.v a) (2 * Rank.r) j) {t t' : WW X X' (c.J a j hj)} (ht : t ⤳ t' ∨ t' ⤳ t)
    (hgt' : ((IsogenyPullbackStructureMap X X' a j hj).base t').asIdeal = ⊥) (hG : t ∈ G X X' a j hj g) : t' ∈ G X X' a j hj g := by
  refine ⟨hgt', fun Ω _ _ _ s q hs e hq => ?_⟩
  obtain ⟨Ω₁, _, _, _, s₁, q₁, hs₁, e₁, hq₁⟩ := ModelFibreProductPoints.geo_pt (IsogenyPullbackStructureMap X X' a j hj) t hG.1
  exact stab X X' a j hj h h1 h2 h3 hS hS' hj1 g hg ht Ω₁ Ω s₁ s q₁ q hs₁ hs e₁ e hq₁ hq (hG.2 Ω₁ s₁ q₁ hs₁ e₁ hq₁)

theorem nonempty_correspondence_of_mem_Tset (h : ModuliProblemHypotheses) (h1 : TorsInv) (h2 : KerPt) (h3 : LocalGroupProperties) (h6 : LevelModelGeometricPoints) (hS : S ⊆ SIw c.ι) (hS' : S' ⊆ SIw c.ι)
    (hj1 : 1 ≤ j) (g : LocalGL₃ (c.v a)) (hg : g ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ (c.v a) (2 * Rank.r) j) : Nonempty (HeckeCorrespondenceScheme₃ X X' a j hj g) := by
  haveI := qc_f X X' a j hj h
  haveI := locallyOfFiniteType_Wf X X' a j hj h
  have hG' : ∀ t t' : WW X X' (c.J a j hj), t ⤳ t' → ((IsogenyPullbackStructureMap X X' a j hj).base t).asIdeal = ⊥ →
      ((IsogenyPullbackStructureMap X X' a j hj).base t').asIdeal = ⊥ → (t ∈ G X X' a j hj g ↔ t' ∈ G X X' a j hj g) :=
    fun t t' ht h₁ h₂ => ⟨mem_G X X' a j hj h h1 h2 h3 hS hS' hj1 g hg (Or.inl ht) h₂,
      mem_G X X' a j hj h h1 h2 h3 hS hS' hj1 g hg (Or.inr ht) h₁⟩
  obtain ⟨C, i, hi, hflat, hred, hgood, hlift, -, -⟩ := FlatClosureExistence.closure_ex (IsogenyPullbackStructureMap X X' a j hj) (G X X' a j hj g) hG'
  haveI := hi
  haveI := hred
  have hR : ∀ t : WW X X' (c.J a j hj), ((IsogenyPullbackStructureMap X X' a j hj).base t).asIdeal = ⊥ →
      (t ∈ Set.range i.base ↔ t ∈ G X X' a j hj g) := by
    intro t ht
    constructor
    · rintro ⟨x, rfl⟩
      exact hgood x ht
    · intro htG
      obtain ⟨Ω, _, _, _, s, q, hs, e, hq⟩ := ModelFibreProductPoints.geo_pt (IsogenyPullbackStructureMap X X' a j hj) t ht
      obtain ⟨z, hz⟩ := hlift Ω q s hs e (hq ▸ htG)
      refine ⟨z.base (closedPoint Ω), ?_⟩
      rw [← hq, ← hz]
      rfl
  have hst : ∀ t t' : WW X X' (c.J a j hj), t ⤳ t' → ((IsogenyPullbackStructureMap X X' a j hj).base t).asIdeal = ⊥ →
      ((IsogenyPullbackStructureMap X X' a j hj).base t').asIdeal = ⊥ → (t ∈ Set.range i.base ↔ t' ∈ Set.range i.base) := by
    intro t t' ht h₁ h₂
    rw [hR t h₁, hR t' h₂]
    exact hG' t t' ht h₁ h₂
  have eov : w₁ X X' (c.J a j hj) ≫ X'.toXL₀.f = IsogenyPullbackStructureMap X X' a j hj := ov X X' _
  have hi₂ : GenEt c i (w₂ X X' (c.J a j hj) ≫ X.toXL₀.f) := by
    haveI := X.red
    haveI := locallyOfFiniteType_levelScheme X
    exact genEt_of_specialisation_stable _ _ (et₂ X X' (c.J a j hj) h hj1 hj) i hst
  have hi₁ : GenEt c i (w₁ X X' (c.J a j hj) ≫ X'.toXL₀.f) := by
    haveI := X'.red
    haveI := locallyOfFiniteType_levelScheme X'
    haveI : QuasiCompact (w₁ X X' (c.J a j hj) ≫ X'.toXL₀.f) := by rw [eov]; infer_instance
    haveI : LocallyOfFiniteType (w₁ X X' (c.J a j hj) ≫ X'.toXL₀.f) := by rw [eov]; infer_instance
    exact genEt_of_specialisation_stable _ _ (et₁ X X' (c.J a j hj) h hj1 hj) i (by rw [eov]; exact hst)
  have hconv : ∀ {Ω : Type} [Field Ω] (s : c.O₀ →+* Ω) (z : Sp Ω ⟶ C) (p p' : InfiniteLevelPoint c.D (s.comp c.s₀)),
      (γW X X' a j hj).IsCorrespondencePointOf g s (z ≫ i) p p' → X.toXL₀.IsLevelPointOf s (z ≫ i ≫ w₂ X X' _) p ∧
        X'.toXL₀.IsLevelPointOf s (z ≫ i ≫ w₁ X X' _) p' ∧ IsPt (c.J a j hj) s ((c.lw a).inc g) (z ≫ i ≫ wm X X' _) p p' := by
    intro Ω _ s z p p' hc
    simpa only [XC₀.IsCorrespondencePointOf, γW, Category.assoc] using hc
  haveI : IsFinite (pullback.lift (w₁ X X' (c.J a j hj)) (w₂ X X' _) (ov X X' _)) := fin X X' _ h
  haveI := isProper_fst_leg X X' (c.J a j hj) h
  haveI := isProper_snd_leg X X' (c.J a j hj) h
  have em₁ : (i ≫ wm X X' (c.J a j hj)) ≫ (c.J a j hj).c₁ = (i ≫ w₁ X X' _) ≫ X'.π := by
    rw [Category.assoc, CorrespondenceModelLegs.m₁, ← Category.assoc]
  have em₂ : (i ≫ wm X X' (c.J a j hj)) ≫ (c.J a j hj).c₂ = (i ≫ w₂ X X' _) ≫ X.π := by
    rw [Category.assoc, CorrespondenceModelLegs.m₂, ← Category.assoc]
  have eo : (i ≫ w₁ X X' (c.J a j hj)) ≫ X'.toXL₀.f = (i ≫ w₂ X X' _) ≫ X.toXL₀.f := by
    rw [Category.assoc, CorrespondenceModelLegs.ov, ← Category.assoc]
  let γ : XC₀ X X' a j hj := ⟨C, i ≫ w₁ X X' _, i ≫ w₂ X X' _, i ≫ wm X X' _, em₁, em₂, eo⟩
  refine ⟨{ toXC₀ := γ
            flat := ?_
            red := hred
            fin := ?_
            pr₁ := inferInstanceAs (IsProper (i ≫ w₁ X X' _))
            pr₂ := inferInstanceAs (IsProper (i ≫ w₂ X X' _))
            ext := ?_
            surj := ?_
            ex := ?_
            et₁ := GenericallyEtaleStability.genEt_comp _ _ _ hi₁ (et₁ X X' _ h hj1 hj)
            et₂ := GenericallyEtaleStability.genEt_comp _ _ _ hi₂ (et₂ X X' _ h hj1 hj) }⟩
  · rw [Category.assoc]; exact hflat
  · have e : pullback.lift (i ≫ w₁ X X' (c.J a j hj)) (i ≫ w₂ X X' _) (by rw [Category.assoc, Category.assoc, CorrespondenceModelLegs.ov]) =
        i ≫ pullback.lift (w₁ X X' (c.J a j hj)) (w₂ X X' _) (ov X X' _) := by
      apply pullback.hom_ext <;> simp only [γ, Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    rw [e]; infer_instance
  · intro T z z' e1 e2 e3
    rw [← cancel_mono i]
    simp only [γ, wm, w₁, w₂, Category.assoc] at e1 e2 e3
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simpa only [Category.assoc] using e3
      · simpa only [Category.assoc] using e2
    · simpa only [Category.assoc] using e1
  · intro Ω _ _ _ s z hs e
    have e' : (z ≫ i) ≫ IsogenyPullbackStructureMap X X' a j hj = spm s := by simpa only [γ, IsogenyPullbackStructureMap, Category.assoc] using e
    have hgen : ((i ≫ IsogenyPullbackStructureMap X X' a j hj).base (z.base (closedPoint Ω))).asIdeal = ⊥ := by
      have := spm_closedPoint_asIdeal_eq_bot₂ s hs
      rw [← e'] at this
      exact this
    obtain ⟨p, p', hc⟩ := (hgood _ hgen).2 Ω s (z ≫ i) hs e' rfl
    exact ⟨p, p', hconv s z p p' hc⟩
  · intro Ω _ _ _ s p p' hs hr
    obtain ⟨q, eq, hq⟩ := exW X X' a j hj h h2 h3 h6 hS hS' hj1 g hg Ω s p p' hs hr
    have hmem : q.base (closedPoint Ω) ∈ G X X' a j hj g := by
      have hgen : ((IsogenyPullbackStructureMap X X' a j hj).base (q.base (closedPoint Ω))).asIdeal = ⊥ := by
        have := spm_closedPoint_asIdeal_eq_bot₂ s hs
        rw [← eq] at this
        exact this
      refine ⟨hgen, fun Ω' _ _ _ s' q' hs' e' hq' => ?_⟩
      exact stab X X' a j hj h h1 h2 h3 hS hS' hj1 g hg (Or.inl (specializes_refl _)) Ω Ω' s s' q q' hs hs' eq e'
        rfl hq' ⟨p, p', hq⟩
    obtain ⟨z, hz⟩ := hlift Ω q s hs eq hmem
    refine ⟨z, hconv s z p p' ?_⟩
    subst hz; exact hq

end CorrespondenceModelExistence

theorem correspondenceModelExists_of (h : ModuliProblemHypotheses) (h1 : TorsInv) (h2 : KerPt) (h3 : LocalGroupProperties) (h6 : LevelModelGeometricPoints) : CorrespondenceModelsExist :=
  fun _ _ _ X X' a j hj hS hS' hj1 g hg => CorrespondenceModelExistence.nonempty_correspondence_of_mem_Tset X X' a j hj h h1 h2 h3 h6 hS hS' hj1 g hg
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ VLf)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace MarkedPointToModelPoint
variable {c : AllPlacesAboveLSetting}
theorem gen_any {O Ω : Type} [CommRing O] [Field Ω] (s : O →+* Ω) (hs : Function.Injective s) (t : Sp Ω) :
    ((spm s).base t).asIdeal = ⊥ := by
  change Ideal.comap s t.asIdeal = ⊥
  rw [@Ideal.eq_bot_of_prime Ω _ _ t.isPrime]
  exact Ideal.comap_bot_of_injective _ hs
theorem ptX (h : ModuliProblemHypotheses) (h3 : LocalGroupProperties) (h6 : LevelModelGeometricPoints) {S₀ : Set (c.ι × ℕ)} (X₀ : FlagLevelScheme c S₀) (hS : S₀ ⊆ SIw c.ι) (Ω : Type)
    [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : c.O₀ →+* Ω) (hs : Function.Injective s) (p : InfiniteLevelPoint c.D (s.comp c.s₀)) :
    ∃ x : Sp Ω ⟶ X₀.C, X₀.toXL₀.IsLevelPointOf s x p := by
  obtain ⟨y, z, hst⟩ := (h6 c S₀ hS Ω s hs).1 p
  have ey : y ≫ c.cx.S.f = spm s := by
    obtain ⟨u, -, hu⟩ := hst.1
    exact (h.objAt c.cx).2.1 Ω s y u hu
  have ez : ∀ x hx, z x hx ≫ (c.SubgroupSchemeAtPlace x.1 x.2).c₂ = y := by
    intro x hx
    obtain ⟨p', hp'⟩ := hst.2 x hx
    have hx' := hS hx
    have hlt : x.2 < 2 * Rank.r := hx'.2
    have hb : x.2 ≤ 2 * Rank.r := le_of_lt hlt
    have P := h.cjPts c.cx (c.w x.1) _ (c.SubgroupSchemeAtPlace x.1 x.2) c.E (c.v x.1) (c.lw x.1) Ω s (by omega) (Nat.sub_le _ _) hs
      (c.dl x.1 x.2) ((h3 c).1 x.1 x.2 hb).1
    exact IwahoriModel.IsogenyCorrespondence.HeckeCorrLegsFinite.ofP_eq_of_rel c.i.K.one_mem (IwahoriModel.IsogenyCorrespondence.HeckeCorrLegsFinite.rel_one p) (P.2.1 _ p p' hp').1 hst.1
  obtain ⟨m, hm1, hm2⟩ := X₀.lift (Sp Ω) y z inferInstance
    (fun t => ⟨t, specializes_refl t, by rw [ey]; exact gen_any s hs t⟩) ez
    (fun Ω' _ _ _ s' t hs' e => CorrespondenceClosureExistence.exists_stdAt_baseChange h h3 hS s s' hs hs' y z p t (by rw [← e, ey]) hst)
  refine ⟨m, ?_⟩
  have hz : (fun x hx => m ≫ X₀.pr x hx) = z := funext fun x => funext fun hx => hm2 x hx
  show StdAt c S₀ s (m ≫ X₀.π) (fun x hx => m ≫ X₀.pr x hx) p
  rw [hm1, hz]
  exact hst
theorem inj_sΩ : Function.Injective c.sΩ := Subtype.val_injective.comp c.rinj
theorem spm_subtype_comp_spm_r : spm c.𝒪.subtype ≫ spm c.r = spm c.sΩ := by
  rw [← Spec.map_comp]; rfl
theorem mulSingle_mem_levelGroup {S : Set (c.ι × ℕ)} {a : c.ι} {k : LocalGL₃ (c.v a)} (hk : k ∈ c.lv S a) :
    (Pi.mulSingle a k : GG c.v) ∈ c.LocalLevelStabiliser S := by
  simp only [AllPlacesAboveLSetting.lv, ParahoricSubgroup, Subgroup.mem_inf, Subgroup.mem_iInf] at hk
  simp only [AllPlacesAboveLSetting.LocalLevelStabiliser, LatticeChainStabiliser, Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_pi, Subgroup.mem_comap,
    Pi.evalMonoidHom_apply]
  refine ⟨fun b _ => ?_, fun x hx => ?_⟩
  · by_cases hb : b = a
    · subst hb; rw [Pi.mulSingle_eq_same]; exact hk.1
    · rw [Pi.mulSingle_eq_of_ne hb]; exact one_mem _
  · obtain ⟨x1, x2⟩ := x
    by_cases hb : x1 = a
    · subst hb; rw [Pi.mulSingle_eq_same]; exact hk.2 x2 hx
    · rw [Pi.mulSingle_eq_of_ne hb]; exact one_mem _
theorem inc_mulSingle_mem_KS (hm : ModelSchemeHypotheses) {S : Set (c.ι × ℕ)} {a : c.ι} {k : LocalGL₃ (c.v a)} (hk : k ∈ c.lv S a) :
    c.inc (Pi.mulSingle a k) ∈ c.SchemeLevelSubgroup S := by
  have hJ := mulSingle_mem_levelGroup hk
  have h3 := hm.grpM c
  refine ⟨(h3.2.2.1 _).2 fun b => ?_, ?_⟩
  · exact ((Subgroup.mem_inf.1 hJ).1 : _) b (Set.mem_univ b)
  · have e : (fun b => (c.lw b).cw (c.inc (Pi.mulSingle a k))) = (Pi.mulSingle a k : GG c.v) :=
      funext fun b => h3.2.1 _ b
    rw [e]; exact hJ
theorem one_mem_KS₂ (S : Set (c.ι × ℕ)) : (1 : c.D.G) ∈ c.SchemeLevelSubgroup S := by
  refine ⟨c.i.K.one_mem, ?_⟩
  have e : (fun b => (c.lw b).cw (1 : c.D.G)) = (1 : GG c.v) := funext fun b => map_one _
  rw [e]; exact one_mem _
theorem gen_eq (hm : ModelSchemeHypotheses) {S : Set (c.ι × ℕ)} (X : FlagLevelScheme c S) (hS : S ⊆ SIw c.ι) {x x' : Sp c.Ω ⟶ X.C}
    {q q' : InfiniteLevelPoint c.D (c.sΩ.comp c.s₀)} {k : c.D.G} (hk : k ∈ c.SchemeLevelSubgroup S) (hr : Rel k q q')
    (h1 : X.toXL₀.IsLevelPointOf c.sΩ x q) (h2 : X.toXL₀.IsLevelPointOf c.sΩ x' q') : x = x' := by
  have := ((hm.levelModelPoints c S hS c.Ω c.sΩ inj_sΩ).2 _ _ _ _ _ _ h1 h2).2 ⟨k, hk, hr⟩
  exact X.ext _ x x' this.1 fun y hy => congrFun (congrFun this.2 y) hy
theorem lieOver (R : GoodReductionInfiniteLevelPoints c) {S : Set (c.ι × ℕ)} (X : FlagLevelScheme c S) (p : R.P) {x : Sp c.Ω ⟶ X.C}
    (hx : X.toXL₀.IsLevelPointOf c.sΩ x (R.tpt p)) : x ≫ X.π = spm c.𝒪.subtype ≫ (R.pt p).1 ≫ c.a :=
  IwahoriModel.IsogenyCorrespondence.HeckeCorrLegsFinite.ofP_eq_of_rel c.i.K.one_mem (IwahoriModel.IsogenyCorrespondence.HeckeCorrLegsFinite.rel_one _) hx.1 (R.gen p)
theorem exists_integral_point_lift (h : ModuliProblemHypotheses) (hm : ModelSchemeHypotheses) (R : GoodReductionInfiniteLevelPoints c) {S : Set (c.ι × ℕ)} (X : FlagLevelScheme c S) (hS : S ⊆ SIw c.ι) (p : R.P) :
    ∃ z : Sp c.𝒪 ⟶ X.C, z ≫ X.π = (R.pt p).1 ≫ c.a ∧ X.toXL₀.IsLevelPointOf c.sΩ (spm c.𝒪.subtype ≫ z) (R.tpt p) := by
  obtain ⟨x, hx⟩ := ptX h hm.grpM hm.levelModelPoints X hS c.Ω c.sΩ inj_sΩ (R.tpt p)
  have := X.isProperProj
  obtain ⟨z, ⟨hz1, hz2⟩, -⟩ := _root_.UnitaryShimuraModels.ReductionValuativeLifting.existsUnique_valuative_lift c.𝒪 X.π x ((R.pt p).1 ≫ c.a) (lieOver R X p hx)
  exact ⟨z, hz1, hz2 ▸ hx⟩
theorem comp_structureMap_eq_specMap (R : GoodReductionInfiniteLevelPoints c) {S : Set (c.ι × ℕ)} (X : FlagLevelScheme c S) (p : R.P) (z : Sp c.𝒪 ⟶ X.C)
    (hz : z ≫ X.π = (R.pt p).1 ≫ c.a) : z ≫ X.toXL₀.f = spm c.r := by
  show z ≫ X.π ≫ c.S.f = _
  rw [← Category.assoc, hz, Category.assoc, c.sq.w, ← Category.assoc, (R.pt p).2, Category.id_comp]
def toPt {S : Set (c.ι × ℕ)} {X : FlagLevelScheme c S} (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (z : Sp c.𝒪 ⟶ X.C)
    (hz : z ≫ X.toXL₀.f = spm c.r) : M.A.Pt :=
  ⟨M.sq.lift z (𝟙 _) (by rw [hz, Category.id_comp]), M.sq.lift_snd _ _ _⟩
theorem up_toPt {S : Set (c.ι × ℕ)} {X : FlagLevelScheme c S} (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (z : Sp c.𝒪 ⟶ X.C)
    (hz : z ≫ X.toXL₀.f = spm c.r) : M.up (toPt M z hz) = z := M.sq.lift_fst _ _ _
theorem pt_ext {S : Set (c.ι × ℕ)} (X : FlagLevelScheme c S) (M : ModelBaseChange₃ c.toCy X.toXL₀.f) {y₁ y₂ : M.A.Pt}
    (h1 : M.up y₁ ≫ X.π = M.up y₂ ≫ X.π) (h2 : spm c.𝒪.subtype ≫ M.up y₁ = spm c.𝒪.subtype ≫ M.up y₂) :
    y₁ = y₂ := by
  have := X.isProperProj
  have hu := (_root_.UnitaryShimuraModels.ReductionValuativeLifting.existsUnique_valuative_lift c.𝒪 X.π (spm c.𝒪.subtype ≫ M.up y₁) (M.up y₁ ≫ X.π)
    (by rw [Category.assoc])).unique ⟨rfl, rfl⟩ ⟨h1.symm, h2.symm⟩
  apply Subtype.ext
  exact M.sq.hom_ext hu (by rw [y₁.2, y₂.2])
def ptF (h : ModuliProblemHypotheses) (hm : ModelSchemeHypotheses) (R : GoodReductionInfiniteLevelPoints c) {S : Set (c.ι × ℕ)} (X : FlagLevelScheme c S) (hS : S ⊆ SIw c.ι)
    (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (p : R.P) : M.A.Pt :=
  toPt M (exists_integral_point_lift h hm R X hS p).choose (comp_structureMap_eq_specMap R X p _ (exists_integral_point_lift h hm R X hS p).choose_spec.1)
theorem ptF_spec (h : ModuliProblemHypotheses) (hm : ModelSchemeHypotheses) (R : GoodReductionInfiniteLevelPoints c) {S : Set (c.ι × ℕ)} (X : FlagLevelScheme c S) (hS : S ⊆ SIw c.ι)
    (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (p : R.P) : M.up (ptF h hm R X hS M p) ≫ X.π = (R.pt p).1 ≫ c.a ∧
    X.toXL₀.IsLevelPointOf c.sΩ (spm c.𝒪.subtype ≫ M.up (ptF h hm R X hS M p)) (R.tpt p) := by
  rw [ptF, up_toPt]
  exact (exists_integral_point_lift h hm R X hS p).choose_spec
theorem pt_f (R : GoodReductionInfiniteLevelPoints c) (q : R.P) : ((R.pt q).1 ≫ c.a) ≫ c.S.f = spm c.r := by
  rw [Category.assoc, c.sq.w, ← Category.assoc, (R.pt q).2, Category.id_comp]
theorem ptF_surjective₂ (h : ModuliProblemHypotheses) (hm : ModelSchemeHypotheses) (R : GoodReductionInfiniteLevelPoints c) {S : Set (c.ι × ℕ)} (X : FlagLevelScheme c S) (hS : S ⊆ SIw c.ι)
    (M : ModelBaseChange₃ c.toCy X.toXL₀.f) : Function.Surjective (ptF h hm R X hS M) := by
  intro y
  have hzf : M.up y ≫ X.toXL₀.f = spm c.r := by
    show y.1 ≫ M.b ≫ X.toXL₀.f = _
    rw [M.sq.w, ← Category.assoc, y.2, Category.id_comp]
  obtain ⟨q, hq⟩ := X.surj c.Ω c.sΩ (spm c.𝒪.subtype ≫ M.up y) inj_sΩ (by rw [Category.assoc, hzf, spm_subtype_comp_spm_r])
  obtain ⟨y', hy'⟩ : ∃ y' : c.A.Lifts, y'.1 ≫ c.a = M.up y ≫ X.π :=
    ⟨⟨c.sq.lift (M.up y ≫ X.π) (𝟙 _) (by rw [Category.id_comp, Category.assoc]; exact hzf), c.sq.lift_snd _ _ _⟩,
      c.sq.lift_fst _ _ _⟩
  obtain ⟨p, hp1, hp2⟩ := R.surj y' q (by rw [hy', ← Category.assoc]; exact hq.1)
  refine ⟨p, pt_ext X M ?_ ?_⟩
  · rw [(ptF_spec h hm R X hS M p).1, hp2, hy']
  · exact gen_eq hm X hS (one_mem_KS₂ S) (IwahoriModel.IsogenyCorrespondence.HeckeCorrLegsFinite.rel_one _) (ptF_spec h hm R X hS M p).2
      (by rw [hp1]; exact hq)
theorem ptF_mv_of_mem_lv (h : ModuliProblemHypotheses) (hm : ModelSchemeHypotheses) (R : GoodReductionInfiniteLevelPoints c) {S : Set (c.ι × ℕ)} (X : FlagLevelScheme c S) (hS : S ⊆ SIw c.ι)
    (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (p : R.P) (a : c.ι) (k : LocalGL₃ (c.v a)) (hk : k ∈ c.lv S a) :
    ptF h hm R X hS M (R.mv p a k) = ptF h hm R X hS M p := by
  have hK := inc_mulSingle_mem_KS hm hk
  have s1 := ptF_spec h hm R X hS M (R.mv p a k)
  have s0 := ptF_spec h hm R X hS M p
  have hx : spm c.𝒪.subtype ≫ M.up (ptF h hm R X hS M (R.mv p a k)) =
      spm c.𝒪.subtype ≫ M.up (ptF h hm R X hS M p) := (gen_eq hm X hS hK (R.rel p _) s0.2 s1.2).symm
  refine pt_ext X M ?_ hx
  rw [s1.1, s0.1]
  refine IwahoriModel.IsogenyCorrespondence.AmbientCorrespondenceLifts.eq_gen c.toCy (by rw [pt_f, pt_f]) ?_
  rw [← lieOver R X _ s1.2, ← lieOver R X _ s0.2, hx]
theorem closed {S : Set (c.ι × ℕ)} (X : FlagLevelScheme c S) (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (x : M.A.SpecialFibrePoints₂) :
    ∃ y : M.A.Pt, y.red = x := by
  let _ := c.sΩ.toAlgebra
  have := X.flat
  have : LocallyOfFiniteType c.S.f := by
    have := c.proj.isProper
    rw [← c.jf]; infer_instance
  have := X.isProperProj
  have : LocallyOfFiniteType X.toXL₀.f := by show LocallyOfFiniteType (X.π ≫ c.S.f); infer_instance
  have : FaithfulSMul c.O₀ c.Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 inj_sΩ
  have := IwahoriModel.IsogenyCorrespondence.AmbientCorrespondenceLifts.alg_sΩ c.toCy
  have hz : M.uq x ≫ X.toXL₀.f = spm c.sκ := by
    show x.1 ≫ M.b ≫ X.toXL₀.f = _
    rw [M.sq.w, ← Category.assoc, x.2, ← Spec.map_comp]; rfl
  have hg := ((_root_.UnitaryShimuraModels.clos_holds c.O₀ (FractionRing c.O₀)).2 X.C _ X.toXL₀.f _ _
    (IsPullback.of_hasPullback _ (spm (algebraMap c.O₀ (FractionRing c.O₀))))).2.1 ((M.uq x) (closedPoint _))
  obtain ⟨z, hz1, hz2⟩ := _root_.UnitaryShimuraModels.specL_holds c.O₀ c.Ω c.𝒪 c.r rfl X.C X.toXL₀.f (M.uq x) hz hg
  refine ⟨toPt M z hz1, Subtype.ext ?_⟩
  show spm (residue c.𝒪) ≫ (toPt M z hz1).1 = x.1
  exact M.sq.hom_ext (by rw [Category.assoc]; exact (congrArg (spm (residue c.𝒪) ≫ ·) (up_toPt M z hz1)).trans hz2)
    (by rw [Category.assoc, (toPt M z hz1).2, Category.comp_id, x.2])
end MarkedPointToModelPoint
theorem ptS_of (h : ModuliProblemHypotheses) (hm : ModelSchemeHypotheses) (hh : LocalHeckeResults) : PtS := fun c R S X M hS =>
  ⟨MarkedPointToModelPoint.ptF h hm R X hS M, fun p => MarkedPointToModelPoint.ptF_spec h hm R X hS M p, MarkedPointToModelPoint.ptF_surjective₂ h hm R X hS M,
    fun p a k hk => MarkedPointToModelPoint.ptF_mv_of_mem_lv h hm R X hS M p a k hk, MarkedPointToModelPoint.closed X M⟩
end UnitaryVanishing
end
end
