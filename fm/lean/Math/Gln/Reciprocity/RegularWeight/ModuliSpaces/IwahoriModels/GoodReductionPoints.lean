import Gln.Reciprocity.RegularWeight.ModuliSpaces.AutomorphyFactor.CocycleData
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.BaseSchemes
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.InfiniteLevelSubspaces
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.CorrespondenceFibreCount
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.InfiniteLevelPoints
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace UnitaryVanishing
namespace GoodReductionAboveL
open IwahoriModel (Rank LocalGL₃ HasBoundedDenominators IsRed)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints KEq)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG IwahoriModel.IsogenyCorrespondence IwahoriModel.IsogenyCorrespondence.SpecMapAffineFactorization IwahoriModel.IsogenyCorrespondence.LocalRingModelLevel IwahoriModel.IsogenyCorrespondence.LocalRingModelExistence IwahoriModel.IsogenyCorrespondence.LocalRingModelReduction
variable {c : Cy} {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E} {w : c.D.I}

theorem red_core₂ (hT : IsogenyReductionCommonRing) {q q' : InfiniteLevelPoint c.D (c.sΩ.comp c.s₀)} {u u' : NaiveModuliObject c.i c.κ} {T : Type} [CommRing T] [IsNoetherianRing T]
    [IsLocalRing T] (ρ : T →+* c.𝒪) [IsLocalHom ρ] (hi : Function.Injective ρ) (hn : ValuedInNumberField ρ) {uT uT' : NaiveModuliObject c.i T}
    (hk : KEq uT.X uT.u.pol c.i.t) (hk' : KEq uT'.X uT'.u.pol c.i.t) (hv : KEq u.X u.u.pol c.i.t) (hv' : KEq u'.X u'.u.pol c.i.t)
    {u₁ u₁' : NaiveModuliObject c.i c.Ω} {θ : Hom q.X u₁.X} {θ' : Hom q'.X u₁'.X} (lv : IwahoriModel.IsogenyCorrespondence.IsLevelImageBy c.i q u₁ θ) (lv' : IwahoriModel.IsogenyCorrespondence.IsLevelImageBy c.i q' u₁' θ')
    {g₁ : u₁.X.A ⟶ uT.X.A} {g₁' : u₁'.X.A ⟶ uT'.X.A} (n₁ : IsBaseChangeUpToLocallyTrivial (c.𝒪.subtype.comp ρ) uT u₁ g₁)
    (n₁' : IsBaseChangeUpToLocallyTrivial (c.𝒪.subtype.comp ρ) uT' u₁' g₁') {gv : u.X.A ⟶ uT.X.A} {gv' : u'.X.A ⟶ uT'.X.A}
    (nv : IsBaseChangeUpToLocallyTrivial ((residue c.𝒪).comp ρ) uT u gv) (nv' : IsBaseChangeUpToLocallyTrivial ((residue c.𝒪).comp ρ) uT' u' gv') (φT : Hom uT.X uT'.X)
    (φ₁ : Hom u₁.X u₁'.X) (φ : Hom u.X u'.X) (h₁ : Hom.m φ₁ ≫ g₁' = g₁ ≫ Hom.m φT) (h₂ : Hom.m φ ≫ gv' = gv ≫ Hom.m φT)
    {sp : c.D.V →+ u.X.P c.κ} {sp' : c.D.V →+ u'.X.P c.κ} (hs : (mk₂ ρ hi hn hk hv lv n₁ nv).spc sp)
    (hs' : (mk₂ ρ hi hn hk' hv' lv' n₁' nv').spc sp') (lw : PELLocalDataAtPlace c.D c.L w v) (δ : LocalGL₃ v) (hrel : Rel (lw.inc δ) q q')
    (hB : HasBoundedDenominators c.L.l 1 δ)
    (hatt : ∀ y, Hom.app φ₁ _ (Hom.app θ _ (q.μ.η (lw.inc δ • y))) = Hom.app θ' _ (q'.μ.η (c.L.l • y))) :
    (∀ y, Hom.app φ _ (sp (lw.inc δ • y)) = sp' (c.L.l ^ 1 • y)) ∧
    IsRed c.L w 1 δ (X := toAbelianSchemeWithAction u) (Y := toAbelianSchemeWithAction u') (pcl _) (pcl _) (sp.comp lw.ι₁) (sp.comp lw.ι₂) (sp'.comp lw.ι₁)
      (sp'.comp lw.ι₂) φ := by
  have : IsIso (Hom.m θ') := lv'.1
  obtain ⟨ι', hι⟩ := UnitaryShimuraModels.Lvc.exists_inv θ'
  have hback : ∀ (x : q'.X.P c.Ω), Hom.app ι' _ (Hom.app θ' _ x) = x := fun x => Subtype.ext (by
    rw [Hom.app_val, Hom.app_val, hι, Category.assoc, IsIso.hom_inv_id, Category.comp_id])
  have hq1 : ∀ y, Hom.app (Hom.comp ι' (Hom.comp φ₁ θ)) _ (q.μ.η (lw.inc δ • y)) = q'.μ.η (c.L.l ^ 1 • y) := fun y => by
    rw [Hom.comp_app, Hom.comp_app, hatt, hback, pow_one]
  have hq2 : Hom.m (Hom.comp ι' (Hom.comp φ₁ θ)) ≫ (Hom.m θ' ≫ g₁') = (Hom.m θ ≫ g₁) ≫ Hom.m φT := by
    rw [Hom.comp_m, Hom.comp_m, hι, Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc, h₁, Category.assoc]
  exact (fun h => ⟨h.1, h.2.2⟩) (hT c.k c.D c.L w E v lw c.Ω (c.sΩ.comp c.s₀) c.𝒪 T ρ c.i.t q q' ((mk₂ ρ hi hn hk hv lv n₁ nv).toIntegralModel sp hs)
    ((mk₂ ρ hi hn hk' hv' lv' n₁' nv').toIntegralModel sp' hs') δ 1 (Hom.comp ι' (Hom.comp φ₁ θ)) φT φ hi c.ht (t_pos c) hrel hB hq1 hq2 h₂)

theorem redJ₂ (hO : ObjAt) (hS : SpecializationMapOntoTorsion) (hM : IsogenyReductionAlgebraicModels) (hT : IsogenyReductionCommonRing) (hR : RelCalc) {q q' : InfiniteLevelPoint c.D (c.sΩ.comp c.s₀)}
    {u u' : NaiveModuliObject c.i c.κ} (m : LocalRingModelData c q u) (m' : LocalRingModelData c q' u') {sp : c.D.V →+ u.X.P c.κ} {sp' : c.D.V →+ u'.X.P c.κ}
    (hs : m.spc sp) (hs' : m'.spc sp') (lw : PELLocalDataAtPlace c.D c.L w v) {j : ℕ} (J : HeckeCorrespondenceScheme c.toCx w j) (δ : LocalGL₃ v) (hB : HasBoundedDenominators c.L.l 1 δ)
    (z : Sp c.𝒪 ⟶ J.C) (φ : Hom u.X u'.X) (hpt : IsPt J c.sΩ (lw.inc δ) (spm c.𝒪.subtype ≫ z) q q')
    (hrep : J.Rep c.sκ (spm (residue c.𝒪) ≫ z) u u' φ) :
    (∀ y, Hom.app φ _ (sp (lw.inc δ • y)) = sp' (c.L.l ^ 1 • y)) ∧
    IsRed c.L w 1 δ (X := toAbelianSchemeWithAction u) (Y := toAbelianSchemeWithAction u') (pcl _) (pcl _) (sp.comp lw.ι₁) (sp.comp lw.ι₂) (sp'.comp lw.ι₁)
      (sp'.comp lw.ι₂) φ := by
  obtain ⟨hrel, u₁, u₁', φ₁, ⟨θ, θ', lv, lv', hatt⟩, hrep₁⟩ := hpt
  have a₂ := J.at₂ hrep₁
  have a₁ := J.at₁ hrep₁
  have b₂ := J.at₂ hrep
  have b₁ := J.at₁ hrep
  have hz₀ : z ≫ J.c₂ ≫ c.S.f = spm c.r := eq_specMap_of_subtype_comp _ c.r (by
    have := (hO c.toCx).2.1 _ _ _ _ a₂
    rw [Category.assoc, Category.assoc] at this
    exact this)
  have := locallyOfFiniteType_heckeCorrespondence J
  obtain ⟨T, _, _, _, ρ, _, sT, zT, hi, hn, hc, hzT, hf⟩ := loc_ex c.algQ c.r c.nf (J.c₂ ≫ c.S.f) z hz₀
  obtain ⟨uT, aT⟩ := (hO c.toCx).1 T sT (zT ≫ J.c₂) (by rw [Category.assoc, hf])
  obtain ⟨uT', aT'⟩ := (hO c.toCx).1 T sT (zT ≫ J.c₁) (by rw [Category.assoc, J.ov, hf])
  obtain ⟨φT, hφT⟩ := J.ex sT zT uT uT' aT aT'
  have eΩ : (c.𝒪.subtype.comp ρ).comp sT = c.sΩ := by rw [RingHom.comp_assoc, hc]
  have eκ : ((residue c.𝒪).comp ρ).comp sT = c.sκ := by rw [RingHom.comp_assoc, hc]
  have zΩ : spm (c.𝒪.subtype.comp ρ) ≫ zT = spm c.𝒪.subtype ≫ z := by rw [specMap_comp₂₀, Category.assoc, hzT]
  have zκ : spm ((residue c.𝒪).comp ρ) ≫ zT = spm (residue c.𝒪) ≫ z := by rw [specMap_comp₂₀, Category.assoc, hzT]
  obtain ⟨g₁, n₁⟩ := exists_baseChange_of_at hO (c.𝒪.subtype.comp ρ) aT (s' := c.sΩ) (v := u₁) (by rw [← Category.assoc, zΩ]; exact a₂) eΩ
  obtain ⟨g₁', n₁'⟩ := exists_baseChange_of_at hO (c.𝒪.subtype.comp ρ) aT' (s' := c.sΩ) (v := u₁') (by rw [← Category.assoc, zΩ]; exact a₁) eΩ
  obtain ⟨g₀, n₀⟩ := exists_baseChange_of_at hO ((residue c.𝒪).comp ρ) aT (s' := c.sκ) (v := u) (by rw [← Category.assoc, zκ]; exact b₂) eκ
  obtain ⟨g₀', n₀'⟩ := exists_baseChange_of_at hO ((residue c.𝒪).comp ρ) aT' (s' := c.sκ) (v := u') (by rw [← Category.assoc, zκ]; exact b₁) eκ
  have hk := polarisationKernelEq_of_objectAt hO aT
  have hk' := polarisationKernelEq_of_objectAt hO aT'
  have hv := polarisationKernelEq_of_objectAt hO b₂
  have hv' := polarisationKernelEq_of_objectAt hO b₁
  obtain ⟨sp₀, hs₀⟩ := (mk₂ ρ hi hn hk hv lv n₁ n₀).exists_specializationMap hS
  obtain ⟨sp₀', hs₀'⟩ := (mk₂ ρ hi hn hk' hv' lv' n₁' n₀').exists_specializationMap hS
  obtain ⟨ε, he, hne⟩ := cmp hO hS hM hR lw m _ hs hs₀ b₂
  obtain ⟨ε', he', hne'⟩ := cmp hO hS hM hR lw m' _ hs' hs₀' b₁
  have nv := naive_baseChange_precomp n₀ hne
  have nv' := naive_baseChange_precomp n₀' hne'
  have hs₁ : (mk₂ ρ hi hn hk hv lv n₁ nv).spc sp := fun y => by
    obtain ⟨x, h1, h2, h3⟩ := hs₀ y
    refine ⟨x, h1, h2, h3.trans ?_⟩
    rw [← he y, Hom.app_val, Category.assoc]
  have hs₁' : (mk₂ ρ hi hn hk' hv' lv' n₁' nv').spc sp' := fun y => by
    obtain ⟨x, h1, h2, h3⟩ := hs₀' y
    refine ⟨x, h1, h2, h3.trans ?_⟩
    rw [← he' y, Hom.app_val, Category.assoc]
  obtain ⟨φ₂, h₂⟩ := UnitaryShimuraModels.IntegralPointsContraction.exists_hom_baseChange₂ n₁.1 n₁'.1 φT
  obtain ⟨φ₃, h₃⟩ := UnitaryShimuraModels.IntegralPointsContraction.exists_hom_baseChange₂ nv.1 nv'.1 φT
  have r₂ := J.bc (c.𝒪.subtype.comp ρ) u₁ u₁' φ₂ g₁ g₁' hφT n₁ n₁' h₂
  have r₃ := J.bc ((residue c.𝒪).comp ρ) u u' φ₃ _ _ hφT nv nv' h₃
  rw [eΩ, zΩ] at r₂
  rw [eκ, zκ] at r₃
  have e₂ : φ₁ = φ₂ := (J.eq_iff hrep₁ r₂).1 rfl
  have e₃ : φ = φ₃ := (J.eq_iff hrep r₃).1 rfl
  subst e₂ e₃
  exact red_core₂ hT ρ hi hn hk hk' hv hv' lv lv' n₁ n₁' nv nv' φT φ₁ φ h₂ h₃ hs₁ hs₁' lw δ hrel hB hatt
theorem next_fin (h : ModuliProblemHypotheses) (c : AllPlacesAboveLSetting) (s : Finset c.ι) : ∀ g : GG c.v, (∀ a ∉ s, g a = 1) →
    ∀ (q : InfiniteLevelPoint c.D (c.sΩ.comp c.s₀)) (y : c.A.Lifts), c.cx.IsPointOfTowerPoint c.sΩ q (spm c.𝒪.subtype ≫ y.1 ≫ c.a) →
    ∃ (q' : InfiniteLevelPoint c.D (c.sΩ.comp c.s₀)) (y' : c.A.Lifts), Rel (c.inc g) q q' ∧
      c.cx.IsPointOfTowerPoint c.sΩ q' (spm c.𝒪.subtype ≫ y'.1 ≫ c.a) := by
  have hR' := h.relCalc c.k c.D c.Ω (c.sΩ.comp c.s₀)
  refine Finset.induction_on s ?_ ?_
  · intro g hg q y hq
    have e : g = 1 := funext fun a => hg a (by simp)
    subst e
    exact ⟨q, y, by rw [map_one]; exact hR'.1 q, hq⟩
  · intro a s ha ih g hg q y hq
    obtain ⟨q₁, y₁, r₁, h₁⟩ := ih (Function.update g a 1) (fun b hb => by
      by_cases e : b = a
      · subst e; simp
      · rw [Function.update_of_ne e]; exact hg b (by simp [e, hb])) q y hq
    obtain ⟨q₂, y₂, r₂, h₂, -⟩ := next_ex (c := c.toCy) h.relCalc h.act h.lvCalc h.entry h.dict h.correspondenceExists h.cjPts h.corrOf
      (c.lw a) q₁ y₁ h₁ (g a)
    refine ⟨q₂, y₂, ?_, h₂⟩
    have e : g = Function.update g a 1 * Pi.mulSingle a (g a) := by
      funext b
      by_cases e : b = a
      · subst e; simp
      · simp [Function.update_of_ne e, Pi.mulSingle_eq_of_ne e]
    rw [e, map_mul, c.inc_one]
    exact hR'.2.1 _ _ _ _ _ r₁ r₂

theorem next_all (h : ModuliProblemHypotheses) (c : AllPlacesAboveLSetting) (q : InfiniteLevelPoint c.D (c.sΩ.comp c.s₀)) (y : c.A.Lifts)
    (hq : c.cx.IsPointOfTowerPoint c.sΩ q (spm c.𝒪.subtype ≫ y.1 ≫ c.a)) (g : GG c.v) :
    ∃ (q' : InfiniteLevelPoint c.D (c.sΩ.comp c.s₀)) (y' : c.A.Lifts), Rel (c.inc g) q q' ∧
      c.cx.IsPointOfTowerPoint c.sΩ q' (spm c.𝒪.subtype ≫ y'.1 ≫ c.a) ∧ (g = 1 → q' = q ∧ y' = y) := by
  by_cases hg : g = 1
  · subst hg
    exact ⟨q, y, by rw [map_one]; exact (h.relCalc c.k c.D c.Ω (c.sΩ.comp c.s₀)).1 q, hq, fun _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨q', y', r, h'⟩ := next_fin h c Finset.univ g (fun a ha => absurd (Finset.mem_univ a) ha) q y hq
    exact ⟨q', y', r, h', fun e => absurd e hg⟩
end GoodReductionAboveL
open GoodReductionAboveL IwahoriModel.IsogenyCorrespondence IwahoriModel.IsogenyCorrespondence.LocalRingModelLevel IwahoriModel.IsogenyCorrespondence.LocalRingModelExistence IwahoriModel.IsogenyCorrespondence.LocalRingModelReduction _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG
open _root_.UnitaryShimuraModels (spm)
open IwahoriModel (Rank)
variable [Rank]

theorem ptEx_of (h : ModuliProblemHypotheses) (hm : ModelSchemeHypotheses) : InfiniteLevelPointsExist := by
  intro c
  choose tq ty h₁ h₂ h₃ using fun p : IntegralTowerPoint c.toCy × GG c.v => next_all h c p.1.q p.1.y p.1.h p.2
  have hu : ∀ p, ∃ u : NaiveModuliObject c.i c.κ, c.cx.IsObjectAtPoint c.sκ (spm (residue c.𝒪) ≫ (ty p).1 ≫ c.a) u :=
    fun p => (h.objAt c.cx).1 _ _ _ (κ_over (ty p))
  choose u hu using hu
  have hmd : ∀ p, Nonempty (LocalRingModelData c.toCy (tq p) (u p)) := fun p => nonempty_model_at_integral_point h.objAt ⟨lift_f _, h₂ p⟩ (hu p)
  let m := fun p => (hmd p).some
  choose sp hs using fun p => (m p).exists_specializationMap h.spCalc
  have hR' := h.relCalc c.k c.D c.Ω (c.sΩ.comp c.s₀)
  have hrel : ∀ (p : IntegralTowerPoint c.toCy × GG c.v) g, Rel (c.inc g) (tq p) (tq (p.1, p.2 * g)) := fun p g => by
    have := hR'.2.1 _ _ _ _ _ (hR'.2.2.1 _ _ _ (h₁ p)) (h₁ (p.1, p.2 * g))
    rwa [map_mul, inv_mul_cancel_left] at this
  have : IsAlgClosed c.κ := EtaleCohomologyTheory.Trait.cl' (O := c.𝒪) (K := c.Ω)
  have hsp := fun p => (h.spCalc c.k c.D c.Ω _ c.𝒪 (m p).T (m p).ρ c.i.t (tq p)).2 ((m p).toIntegralModel (sp p) (hs p))
  exact ⟨{
    P := IntegralTowerPoint c.toCy × GG c.v
    act := fun p g => (p.1, p.2 * g)
    act_one := fun p => Prod.ext rfl (mul_one _)
    act_mul := fun p a b => Prod.ext rfl (mul_assoc _ _ _).symm
    tpt := tq
    rel := hrel
    pt := ty
    gen := h₂
    surj := fun y q hq => ⟨(⟨q, y, hq⟩, 1), (h₃ (⟨q, y, hq⟩, 1) rfl).1, (h₃ (⟨q, y, hq⟩, 1) rfl).2⟩
    u := u
    holds_at_field := fun p => by
      show c.cx.IsObjectAtPoint c.sκ ((ty p).red.1 ≫ c.ia) (u p)
      rw [lifts_reduction_comp_inclusion_eq]; exact hu p
    pol := fun p => ((h.objAt c.cx).2.2.2.1 c.κ c.sκ _ _ (hu p)).2.2
    rk := fun p => (h.objAt c.cx).2.2.2.2.2.2 c.κ c.sκ _ _ (hu p)
    sp := sp
    specializationSurjTorsion := fun p n x hn hx => ((hsp p).2.2.1 n x hn hx).imp fun _ e => e.2
    sp₁ := fun p a => ((hsp p).2.2.2.2 c.L (c.w a) c.E (c.v a) (c.lw a)).1
    sp₂ := fun p a => ((hsp p).2.2.2.2 c.L (c.w a) c.E (c.v a) (c.lw a)).2
    isog := fun p a δ r hb => by
      have hr : Rel ((c.lw a).inc δ) (tq p) (tq (p.1, p.2 * Pi.mulSingle a δ)) := by
        rw [← c.inc_one]; exact hrel p _
      obtain ⟨φ, hp, hred⟩ := h.isogM c.k c.D c.L (c.w a) c.E (c.v a) (c.lw a) c.Ω _ c.𝒪 (m p).T
        (m (p.1, p.2 * Pi.mulSingle a δ)).T (m p).ρ (m (p.1, p.2 * Pi.mulSingle a δ)).ρ c.i.t
        (tq p) (tq (p.1, p.2 * Pi.mulSingle a δ)) ((m p).toIntegralModel (sp p) (hs p)) ((m _).toIntegralModel (sp _) (hs _)) δ r c.algQ
        (l_zero c.toCy) (m p).nf (m _).nf c.ht (t_pos c.toCy) hr hb
      exact ⟨φ, hred, lvl_of h.spCalc (m p) (m _) (hs p) (hs _) (c.lw a) δ r hb φ hp, hp⟩
    redJ := fun a j J p _ h4 δ hδ z φ hpt hrep => by
      have hB := ((h.latT c.E (c.v a) c.L.l (c.lw a).deg).2.1 j h4 δ hδ).1
      obtain ⟨hp, hred⟩ := redJ₂ h.objAt h.spCalc h.isogM h.isogT h.relCalc (m p) (m _) (hs p) (hs _) (c.lw a) J δ hB
        z φ hpt hrep
      exact ⟨hred, lvl_of h.spCalc (m p) (m _) (hs p) (hs _) (c.lw a) δ 1 hB φ hp, hp⟩ }⟩
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace PointIsomorphismAt
variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ}

theorem pt_eq (R : GoodReductionInfiniteLevelPoints c) (X : FlagLevelScheme c (sJ Jf)) (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (pt : R.P → M.A.Pt) (hM : R.IsPtM M pt)
    (p : R.P) : M.uq (pt p).red ≫ X.π = (R.pt p).red.1 ≫ c.ia := by
  rw [IwahoriModel.IsogenyCorrespondence.LocalRingModelReduction.lifts_reduction_comp_inclusion_eq, ← (hM p).1]
  simp only [ModelBaseChange₃.uq, ModelBaseChange₃.up, Category.assoc]
  rfl

theorem spm_ringHom_id_comp {T : Type} [CommRing T] {Y : SmallScheme₄} (x : Sp T ⟶ Y) : spm (RingHom.id T) ≫ x = x := by
  simp [spm]

theorem isoAt (h : ModuliProblemHypotheses) (R : GoodReductionInfiniteLevelPoints c) (X : FlagLevelScheme c (sJ Jf)) (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (pt : R.P → M.A.Pt)
    (hM : R.IsPtM M pt) (p : R.P) (K : IsogenyChainsAtPoint X c.sκ (M.uq (pt p).red)) :
    ∃ θ : Hom (R.u p).X K.u.X, IsIso (Hom.m θ) ∧ IsOrderLinearHom (R.u p).ι K.u.ι θ := by
  have hu : c.cx.IsObjectAtPoint c.sκ (M.uq (pt p).red ≫ X.π) (R.u p) := by rw [pt_eq R X M pt hM p]; exact R.holds_at_field p
  obtain ⟨g, hg⟩ := ((h.objAt c.cx).2.2.1 c.κ c.κ c.sκ (RingHom.id c.κ) _ K.u (R.u p) K.hu).1
    (by rw [RingHom.id_comp, spm_ringHom_id_comp]; exact hu)
  obtain ⟨θ, hθ, hi, hl, -⟩ := (h.objAt c.cx).2.2.2.2.2.1 c.κ K.u (R.u p) c.sκ g hg
  exact ⟨θ, hθ ▸ hi, hl⟩

end PointIsomorphismAt
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf AbelianSchemeWithAction Tgt IsRed IsLinearQuasiInvertible IsPol SplitPlaceIdempotents LocalIsogenyCalculus IsoBy)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace InfiniteLevelPointLift
variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ}

theorem iso_at (h : ModuliProblemHypotheses) {x : Sp c.κ ⟶ c.S.X} {u v : NaiveModuliObject c.i c.κ} (hu : c.cx.IsObjectAtPoint c.sκ x u) (hv : c.cx.IsObjectAtPoint c.sκ x v) :
    ∃ θ : Hom v.X u.X, IsBaseChangeUpToLocallyTrivial (RingHom.id c.κ) u v (Hom.m θ) ∧ IsIso (Hom.m θ) ∧ IsOrderLinearHom v.ι u.ι θ ∧
      IwahoriModel.Mult (pcl v) (pcl u) θ 1 ∧ Lvl 1 v u θ := by
  obtain ⟨g, hg⟩ := ((h.objAt c.cx).2.2.1 c.κ c.κ c.sκ (RingHom.id c.κ) _ u v hu).1
    (by rw [RingHom.id_comp, PointIsomorphismAt.spm_ringHom_id_comp]; exact hv)
  obtain ⟨θ, hθ, hi, hl, hm, hv⟩ := (h.objAt c.cx).2.2.2.2.2.1 c.κ u v c.sκ g hg
  subst hθ
  exact ⟨θ, hg, hi, hl, hm, hv⟩

theorem sΩ_inj (c : AllPlacesAboveLSetting) : Function.Injective c.sΩ := Subtype.val_injective.comp c.rinj

theorem eq_of_ofP_of_ofP (hm : ModelSchemeHypotheses) {p : InfiniteLevelPoint c.D (c.sΩ.comp c.s₀)} (hp : Rel 1 p p) {x x' : Sp c.Ω ⟶ c.S.X}
    (h : c.cx.IsPointOfTowerPoint c.sΩ p x) (h' : c.cx.IsPointOfTowerPoint c.sΩ p x') : x = x' :=
  (((hm.levelModelPoints c ∅ (Set.empty_subset _) c.Ω c.sΩ (sΩ_inj c)).2 x (fun _ hx => hx.elim) p x' (fun _ hx => hx.elim) p
    ⟨h, fun _ hx => hx.elim⟩ ⟨h', fun _ hx => hx.elim⟩).2 ⟨1, LevelSubgroupCosets.levelSubgroup_one_mem, hp⟩).1

theorem lift_f (y : c.A.Lifts) : (y.1 ≫ c.a) ≫ c.S.f = spm c.r := by
  rw [Category.assoc, c.sq.w, ← Category.assoc, y.2, Category.id_comp]

theorem inner (h : ModuliProblemHypotheses) (hm : ModelSchemeHypotheses) (R : GoodReductionInfiniteLevelPoints c) (X : FlagLevelScheme c (sJ Jf)) (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (pt : R.P → M.A.Pt)
    (hM : R.IsPtM M pt) (p : R.P) (a : c.ι) (b : ℕ) (hx : (a, b) ∈ sJ Jf) {u u' : NaiveModuliObject c.i c.κ} {φ' : Hom u.X u'.X}
    (hr : (c.SubgroupSchemeAtPlace a b).Rep c.sκ (M.uq (pt p).red ≫ X.pr (a, b) hx) u u' φ') {θ : Hom (R.u p).X u.X}
    (hθ : IsBaseChangeUpToLocallyTrivial (RingHom.id c.κ) u (R.u p) (Hom.m θ)) :
    ∃ η : Hom u'.X (R.u (R.mv p a (c.dl a b))).X, IsIso (Hom.m η) ∧
      R.Red p a 1 (c.dl a b) (Hom.comp η (Hom.comp φ' θ)) := by
  have hb1 : 1 ≤ b := hx.1
  have hb2 : b < 2 * Rank.r := hx.2.1
  have hT := ((hm.grpM c).1 a b hb2.le).1
  have j1 : 1 ≤ 2 * Rank.r - b := by omega
  have j2 : 2 * Rank.r - b ≤ 2 * Rank.r := Nat.sub_le _ _
  have P := h.cjPts c.cx (c.w a) _ (c.SubgroupSchemeAtPlace a b) c.E (c.v a) (c.lw a) c.Ω c.sΩ j1 j2 (sΩ_inj c) _ hT
  have r1 := (h.relCalc c.k c.D c.Ω (c.sΩ.comp c.s₀)).1
  set z : Sp c.𝒪 ⟶ (c.SubgroupSchemeAtPlace a b).C := M.up (pt p) ≫ X.pr (a, b) hx with hz
  obtain ⟨p'', hp''⟩ := (hM p).2.2 (a, b) hx
  have hp : IsPt (c.SubgroupSchemeAtPlace a b) c.sΩ ((c.lw a).inc (c.dl a b)) (spm c.𝒪.subtype ≫ z) (R.tpt p) p'' := by
    rw [hz, ← Category.assoc]; exact hp''
  have hrel : Rel ((c.lw a).inc (c.dl a b)) (R.tpt p) (R.tpt (R.mv p a (c.dl a b))) := by
    rw [← c.inc_one]; exact R.rel p _
  obtain ⟨z', hz', -⟩ := P.1 _ _ hrel
  have e : spm c.𝒪.subtype ≫ z = z' := (P.2.2.2.2 _ hT _ _ _ _ _ _ hp hz').2
    ⟨1, one_mem _, r1 _, by rw [mul_one, inv_mul_cancel]; exact one_mem _⟩
  subst e
  have e1 := eq_of_ofP_of_ofP hm (r1 _) (P.2.1 _ _ _ hz').2 (R.gen (R.mv p a (c.dl a b)))
  have e2 : z ≫ (c.SubgroupSchemeAtPlace a b).c₁ = (R.pt (R.mv p a (c.dl a b))).1 ≫ c.a := by
    refine IwahoriModel.IsogenyCorrespondence.AmbientCorrespondenceLifts.eq_gen c.toCy ?_ (by rw [← Category.assoc]; exact e1)
    rw [lift_f, Category.assoc, (c.SubgroupSchemeAtPlace a b).ov, hz, Category.assoc, ← Category.assoc (X.pr _ _), X.ov (a, b) hx,
      ← Category.assoc, (hM p).1, lift_f]
  have e3 : M.uq (pt p).red ≫ X.pr (a, b) hx = spm (residue c.𝒪) ≫ z := by
    simp only [hz, ModelBaseChange₃.uq, ModelBaseChange₃.up, Category.assoc]
    rfl
  rw [e3] at hr
  have a1 := (c.SubgroupSchemeAtPlace a b).at₁ hr
  have a2 : c.cx.IsObjectAtPoint c.sκ ((spm (residue c.𝒪) ≫ z) ≫ (c.SubgroupSchemeAtPlace a b).c₁) (R.u (R.mv p a (c.dl a b))) := by
    rw [Category.assoc, e2, ← IwahoriModel.IsogenyCorrespondence.LocalRingModelReduction.lifts_reduction_comp_inclusion_eq]
    exact R.holds_at_field _
  obtain ⟨θ₁, n₁, i₁, -⟩ := iso_at h a1 a2
  have hb := (c.SubgroupSchemeAtPlace a b).bc (RingHom.id c.κ) (R.u p) (R.u (R.mv p a (c.dl a b)))
    (Hom.comp (InversePointMap.inverseHom θ₁) (Hom.comp φ' θ)) (Hom.m θ) (Hom.m θ₁) hr hθ n₁ (by
      rw [← Hom.comp_m, ← Hom.comp_assoc, InversePointMap.comp_inverseHom, Hom.id_comp, Hom.comp_m])
  rw [RingHom.id_comp, PointIsomorphismAt.spm_ringHom_id_comp] at hb
  exact ⟨InversePointMap.inverseHom θ₁, (inferInstance : IsIso (inv (Hom.m θ₁))), R.redJ a _ (c.SubgroupSchemeAtPlace a b) p j1 j2 _ hT z _ hz' hb⟩

end InfiniteLevelPointLift
open InfiniteLevelPointLift in
set_option linter.unusedVariables false in
theorem vertexIsogeniesAreReductions_of (h : ModuliProblemHypotheses) (hd : DK) (hm : ModelSchemeHypotheses) : VertexIsogeniesAreReductions := by
  intro c R Jf X M pt hJ hM p K
  have hu : c.cx.IsObjectAtPoint c.sκ (M.uq (pt p).red ≫ X.π) (R.u p) := by rw [PointIsomorphismAt.pt_eq R X M pt hM p]; exact R.holds_at_field p
  obtain ⟨θ, n, i, l, m, v⟩ := iso_at h K.hu hu
  have e₁ := InversePointMap.inverseHom_comp θ
  have e₂ := InversePointMap.comp_inverseHom θ
  have back : ∀ {S : SmallScheme₄} (t : S ⟶ Sp c.κ) (x : (R.u p).X.Pt t), Hom.app (InversePointMap.inverseHom θ) t (Hom.app θ t x) = x :=
    fun t x => by rw [← Hom.comp_app, e₁, KernelComparisonAtReduction.app_id]
  refine ⟨θ, InversePointMap.inverseHom θ, e₁, e₂, i, (inferInstance : IsIso (inv (Hom.m θ))), l, InversePointMap.linear_inverseHom θ l, m,
    ((h.basicHypotheses.adj c.κ c.D.g _ _ _ _).1 θ _ 1 one_pos m (e₁.trans (one_nsmul _).symm)).2, v, ⟨fun j => ?_, fun s => ?_⟩, ?_⟩
  · have := v.1 j
    rw [one_smul] at this ⊢
    rw [← this, back]
  · have := v.2 s
    rw [one_smul] at this ⊢
    rw [← this, back]
  intro a b hb
  by_cases hx : (a, b) ∈ sJ Jf
  · obtain ⟨u', φ', hp, hr, hy⟩ := K.rep (a, b) hx
    obtain ⟨η, hi, hR⟩ := inner h hm R X M pt hM p a b hx hr n
    have hy' : (K.C a).y b = ⟨toAbelianSchemeWithAction u', pcl u', hp, φ'⟩ := hy
    rw [hy']
    exact ⟨_, hR, DeltaIntegralDeterminant.eqv_of c.L h.basicHypotheses _ η hi rfl, DeltaIntegralDeterminant.eqv_of c.L h.basicHypotheses _ η hi rfl⟩
  · have ht := (K.C a).typ b hb
    have hb' : b = 0 ∨ b = 2 * Rank.r := by
      by_contra hn
      exact hx ⟨by show 1 ≤ b; omega, by show b < _; have := ht.1; omega, hb⟩
    obtain ⟨φ, hφ⟩ := R.isog p a (c.dl a b) 1 (TypeFromKernelComparison.vertex_matrix_bounded a b)
    have E := DeltaIntegralDeterminant.ends c.L h.basicHypotheses (c.w a) c.ht (X := toAbelianSchemeWithAction (R.u p)) (X' := toAbelianSchemeWithAction K.u) e₁ l m (R.pol _) ((K.C a).y b).pol hb'
      ht.2 hφ.red.atPlace₃ (hφ.red.dv (DeltaIntegralDeterminant.valuation_dl_entry_le_one a b)) (hφ.red.dg b (DeltaIntegralDeterminant.valuation_pow_mul_det_inv_dl a hb')).1 (R.rk p (c.w a)).1
    exact ⟨φ, hφ, E _, E _⟩
end UnitaryVanishing
end
end
section
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
namespace ChainObjectIsomorphism
set_option linter.unusedVariables false in
theorem commonL (h : ModuliProblemHypotheses) (hd : DK) (hm : ModelSchemeHypotheses) (hh : LocalHeckeResults) : KernelComparisonAtReduction.CommonL := by
  intro c R Jf X M pt hJ hM p K a
  obtain ⟨θ, -, -, -, hi, -, hl, -, -, -, -, -, hE⟩ := vertexIsogeniesAreReductions_of h hd hm c R Jf X M pt hJ hM p K
  exact ⟨θ, hi, hl, hE a⟩
end ChainObjectIsomorphism
theorem typP_of_rk_dk_mk_hk (h : ModuliProblemHypotheses) (hd : DK) (hm : ModelSchemeHypotheses) (hh : LocalHeckeResults) : StepTypesFromSubspaces :=
  TypeFromKernelComparison.typP_of_kerCmp hd hh (KernelComparisonAtReduction.kerCmp_of hd (ChainObjectIsomorphism.commonL h hd hm hh))
end UnitaryVanishing
end
end
