import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.StandardFlag
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.PointsBaseChange
import Gln.Functoriality.SmallRank.Schemes.Correspondences.Compactification
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.AdmissibleGeometricPoints
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.FlatClosure
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.GL4Generation
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.GeometricData
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.Main
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LevelStructures.BijectiveOnTorsion
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LevelStructures.MovingMarkings
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LevelStructures.TorsionBijections
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.FieldExtensionPoints
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyKernels.PointFromIsogenyKernel
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace IsogenyKernelComparison

theorem side (h : ModuliProblemHypotheses) {c : AllPlacesAboveLSetting} {S : Set (c.ι × ℕ)} {T : Type} [CommRing T] [IsNoetherianRing T] {s : c.O₀ →+* T}
    {x : Sp T ⟶ c.S.X} {u : NaiveModuliObject c.i T} (hu : c.cx.IsObjectAtPoint s x u) (zT : ∀ i : S, Sp T ⟶ (c.SubgroupSchemeAtPlace i.1.1 i.1.2).C)
    (u' : S → NaiveModuliObject c.i T) (φ : ∀ i, Hom u.X (u' i).X) (hφ : ∀ i, (c.SubgroupSchemeAtPlace i.1.1 i.1.2).Rep s (zT i) u (u' i) (φ i))
    {Ω : Type} [Field Ω] (σ : T →+* Ω) (v : NaiveModuliObject c.i Ω) (hv : c.cx.IsObjectAtPoint (σ.comp s) (spm σ ≫ x) v) :
    ∃ (g : v.X.A ⟶ u.X.A) (v' : S → NaiveModuliObject c.i Ω) (g' : ∀ i, (v' i).X.A ⟶ (u' i).X.A) (Φ : ∀ i, Hom v.X (v' i).X),
      IsBaseChangeUpToLocallyTrivial σ u v g ∧ (∀ i, IsBC σ (u' i).X (v' i).X (g' i) ∧ Hom.m (Φ i) ≫ g' i = g ≫ Hom.m (φ i)) ∧
      ∀ i, (c.SubgroupSchemeAtPlace i.1.1 i.1.2).Rep (σ.comp s) (spm σ ≫ zT i) v (v' i) (Φ i) := by
  have hO := h.objAt c.cx
  obtain ⟨g, hg⟩ := (hO.2.2.1 T Ω s σ x u v hu).1 hv
  have a₁ : ∀ i, c.cx.IsObjectAtPoint s (zT i ≫ (c.SubgroupSchemeAtPlace i.1.1 i.1.2).c₁) (u' i) := fun i => (c.SubgroupSchemeAtPlace i.1.1 i.1.2).at₁ (hφ i)
  have ex : ∀ i, ∃ v' : NaiveModuliObject c.i Ω, c.cx.IsObjectAtPoint (σ.comp s) (spm σ ≫ zT i ≫ (c.SubgroupSchemeAtPlace i.1.1 i.1.2).c₁) v' := fun i =>
    hO.1 Ω (σ.comp s) _ (by rw [Category.assoc, hO.2.1 T s _ _ (a₁ i), SpecMapFactorization₂.specMap_comp_eq₅])
  choose v' hv' using ex
  have ex' : ∀ i, ∃ g', IsBaseChangeUpToLocallyTrivial σ (u' i) (v' i) g' := fun i => (hO.2.2.1 T Ω s σ _ (u' i) (v' i) (a₁ i)).1 (hv' i)
  choose g' hg' using ex'
  have ex'' : ∀ i, ∃ Φ : Hom v.X (v' i).X, Hom.m Φ ≫ g' i = g ≫ Hom.m (φ i) := fun i =>
    _root_.UnitaryShimuraModels.IntegralPointsContraction.exists_hom_baseChange₂ hg.1 (hg' i).1 (φ i)
  choose Φ hΦ using ex''
  exact ⟨g, v', g', Φ, hg, fun i => ⟨(hg' i).1, hΦ i⟩, fun i =>
    (c.SubgroupSchemeAtPlace i.1.1 i.1.2).bc σ v (v' i) (Φ i) g (g' i) (hφ i) hg (hg' i) (hΦ i)⟩

theorem ker (h2 : KerPt) (h3 : LocalGroupProperties) {c : AllPlacesAboveLSetting} {S : Set (c.ι × ℕ)} (hS : S ⊆ SIw c.ι) {x : c.ι × ℕ} (hx : x ∈ S)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {s : c.O₀ →+* Ω} (hs : Function.Injective s)
    {z : Sp Ω ⟶ (c.SubgroupSchemeAtPlace x.1 x.2).C} {u u' : NaiveModuliObject c.i Ω} {φ : Hom u.X u'.X} {p : InfiniteLevelPoint c.D (s.comp c.s₀)} {θ : Hom p.X u.X}
    (hr : (c.SubgroupSchemeAtPlace x.1 x.2).Rep s z u u' φ) (hθ : IwahoriModel.IsogenyCorrespondence.IsLevelImageBy c.i p u θ) :
    (∃ p', IsPt (c.SubgroupSchemeAtPlace x.1 x.2) s ((c.lw x.1).inc (c.dl x.1 x.2)) z p p') ↔
      ∀ y, Hom.app φ _ (Hom.app θ _ (p.μ.η ((c.lw x.1).ι₁ y))) = 0 ↔
        (c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v x.1)) ^ 1 • y ∈ UnitarySimilitudeShimura.lat (c.v x.1) (2 * Rank.r) (c.dl x.1 x.2) := by
  have hb : 1 ≤ x.2 ∧ x.2 < 2 * Rank.r := hS hx
  rw [pow_one]
  exact (h2 c x.1 _ (c.SubgroupSchemeAtPlace x.1 x.2) Ω s z u u' φ p θ (by omega) (Nat.sub_le _ _) hs hr hθ _
    ((h3 c).1 x.1 x.2 hb.2.le).1).1

end IsogenyKernelComparison
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open ModelFibreProductPoints
namespace IsogenyStability

theorem stab (h : ModuliProblemHypotheses) (h1 : TorsInv) (h2 : KerPt) (h3 : LocalGroupProperties) {c : AllPlacesAboveLSetting} {S : Set (c.ι × ℕ)} (hS : S ⊆ SIw c.ι)
    (W : CorrespondenceFibreProduct₃ c S) {a b : W.C} (hab : a ⤳ b) (ha : W.IsGen a) (hb : W.IsGen b) (Ω₁ Ω₂ : Type) [Field Ω₁] [IsAlgClosed Ω₁]
    [CharZero Ω₁] [Field Ω₂] [IsAlgClosed Ω₂] [CharZero Ω₂] (s₁ : c.O₀ →+* Ω₁) (s₂ : c.O₀ →+* Ω₂) (q₁ : Sp Ω₁ ⟶ W.C)
    (q₂ : Sp Ω₂ ⟶ W.C) (hs₁ : Function.Injective s₁) (hs₂ : Function.Injective s₂) (e₁ : q₁ ≫ W.f = spm s₁)
    (e₂ : q₂ ≫ W.f = spm s₂) (hq₁ : q₁.base (closedPoint Ω₁) = a ∨ q₁.base (closedPoint Ω₁) = b)
    (hq₂ : q₂.base (closedPoint Ω₂) = a ∨ q₂.base (closedPoint Ω₂) = b) (hp : ∃ p, W.IsLevelPointOf s₁ q₁ p) :
    ∃ p, W.IsLevelPointOf s₂ q₂ p := by
  obtain ⟨p₁, hp⟩ := hp
  have : LocallyOfFiniteType W.f := W.lft
  obtain ⟨T, _, _, _, _, s, y, σ₁, σ₂, hy, hq₁', hq₂'⟩ := SpecMapFactorization₂.fac W.f hab hb q₁ q₂ hq₁ hq₂
  have c₁ := SpecMapFactorization₂.comp_eq W.f hy hq₁' e₁
  have c₂ := SpecMapFactorization₂.comp_eq W.f hy hq₂' e₂
  subst c₁ c₂ hq₁' hq₂'
  have hO := h.objAt c.cx
  have hx : (y ≫ W.π) ≫ c.S.f = spm s := by rw [Category.assoc]; exact hy
  obtain ⟨u, hu⟩ := hO.1 T s _ hx
  have hz₂ : ∀ i : S, (y ≫ W.pr i.1 i.2) ≫ (c.SubgroupSchemeAtPlace i.1.1 i.1.2).c₂ = y ≫ W.π := fun i => by
    rw [Category.assoc, W.ov]
  have ex' : ∀ i : S, ∃ u' : IwahoriModel.SG.NaiveModuliObject c.i T, c.cx.IsObjectAtPoint s ((y ≫ W.pr i.1 i.2) ≫ (c.SubgroupSchemeAtPlace i.1.1 i.1.2).c₁) u' := fun i =>
    hO.1 T s _ (by rw [Category.assoc, (c.SubgroupSchemeAtPlace i.1.1 i.1.2).ov, ← Category.assoc, hz₂ i, hx])
  choose u' hu' using ex'
  have ex'' : ∀ i : S, ∃ φ, (c.SubgroupSchemeAtPlace i.1.1 i.1.2).Rep s (y ≫ W.pr i.1 i.2) u (u' i) φ := fun i =>
    (c.SubgroupSchemeAtPlace i.1.1 i.1.2).ex s _ u (u' i) (by rw [hz₂ i]; exact hu) (hu' i)
  choose φ hφ using ex''
  obtain ⟨⟨u₁, ⟨θ₁, lv₁⟩, at₁⟩, hp2⟩ := hp
  obtain ⟨g₁, u₁', g₁', Φ₁, n₁, b₁, r₁⟩ := IsogenyKernelComparison.side h hu _ u' φ hφ σ₁ u₁ (by rw [← Category.assoc]; exact at₁)
  obtain ⟨u₂, at₂⟩ := hO.1 Ω₂ (σ₂.comp s) (spm σ₂ ≫ y ≫ W.π)
    (by rw [Category.assoc, hx, SpecMapFactorization₂.specMap_comp_eq₅])
  obtain ⟨g₂, u₂', g₂', Φ₂, n₂, b₂, r₂⟩ := IsogenyKernelComparison.side h hu _ u' φ hφ σ₂ u₂ at₂
  have hfin : Finite S := by
    have hI : (SIw c.ι).Finite := (Set.finite_univ.prod (Set.finite_Iio (2 * Rank.r))).subset
      (fun x hx => ⟨trivial, hx.2⟩)
    exact (hI.subset hS).to_subtype
  obtain ⟨p₂, θ₂, lv₂, k₂⟩ := h1 c S (fun i => i.1.1) (fun _ => 1) (fun i => c.dl i.1.1 i.1.2) T s (y ≫ W.π) u
    (fun i => (u' i).X) φ (c.L.l ^ (2 * 1)) hu (pow_pos (Nat.pos_of_ne_zero c.lne) _)
    (fun i => ((c.SubgroupSchemeAtPlace i.1.1 i.1.2).atPlace₃ (hφ i)).1.qi) Ω₁ Ω₂ σ₁ σ₂ u₁ u₂ (fun i => (u₁' i).X) (fun i => (u₂' i).X)
    g₁ g₂ g₁' g₂' Φ₁ Φ₂ n₁ n₂ b₁ b₂
    ⟨p₁, θ₁, lv₁, fun i => (IsogenyKernelComparison.ker h2 h3 hS i.2 hs₁ (r₁ i) lv₁).1 (by rw [← Category.assoc]; exact hp2 i.1 i.2)⟩
  refine ⟨p₂, ⟨u₂, ⟨θ₂, lv₂⟩, by rw [Category.assoc]; exact at₂⟩, fun x hx => ?_⟩
  beta_reduce
  rw [Category.assoc]
  exact (IsogenyKernelComparison.ker h2 h3 hS hx hs₂ (r₂ ⟨x, hx⟩) lv₂).2 (k₂ ⟨x, hx⟩)

end IsogenyStability
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open ModelFibreProductPoints
namespace ProjectivePullbackStep

theorem isProj_pullback {R : Type} [CommRing R] {X Y : SmallScheme₄} {f : X ⟶ Sp R} {g : Y ⟶ Sp R} (hf : EtaleCohomologyTheory.IsProj f)
    (hg : EtaleCohomologyTheory.IsProj g) : EtaleCohomologyTheory.IsProj (pullback.fst f g ≫ f) :=
  MiddleDegreeVanishing.QuasiProjectiveImmersion.proj_product hf hg

theorem exists_quasiFinite_over_projective {c : AllPlacesAboveLSetting} {S : Set (c.ι × ℕ)} (W : CorrespondenceFibreProduct₃ c S) {a : c.ι} {j : ℕ} (J : IwahoriModel.IsogenyCorrespondence.HeckeCorrespondenceScheme c.cx (c.w a) j) :
    ∃ (Xb : SmallScheme₄) (fb : Xb ⟶ Sp c.O₀) (m : pullback W.π J.c₂ ⟶ Xb), EtaleCohomologyTheory.IsProj fb ∧
      m ≫ fb = (pullback.fst W.π J.c₂ ≫ W.π) ≫ c.S.f ∧ LocallyQuasiFinite m := by
  obtain ⟨Xb, fbW, mW, hp, hm, hq⟩ := W.qp
  have hP := IsPullback.of_hasPullback W.π J.c₂
  obtain ⟨χ, hχ1, hχ2⟩ : ∃ χ : pullback c.S.f W.f ⟶ pullback c.S.f c.S.f, χ ≫ pullback.fst _ _ = pullback.fst _ _ ∧
      χ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ W.π :=
    ⟨pullback.lift _ _ (by rw [pullback.condition]; rfl), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have sq1 : IsPullback (χ ≫ pullback.fst c.S.f c.S.f) (pullback.snd c.S.f W.f) c.S.f (W.π ≫ c.S.f) := by
    rw [hχ1]; exact IsPullback.of_hasPullback c.S.f W.f
  have t1 : IsPullback χ (pullback.snd c.S.f W.f) (pullback.snd c.S.f c.S.f) W.π :=
    IsPullback.of_right sq1 hχ2 (IsPullback.of_hasPullback c.S.f c.S.f)
  obtain ⟨φ, hφ1, hφ2⟩ : ∃ φ : pullback W.π J.c₂ ⟶ pullback c.S.f W.f,
      φ ≫ pullback.fst _ _ = pullback.snd _ _ ≫ J.c₁ ∧ φ ≫ pullback.snd _ _ = pullback.fst _ _ :=
    ⟨pullback.lift _ _ (by
      show (pullback.snd W.π J.c₂ ≫ J.c₁) ≫ c.S.f = pullback.fst W.π J.c₂ ≫ W.π ≫ c.S.f
      rw [Category.assoc, J.ov, ← Category.assoc, ← pullback.condition, Category.assoc]), pullback.lift_fst _ _ _,
      pullback.lift_snd _ _ _⟩
  have s2 : IsPullback (pullback.snd W.π J.c₂) (φ ≫ pullback.snd c.S.f W.f)
      (pullback.lift J.c₁ J.c₂ J.ov ≫ pullback.snd c.S.f c.S.f) W.π := by
    rw [hφ2, pullback.lift_snd]; exact hP.flip
  have p2 : pullback.snd W.π J.c₂ ≫ pullback.lift J.c₁ J.c₂ J.ov = φ ≫ χ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, hχ1, hφ1]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, hχ2, ← Category.assoc, hφ2, pullback.condition]
  have h2 : IsPullback (pullback.snd W.π J.c₂) φ (pullback.lift J.c₁ J.c₂ J.ov) χ := IsPullback.of_bot s2 p2 t1
  haveI := J.fin
  have hφ : IsFinite φ := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsFinite) h2 J.fin
  have hψ := MorphismProperty.pullbackMap (P := @LocallyQuasiFinite) (f := c.S.f) (g := W.f) (f' := c.fb)
    (g' := fbW) (i₁ := c.j) (i₂ := mW) inferInstance hq c.jf.symm hm.symm
  refine ⟨pullback c.fb fbW, pullback.fst c.fb fbW ≫ c.fb, φ ≫ pullback.map c.S.f W.f c.fb fbW c.j mW (𝟙 _)
    ((Category.comp_id _).trans c.jf.symm) ((Category.comp_id _).trans hm.symm), isProj_pullback c.proj hp, ?_, ?_⟩
  · have e1 : pullback.map c.S.f W.f c.fb fbW c.j mW (𝟙 _) ((Category.comp_id _).trans c.jf.symm)
        ((Category.comp_id _).trans hm.symm) ≫ pullback.fst c.fb fbW = pullback.fst c.S.f W.f ≫ c.j :=
      pullback.lift_fst _ _ _
    rw [Category.assoc, reassoc_of% e1, ← Category.assoc φ, hφ1, Category.assoc, Category.assoc, c.jf, J.ov,
      ← Category.assoc, ← pullback.condition]
    exact Category.assoc _ _ _
  · haveI := hψ
    infer_instance

end ProjectivePullbackStep
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open ModelFibreProductPoints
namespace FibreProductBaseCase

variable {c : AllPlacesAboveLSetting} {S : Set (c.ι × ℕ)}

theorem base (c : AllPlacesAboveLSetting) : Nonempty (CorrespondenceFibreProduct₃ c ∅) := by
  haveI := c.S.cl
  haveI := _root_.UnitaryShimuraModels.ShimuraModelExistence.of_qproj c.S.π c.S.qp
  haveI := _root_.UnitaryShimuraModels.ShimuraModelExistence.locallyOfFiniteType_of_qProj c.S.π c.S.qp
  haveI : LocallyOfFiniteType c.S.f := inferInstanceAs (LocallyOfFiniteType (c.S.c ≫ c.S.π))
  haveI : QuasiCompact c.S.f := inferInstanceAs (QuasiCompact (c.S.c ≫ c.S.π))
  refine ⟨⟨⟨c.S.X, 𝟙 _, fun x hx => absurd hx (Set.notMem_empty x), fun x hx => absurd hx (Set.notMem_empty x)⟩,
    inferInstance, ?_, ?_, ?_, fun T z z' e _ => by simpa using e,
    fun T y z _ => ⟨y, Category.comp_id _, fun x hx => absurd hx (Set.notMem_empty x)⟩, ?_⟩⟩
  · show QuasiCompact (𝟙 _ ≫ c.S.f); rw [Category.id_comp]; infer_instance
  · show LocallyOfFiniteType (𝟙 _ ≫ c.S.f); rw [Category.id_comp]; infer_instance
  · refine ⟨c.Xb, c.fb, c.j, c.proj, ?_, inferInstance⟩
    show c.j ≫ c.fb = 𝟙 _ ≫ c.S.f
    rw [Category.id_comp]; exact c.jf
  · intro K _ _ s Xe Ce g fe gC d _ _ hpb
    haveI : IsIso d := hpb.isIso_snd_of_isIso
    exact ⟨inferInstance, inferInstance⟩

end FibreProductBaseCase
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open ModelFibreProductPoints
namespace FibreProductProjection

variable {c : AllPlacesAboveLSetting}

def transportToCorrespondence {P : SmallScheme₄} {y x : c.ι × ℕ} (h : y = x) (f : P ⟶ (c.SubgroupSchemeAtPlace x.1 x.2).C) : P ⟶ (c.SubgroupSchemeAtPlace y.1 y.2).C := by
  subst h; exact f

theorem prAt_comp_second_leg {P : SmallScheme₄} {y x : c.ι × ℕ} (h : y = x) (f : P ⟶ (c.SubgroupSchemeAtPlace x.1 x.2).C) :
    transportToCorrespondence h f ≫ (c.SubgroupSchemeAtPlace y.1 y.2).c₂ = f ≫ (c.SubgroupSchemeAtPlace x.1 x.2).c₂ := by
  subst h; rfl

theorem comp_transportToCorrespondence {P T : SmallScheme₄} {y x : c.ι × ℕ} (h : y = x) (f : P ⟶ (c.SubgroupSchemeAtPlace x.1 x.2).C) (m : T ⟶ P) :
    m ≫ transportToCorrespondence h f = transportToCorrespondence h (m ≫ f) := by
  subst h; rfl

theorem prAt_apply_eq {T : SmallScheme₄} {S' : Set (c.ι × ℕ)} (z : ∀ y ∈ S', T ⟶ (c.SubgroupSchemeAtPlace y.1 y.2).C) {y x : c.ι × ℕ} (h : y = x)
    (hy : y ∈ S') (hx : x ∈ S') : transportToCorrespondence h (z x hx) = z y hy := by
  subst h; rfl

theorem step (h : ModuliProblemHypotheses) {S : Set (c.ι × ℕ)} (W : CorrespondenceFibreProduct₃ c S) {x : c.ι × ℕ} (hxS : x ∉ S) (hx : x ∈ SIw c.ι) :
    Nonempty (CorrespondenceFibreProduct₃ c (insert x S)) := by
  haveI := (h.cjProp _ _ _ (c.SubgroupSchemeAtPlace x.1 x.2)).2
  haveI := W.isProperFibreProductProj
  haveI := W.qc
  haveI := W.lft
  let pr : ∀ y ∈ insert x S, pullback W.π (c.SubgroupSchemeAtPlace x.1 x.2).c₂ ⟶ (c.SubgroupSchemeAtPlace y.1 y.2).C := fun y hy =>
    if hyx : y = x then transportToCorrespondence hyx (pullback.snd _ _) else pullback.fst _ _ ≫ W.pr y ((Set.mem_insert_iff.1 hy).resolve_left hyx)
  have hov : ∀ y hy, pr y hy ≫ (c.SubgroupSchemeAtPlace y.1 y.2).c₂ = pullback.fst W.π (c.SubgroupSchemeAtPlace x.1 x.2).c₂ ≫ W.π := by
    intro y hy
    by_cases hyx : y = x
    · simp only [pr, dif_pos hyx]
      rw [prAt_comp_second_leg, ← pullback.condition]
    · simp only [pr, dif_neg hyx]
      rw [Category.assoc, W.ov]
  refine ⟨⟨⟨pullback W.π (c.SubgroupSchemeAtPlace x.1 x.2).c₂, pullback.fst _ _ ≫ W.π, pr, hov⟩, inferInstance, ?_, ?_,
    ProjectivePullbackStep.exists_quasiFinite_over_projective W (c.SubgroupSchemeAtPlace x.1 x.2), ?_, ?_, GenericallyEtaleStep.et_step h W hx⟩⟩
  · show QuasiCompact ((pullback.fst W.π (c.SubgroupSchemeAtPlace x.1 x.2).c₂ ≫ W.π) ≫ c.S.f)
    rw [Category.assoc]; infer_instance
  · show LocallyOfFiniteType ((pullback.fst W.π (c.SubgroupSchemeAtPlace x.1 x.2).c₂ ≫ W.π) ≫ c.S.f)
    rw [Category.assoc]; infer_instance
  · intro T z z' e he
    apply pullback.hom_ext
    · apply W.ext T
      · simpa only [Category.assoc] using e
      · intro y hy
        have hyx : y ≠ x := ne_of_mem_of_not_mem hy hxS
        have := he y (Set.mem_insert_of_mem x hy)
        simp only [pr, dif_neg hyx] at this
        simpa only [Category.assoc] using this
    · have := he x (Set.mem_insert x S)
      simp only [pr, dif_pos rfl] at this
      exact this
  · intro T y z hz
    obtain ⟨m, hm1, hm2⟩ := W.lift T y (fun y' hy' => z y' (Set.mem_insert_of_mem x hy')) (fun y' hy' => hz y' _)
    refine ⟨pullback.lift m (z x (Set.mem_insert x S)) (by rw [hm1, hz]), ?_, fun y' hy' => ?_⟩
    · rw [← Category.assoc, pullback.lift_fst, hm1]
    · by_cases hyx : y' = x
      · simp only [pr, dif_pos hyx]
        rw [comp_transportToCorrespondence, pullback.lift_snd, prAt_apply_eq]
      · simp only [pr, dif_neg hyx]
        rw [← Category.assoc, pullback.lift_fst, hm2]

theorem wp_ex (h : ModuliProblemHypotheses) {S : Set (c.ι × ℕ)} (hS : S ⊆ SIw c.ι) : Nonempty (CorrespondenceFibreProduct₃ c S) := by
  have hfin : S.Finite := (Set.finite_univ.prod (Set.finite_Iio (2 * Rank.r))).subset fun y hy =>
    ⟨Set.mem_univ _, (hS hy).2⟩
  refine Set.Finite.induction_on (motive := fun S _ => S ⊆ SIw c.ι → Nonempty (CorrespondenceFibreProduct₃ c S)) S hfin
    (fun _ => FibreProductBaseCase.base c) (fun {a s} ha _ ih hsub => ?_) hS
  obtain ⟨W⟩ := ih fun y hy => hsub (Set.mem_insert_of_mem a hy)
  exact step h W ha (hsub (Set.mem_insert a s))

end FibreProductProjection
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open ModelFibreProductPoints
namespace LevelModelFromFibreProduct

variable {c : AllPlacesAboveLSetting} {S : Set (c.ι × ℕ)}

theorem mem_G (h : ModuliProblemHypotheses) (h1 : TorsInv) (h2 : KerPt) (h3 : LocalGroupProperties) (hS : S ⊆ SIw c.ι) (W : CorrespondenceFibreProduct₃ c S) {a b : W.C}
    (hab : a ⤳ b) (ha : W.IsGen a) (hb : W.IsGen b) {t t' : W.C} (ht : t = a ∨ t = b) (ht' : t' = a ∨ t' = b)
    (hgt : W.IsGen t) (hgt' : W.IsGen t') (hG : t ∈ W.good) : t' ∈ W.good := by
  refine ⟨hgt', fun Ω _ _ _ s q hs e hq => ?_⟩
  obtain ⟨Ω₁, _, _, _, s₁, q₁, hs₁, e₁, hq₁⟩ := geo_pt W.f t hgt
  exact IsogenyStability.stab h h1 h2 h3 hS W hab ha hb Ω₁ Ω s₁ s q₁ q hs₁ hs e₁ e (hq₁ ▸ ht) (hq ▸ ht')
    (hG.2 Ω₁ s₁ q₁ hs₁ e₁ hq₁)

theorem spm_closedPoint_asIdeal_eq_bot {O Ω : Type} [CommRing O] [Field Ω] (s : O →+* Ω) (hs : Function.Injective s) :
    ((spm s).base (closedPoint Ω)).asIdeal = ⊥ := by
  change Ideal.comap s (closedPoint Ω).asIdeal = ⊥
  rw [@Ideal.eq_bot_of_prime Ω _ _ (closedPoint Ω).isPrime]
  exact Ideal.comap_bot_of_injective _ hs

theorem ofW (h : ModuliProblemHypotheses) (h1 : TorsInv) (h2 : KerPt) (h3 : LocalGroupProperties) (hS : S ⊆ SIw c.ι) (W : CorrespondenceFibreProduct₃ c S) : Nonempty (FlagLevelScheme c S) := by
  haveI := W.qc
  haveI := W.lft
  have hG' : ∀ a b : W.C, a ⤳ b → (W.f.base a).asIdeal = ⊥ → (W.f.base b).asIdeal = ⊥ → (a ∈ W.good ↔ b ∈ W.good) :=
    fun a b hab ha hb => ⟨mem_G h h1 h2 h3 hS W hab ha hb (Or.inl rfl) (Or.inr rfl) ha hb,
      mem_G h h1 h2 h3 hS W hab ha hb (Or.inr rfl) (Or.inl rfl) hb ha⟩
  obtain ⟨C, i, hi, hflat, hred, hgood, hlift, -, -⟩ := FlatClosureExistence.closure_ex W.f W.good hG'
  haveI := hi
  haveI := hred
  have hR : ∀ a : W.C, W.IsGen a → (a ∈ Set.range i.base ↔ a ∈ W.good) := by
    intro a ha
    constructor
    · rintro ⟨x, rfl⟩
      exact hgood x ha
    · intro haG
      obtain ⟨Ω, _, _, _, s, q, hs, e, hq⟩ := geo_pt W.f a ha
      obtain ⟨z, hz⟩ := hlift Ω q s hs e (hq ▸ haG)
      refine ⟨z.base (closedPoint Ω), ?_⟩
      rw [← hq, ← hz]
      rfl
  have hst : ∀ a b : W.C, a ⤳ b → W.IsGen a → W.IsGen b → (a ∈ Set.range i.base ↔ b ∈ Set.range i.base) := by
    intro a b hab ha hb
    rw [hR a ha, hR b hb]
    exact hG' a b hab ha hb
  refine ⟨⟨⟨C, i ≫ W.π, fun x hx => i ≫ W.pr x hx, fun x hx => by rw [Category.assoc, W.ov]⟩, ?_, hred, ?_, ?_, ?_,
    ?_, ?_, EtaleSubscheme.et_sub W i hst⟩⟩
  · show Flat ((i ≫ W.π) ≫ c.S.f)
    rw [Category.assoc]; exact hflat
  · show IsProper (i ≫ W.π)
    haveI := W.isProperFibreProductProj
    infer_instance
  · obtain ⟨Xb, fb, m, hp, hm, hq⟩ := W.qp
    haveI := hq
    refine ⟨Xb, fb, i ≫ m, hp, ?_, ?_⟩
    · show (i ≫ m) ≫ fb = (i ≫ W.π) ≫ c.S.f
      rw [Category.assoc, hm]
      exact (Category.assoc _ _ _).symm
    · infer_instance
  · intro T z z' e he
    apply (cancel_mono i).1
    apply W.ext T
    · simpa only [Category.assoc] using e
    · intro x hx
      simpa only [Category.assoc] using he x hx
  · intro Ω _ _ _ s z hs e
    have e' : z ≫ i ≫ W.f = spm s := by
      change z ≫ (i ≫ W.π) ≫ c.S.f = spm s at e
      simpa only [Category.assoc] using e
    have hz : ((i ≫ W.f).base (z.base (closedPoint Ω))).asIdeal = ⊥ := by
      have := congrArg (fun g : Sp Ω ⟶ Sp c.O₀ => g.base (closedPoint Ω)) e'
      change ((z ≫ i ≫ W.f).base (closedPoint Ω)).asIdeal = ⊥
      rw [this]
      exact spm_closedPoint_asIdeal_eq_bot s hs
    obtain ⟨p, hp⟩ := (hgood _ hz).2 Ω s (z ≫ i) hs (by rw [Category.assoc]; exact e') rfl
    refine ⟨p, ?_⟩
    change StdAt c S s (z ≫ i ≫ W.π) (fun x hx => z ≫ i ≫ W.pr x hx) p
    simpa only [XL₀.IsLevelPointOf, Category.assoc] using hp
  · intro T y z hT hdense hov hstd
    haveI := hT
    obtain ⟨m, hm1, hm2⟩ := W.lift T y z hov
    have hrange : Set.range m.base ⊆ Set.range i.base := by
      rintro _ ⟨t, rfl⟩
      obtain ⟨t', htt', hgen'⟩ := hdense t
      have hcl : IsClosed (Set.range i.base) := i.isClosedEmbedding.isClosed_range
      refine (htt'.map m.continuous).mem_closed hcl ?_
      have hg : W.IsGen (m.base t') := by
        have e0 : m ≫ W.π ≫ c.S.f = y ≫ c.S.f := by rw [← Category.assoc, hm1]
        change ((m ≫ W.π ≫ c.S.f).base t').asIdeal = ⊥
        rw [e0]; exact hgen'
      rw [hR _ hg]
      obtain ⟨Ω, _, _, _, s, q, hs, e, hq⟩ := geo_pt (y ≫ c.S.f) t' hgen'
      obtain ⟨p, hp⟩ := hstd Ω s q hs e
      have e1 : (q ≫ m) ≫ W.f = spm s := by
        show (q ≫ m) ≫ W.π ≫ c.S.f = spm s
        rw [Category.assoc, ← Category.assoc m, hm1]; exact e
      have hb : (q ≫ m).base (closedPoint Ω) = m.base t' := by
        show m.base (q.base _) = _
        rw [hq]
      have hL : W.IsLevelPointOf s (q ≫ m) p := by
        have e2 : (q ≫ m) ≫ W.π = q ≫ y := by rw [Category.assoc, hm1]
        have e3 : (fun x hx => (q ≫ m) ≫ W.pr x hx) = fun x hx => q ≫ z x hx := by
          funext x hx; rw [Category.assoc, hm2]
        show StdAt c S s ((q ≫ m) ≫ W.π) (fun x hx => (q ≫ m) ≫ W.pr x hx) p
        rw [e2, e3]; exact hp
      exact mem_G h h1 h2 h3 hS W (specializes_refl _) hg hg (t := (q ≫ m).base (closedPoint Ω)) (Or.inl hb)
        (Or.inl rfl) (hb ▸ hg) hg ⟨hb ▸ hg, fun Ω' _ _ _ s' q' hs' e' hq' =>
          IsogenyStability.stab h h1 h2 h3 hS W (specializes_refl _) hg hg Ω Ω' s s' (q ≫ m) q' hs hs' e1 e' (Or.inl hb)
            (Or.inl (hq'.trans hb)) ⟨p, hL⟩⟩
    obtain ⟨g, hg⟩ := lift_red i m hrange
    refine ⟨g, ?_, fun x hx => ?_⟩
    · show g ≫ i ≫ W.π = y
      rw [← Category.assoc, hg, hm1]
    · show g ≫ i ≫ W.pr x hx = z x hx
      rw [← Category.assoc, hg, hm2]

end LevelModelFromFibreProduct

theorem levelModelExists_of (h : ModuliProblemHypotheses) (h1 : TorsInv) (h2 : KerPt) (h3 : LocalGroupProperties) (_h6 : LevelModelGeometricPoints) : LevelModelsExist := by
  intro c S hS
  obtain ⟨W⟩ := FibreProductProjection.wp_ex h hS
  exact LevelModelFromFibreProduct.ofW h h1 h2 h3 hS W

end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank LocalGL₃ KLf VLf)
open Matrix
noncomputable section
namespace UnitaryCusps
namespace ActionFiniteIndex

theorem pi_mem {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [∀ a, Group (G a)]
    (H : Subgroup (∀ a, G a)) (g : ∀ a, G a) (h : ∀ a, Pi.mulSingle a (g a) ∈ H) : g ∈ H := by
  rw [← Finset.noncommProd_mulSingle g]
  exact Subgroup.noncommProd_mem _ _ fun a _ => h a

variable [Rank] {k : Type} [Field k] [NumberField k] {D : IwahoriModel.SG.Dat k} {L : IwahoriModel.SplitPlaceIdempotents D.O D.I} {w : D.I}
  {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}

theorem ext_act (g g' : D.G) (h : ∀ y : D.V, g • y = g' • y) : g = g' := by
  have := D.G_faith (g'⁻¹ * g) fun y => by rw [mul_smul, h, inv_smul_smul, sub_self]; exact D.Λ.zero_mem
  exact (inv_mul_eq_one.mp this).symm

theorem mem_iff (lw : IwahoriModel.SG.PELLocalDataAtPlace D L w u) (y : VLf u) : lw.ι₁ y ∈ D.Λ ↔ IwahoriModel.IsIntegralLocalVector y := by
  have := lw.mem y 0 0 lw.Vo.zero_mem
  simp only [map_zero, add_zero] at this
  rw [this]; simp [IwahoriModel.IsIntegralLocalVector]

theorem zero_of (lw : IwahoriModel.SG.PELLocalDataAtPlace D L w u) (d : VLf u) (h : lw.ι₁ d = 0) : d = 0 := by
  have hq : ∀ q : ℚ, IwahoriModel.IsIntegralLocalVector (q • d) := fun q => by
    rw [← mem_iff lw, map_rat_smul, h, smul_zero]; exact D.Λ.zero_mem
  funext i
  by_contra hne
  have hv : Valued.v (d i) ≠ 0 := by simpa using hne
  obtain ⟨m, hm⟩ : ∃ m : ℤ, Valued.v (d i) = WithZero.exp m := ⟨_, (WithZero.exp_log hv).symm⟩
  have hl := lw.deg.2
  have := hq (((L.l : ℚ) ^ (m.natAbs + 1))⁻¹) i
  simp only [Pi.smul_apply, Rat.smul_def] at this
  push_cast at this
  rw [map_mul, map_inv₀, map_pow, hl, hm] at this
  rw [← WithZero.exp_nsmul, ← WithZero.exp_neg, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp] at this
  simp at this
  have := neg_le_abs m
  omega

theorem mat_eq (lw : IwahoriModel.SG.PELLocalDataAtPlace D L w u) (A B : LocalGL₃ u) (h : ∀ y, lw.ι₁ (A.val *ᵥ y) = lw.ι₁ (B.val *ᵥ y)) : A = B := by
  have h' : ∀ y, A.val *ᵥ y = B.val *ᵥ y := fun y => sub_eq_zero.mp (zero_of lw _ (by rw [map_sub, h, sub_self]))
  exact Units.ext (Matrix.toLin'.injective (LinearMap.ext fun y => by simpa [Matrix.toLin'_apply] using h' y))

theorem component_inclusion (lw : IwahoriModel.SG.PELLocalDataAtPlace D L w u) (δ : LocalGL₃ u) : lw.cw (lw.inc δ) = δ :=
  mat_eq lw _ _ fun y => by rw [← lw.cw₁, lw.inc₁]

theorem cw_eq_one_of_smul_fixed (lw : IwahoriModel.SG.PELLocalDataAtPlace D L w u) (g : D.G) (h : ∀ y, g • lw.ι₁ y = lw.ι₁ y) : lw.cw g = 1 :=
  mat_eq lw _ _ fun y => by rw [← lw.cw₁, h, Units.val_one, Matrix.one_mulVec]

theorem comm_of (lw : IwahoriModel.SG.PELLocalDataAtPlace D L w u) (m : D.G) (h1 : ∀ y, m • lw.ι₁ y = lw.ι₁ y)
    (h2 : ∃ ν : DefiniteUnitaryGroup.Ew E u, ∀ y, m • lw.ι₂ y = lw.ι₂ (ν • y)) (h3 : ∀ z ∈ lw.Vo, m • z ∈ lw.Vo) (δ : LocalGL₃ u) :
    Commute m (lw.inc δ) := by
  obtain ⟨ν, hν⟩ := h2
  show m * lw.inc δ = lw.inc δ * m
  refine ext_act _ _ fun y => ?_
  obtain ⟨a, b, z, hz, rfl⟩ := lw.dec y
  simp only [mul_smul, smul_add, lw.inc₁, lw.inc₂, lw.inc₀ δ z hz, h1, hν, lw.inc₀ δ _ (h3 z hz), Matrix.mulVec_smul]

theorem cw_mem_KLf_of_stabilises (lw : IwahoriModel.SG.PELLocalDataAtPlace D L w u) (g : D.G) (hg : ∀ y, g • y ∈ D.Λ ↔ y ∈ D.Λ) : lw.cw g ∈ KLf u := by
  have key : ∀ y, IwahoriModel.IsIntegralLocalVector ((lw.cw g).val *ᵥ y) ↔ IwahoriModel.IsIntegralLocalVector y := fun y => by
    rw [← mem_iff lw, ← lw.cw₁, hg, mem_iff]
  have hs : ∀ j, IwahoriModel.IsIntegralLocalVector (Pi.single j (1 : DefiniteUnitaryGroup.Ew E u)) := fun j i => by
    by_cases e : i = j
    · subst e; simp
    · simp [Pi.single_eq_of_ne e]
  show _ ∈ Subgroup.closure (UnitarySimilitudeShimura.IntegralGLSet u (2 * Rank.r))
  apply Subgroup.subset_closure
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · have := (key _).2 (hs j) i
    simpa [Matrix.mulVec_single] using this
  · have := (key ((lw.cw g)⁻¹.val *ᵥ Pi.single j 1)).1 (by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]; exact hs j) i
    simpa [Matrix.mulVec_single] using this

theorem one_mem_KO₃ : (1 : LocalGL₃ u) ∈ UnitarySimilitudeShimura.IntegralGLSet u (2 * Rank.r) :=
  ⟨fun i j => by by_cases e : i = j <;> simp [e], fun i j => by by_cases e : i = j <;> simp [e]⟩

theorem lam_T (l : ℕ) (hl : l ≠ 0) (h : Valued.v (l : DefiniteUnitaryGroup.Ew E u) = WithZero.exp (-1 : ℤ)) (j : ℕ) :
    UnitaryVanishing.lam u l hl j ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ u (2 * Rank.r) j := by
  refine ⟨1, one_mem_KO₃, 1, one_mem_KO₃, (l : DefiniteUnitaryGroup.Ew E u), h, ?_⟩
  show diagonal _ = (1 : LocalGL₃ u).val * _ * (1 : LocalGL₃ u).val
  simp only [Units.val_one, one_mul, mul_one]
  congr 1; funext i
  split_ifs <;> simp

def rot (N b : ℕ) (hb : b ≤ N) : Equiv.Perm (Fin N) where
  toFun i := ⟨if b ≤ i.val then i.val - b else i.val + (N - b), by have := i.isLt; split_ifs <;> omega⟩
  invFun j := ⟨if j.val < N - b then j.val + b else j.val - (N - b), by have := j.isLt; split_ifs <;> omega⟩
  left_inv i := by have := i.isLt; ext; dsimp only; split_ifs <;> omega
  right_inv j := by have := j.isLt; ext; dsimp only; split_ifs <;> omega

theorem rot_lt (N b : ℕ) (hb : b ≤ N) (i : Fin N) : (rot N b hb i).val < N - b ↔ b ≤ i.val := by
  have := i.isLt
  show (if b ≤ i.val then i.val - b else i.val + (N - b)) < N - b ↔ _
  split_ifs <;> omega

theorem dlt_mem_Tset (l : ℕ) (hl : l ≠ 0) (h : Valued.v (l : DefiniteUnitaryGroup.Ew E u) = WithZero.exp (-1 : ℤ)) (b : ℕ) (hb : b ≤ 2 * Rank.r) :
    UnitaryVanishing.dlt u l hl b ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ u (2 * Rank.r) (2 * Rank.r - b) := by
  set σ := rot (2 * Rank.r) b hb
  refine ⟨IwahoriModel.IsogenyCorrespondence.DoubleCosetGeneration.localPermutationElement u σ, IwahoriModel.IsogenyCorrespondence.DoubleCosetGeneration.permMatrix_mem_integralGL _, (IwahoriModel.IsogenyCorrespondence.DoubleCosetGeneration.localPermutationElement u σ)⁻¹,
    ⟨(IwahoriModel.IsogenyCorrespondence.DoubleCosetGeneration.permMatrix_mem_integralGL _).2, ?_⟩, (l : DefiniteUnitaryGroup.Ew E u), h, ?_⟩
  · simpa using (IwahoriModel.IsogenyCorrespondence.DoubleCosetGeneration.permMatrix_mem_integralGL (v := u) σ).1
  · show diagonal _ = (1 : Matrix _ _ (DefiniteUnitaryGroup.Ew E u)).submatrix σ (Equiv.refl _) * _ *
      (1 : Matrix _ _ (DefiniteUnitaryGroup.Ew E u)).submatrix (Equiv.refl _) σ
    have e1 : ∀ D : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E u), (1 : Matrix _ _ (DefiniteUnitaryGroup.Ew E u)).submatrix σ (Equiv.refl _) * D *
        (1 : Matrix _ _ (DefiniteUnitaryGroup.Ew E u)).submatrix (Equiv.refl _) σ = D.submatrix σ σ := fun D => by
      have : D = D.submatrix (Equiv.refl _) (Equiv.refl _) := by simp
      rw [this, submatrix_mul_equiv, one_mul, submatrix_mul_equiv, mul_one]
      simp
    rw [e1, submatrix_diagonal_equiv]
    congr 1
    funext i
    simp only [Function.comp_apply, σ, rot_lt]
    rcases lt_or_ge i.val b with hi | hi
    · simp [hi, not_le.mpr hi]
    · simp [hi, not_lt.mpr hi]

theorem fin_conj (δ : LocalGL₃ u) : (((KLf u).map (MulAut.conj δ).toMonoidHom).subgroupOf (KLf u)).FiniteIndex := by
  have hf := IwahoriModel.AdelicLattices.LocalComponentsOrbitFinite.orb_fin u δ
  have hst : MulAction.stabilizer (UnitarySimilitudeShimura.KOs u (2 * Rank.r)) ((δ : LocalGL₃ u ⧸ UnitarySimilitudeShimura.KOs u (2 * Rank.r))) =
      ((KLf u).map (MulAut.conj δ).toMonoidHom).subgroupOf (KLf u) := by
    ext k
    rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf]
    change (((k : LocalGL₃ u) * δ : LocalGL₃ u) : LocalGL₃ u ⧸ UnitarySimilitudeShimura.KOs u (2 * Rank.r)) = δ ↔ _
    rw [QuotientGroup.eq]
    constructor
    · intro hk
      refine ⟨δ⁻¹ * k * δ, ?_, ?_⟩
      · have e : δ⁻¹ * (k : LocalGL₃ u) * δ = (((k : LocalGL₃ u) * δ)⁻¹ * δ)⁻¹ := by group
        rw [e]; exact (KLf u).inv_mem hk
      · simp [MulAut.conj_apply]; group
    · rintro ⟨x, hx, hxk⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hxk
      rw [← hxk]
      have e : ((δ * x * δ⁻¹) * δ)⁻¹ * δ = x⁻¹ := by group
      rw [e]; exact (KLf u).inv_mem hx
  refine ⟨?_⟩
  rw [← hst, MulAction.index_stabilizer]
  exact ((Set.ncard_pos hf).2 ⟨_, MulAction.mem_orbit_self _⟩).ne'

end ActionFiniteIndex
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank LocalGL₃ KLf VLf)
open Matrix
noncomputable section
namespace UnitaryCusps
namespace ActionFiniteIndex
variable [Rank]

theorem cw_inc_eq_one_of_ne (c : UnitaryVanishing.AllPlacesAboveLSetting) (a b : c.ι) (hab : a ≠ b) (δ : LocalGL₃ (c.v a)) : (c.lw b).cw ((c.lw a).inc δ) = 1 :=
  cw_eq_one_of_smul_fixed _ _ fun y => (c.lw a).inc₀ δ _ (c.off a b hab y).1

theorem cw_inc_eq_apply (c : UnitaryVanishing.AllPlacesAboveLSetting) (g : UnitaryVanishing.GG c.v) (a : c.ι) : (c.lw a).cw (c.inc g) = g a := by
  let H : Subgroup (UnitaryVanishing.GG c.v) :=
    { carrier := {g | (c.lw a).cw (c.inc g) = g a}
      mul_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq, map_mul, Pi.mul_apply] at *; rw [hx, hy]
      one_mem' := by simp
      inv_mem' := fun {x} hx => by simp only [Set.mem_ofPred_eq, map_inv, Pi.inv_apply] at *; rw [hx] }
  refine pi_mem H g fun b => ?_
  show (c.lw a).cw (c.inc (Pi.mulSingle b (g b))) = (Pi.mulSingle b (g b) : UnitaryVanishing.GG c.v) a
  rw [c.inc_one]
  by_cases e : b = a
  · subst e; rw [component_inclusion, Pi.mulSingle_eq_same]
  · rw [cw_inc_eq_one_of_ne c b a e, Pi.mulSingle_eq_of_ne (Ne.symm e)]

theorem inc_K (h : UnitaryVanishing.ModuliProblemHypotheses) (c : UnitaryVanishing.AllPlacesAboveLSetting) (a : c.ι) (δ : LocalGL₃ (c.v a)) : (c.lw a).inc δ ∈ c.i.K ↔ δ ∈ KLf (c.v a) :=
  (h.dict c.k c.D c.i c.L (c.w a) c.E (c.v a) (c.lw a) c.toCy.Ω (c.toCy.sΩ.comp c.s₀) 1 c.hn c.ht c.hm
    (by rw [RingHom.comp_apply]; exact c.ok.2.2.map c.toCy.sΩ) le_rfl (by have := Rank.pos; omega)).1 δ

theorem inc_mem (h : UnitaryVanishing.ModuliProblemHypotheses) (c : UnitaryVanishing.AllPlacesAboveLSetting) (g : UnitaryVanishing.GG c.v) : c.inc g ∈ c.i.K ↔ ∀ a, g a ∈ KLf (c.v a) := by
  constructor
  · intro hg a; rw [← cw_inc_eq_apply c g a]; exact cw_mem_KLf_of_stabilises _ _ hg.1
  · intro hg
    exact pi_mem ((c.i.K).comap c.inc) g fun a => by
      show c.inc (Pi.mulSingle a (g a)) ∈ c.i.K; rw [c.inc_one]; exact (inc_K h c a _).2 (hg a)

theorem comm_K (c : UnitaryVanishing.AllPlacesAboveLSetting) (k : c.D.G) (g : UnitaryVanishing.GG c.v) :
    Commute (k * (c.inc fun a => (c.lw a).cw k)⁻¹) (c.inc g) := by
  set t : UnitaryVanishing.GG c.v := fun a => (c.lw a).cw k with ht
  set m := k * (c.inc t)⁻¹ with hm
  have hc : ∀ a δ, Commute m ((c.lw a).inc δ) := fun a δ => by
    refine comm_of (c.lw a) m (fun y => ?_) ?_ (fun z hz => ?_) δ
    · rw [hm, mul_smul, ← map_inv, (c.lw a).cw₁, cw_inc_eq_apply, (c.lw a).cw₁]
      congr 1
      rw [Matrix.mulVec_mulVec]; simp [t]
    · obtain ⟨ν₁, h₁⟩ := (c.lw a).cw₂ k
      obtain ⟨ν₂, h₂⟩ := (c.lw a).cw₂ (c.inc t⁻¹)
      refine ⟨ν₁ * ν₂, fun y => ?_⟩
      rw [hm, mul_smul, ← map_inv, h₂, h₁, cw_inc_eq_apply]
      congr 1
      simp only [Pi.inv_apply, inv_inv, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, smul_smul, t]
      simp
    · rw [hm, mul_smul, ← map_inv]; exact (c.lw a).cw₀ _ _ ((c.lw a).cw₀ _ _ hz)
  have hmem : c.inc g ∈ Subgroup.centralizer {m} :=
    pi_mem ((Subgroup.centralizer {m}).comap c.inc) g fun a => by
      show c.inc (Pi.mulSingle a (g a)) ∈ Subgroup.centralizer {m}
      rw [c.inc_one, Subgroup.mem_centralizer_iff]
      rintro x rfl
      exact (hc a _).eq
  exact Subgroup.mem_centralizer_iff.1 hmem m rfl

def ev (c : UnitaryVanishing.AllPlacesAboveLSetting) (a : c.ι) : c.LocalLevelStabiliser ∅ →* KLf (c.v a) where
  toFun x := ⟨x.1 a, ((Subgroup.mem_pi _).1 (Subgroup.mem_inf.1 x.2).1) a (Set.mem_univ _)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem ev_surj (c : UnitaryVanishing.AllPlacesAboveLSetting) (a : c.ι) : Function.Surjective (ev c a) := fun x => by
  refine ⟨⟨Pi.mulSingle a x.1, Subgroup.mem_inf.2 ⟨(Subgroup.mem_pi _).2 fun b _ => ?_, ?_⟩⟩, ?_⟩
  · by_cases e : b = a
    · subst e; rw [Pi.mulSingle_eq_same]; exact x.2
    · rw [Pi.mulSingle_eq_of_ne e]; exact (KLf _).one_mem
  · exact Subgroup.mem_iInf.2 fun y => Subgroup.mem_iInf.2 fun hy => ((Set.mem_empty_iff_false _).1 hy).elim
  · exact Subtype.ext (Pi.mulSingle_eq_same (M := fun b => LocalGL₃ (c.v b)) a x.1)

theorem dl_eq_dl_min (c : UnitaryVanishing.AllPlacesAboveLSetting) (a : c.ι) (b : ℕ) : c.dl a b = c.dl a (min b (2 * Rank.r)) := by
  unfold UnitaryVanishing.AllPlacesAboveLSetting.dl UnitaryVanishing.dlt
  congr 1; funext i
  have := i.isLt
  simp [this]

theorem fin_idx (c : UnitaryVanishing.AllPlacesAboveLSetting) (S : Set (c.ι × ℕ)) : ((c.LocalLevelStabiliser S).subgroupOf (c.LocalLevelStabiliser ∅)).FiniteIndex := by
  let Q : c.ι → Fin (2 * Rank.r + 1) → Subgroup (c.LocalLevelStabiliser ∅) := fun a b =>
    (((KLf (c.v a)).map (MulAut.conj (c.dl a b.val)).toMonoidHom).subgroupOf (KLf (c.v a))).comap (ev c a)
  have hQ : ∀ a b, (Q a b).FiniteIndex := fun a b => by
    have := fin_conj (c.dl a b.val)
    exact ⟨by rw [Subgroup.index_comap_of_surjective _ (ev_surj c a)]; exact this.index_ne_zero⟩
  have h1 : (⨅ a, ⨅ b, Q a b).FiniteIndex :=
    Subgroup.finiteIndex_iInf fun a => Subgroup.finiteIndex_iInf fun b => hQ a b
  refine Subgroup.finiteIndex_of_le (H := ⨅ a, ⨅ b, Q a b) ?_
  intro x hx
  simp only [Subgroup.mem_iInf] at hx
  rw [Subgroup.mem_subgroupOf]
  refine Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 x.2).1, Subgroup.mem_iInf.2 fun y => Subgroup.mem_iInf.2 fun hy => ?_⟩
  have := hx y.1 ⟨min y.2 (2 * Rank.r), by omega⟩
  show (x : UnitaryVanishing.GG c.v) y.1 ∈ (KLf (c.v y.1)).map (MulAut.conj (c.dl y.1 y.2)).toMonoidHom
  rw [dl_eq_dl_min c y.1 y.2]
  exact this

end ActionFiniteIndex
end UnitaryCusps

namespace UnitaryVanishing
variable [Rank]

theorem grpM_of (h : ModuliProblemHypotheses) : LocalGroupProperties := fun c =>
  ⟨fun a b hb => ⟨UnitaryCusps.ActionFiniteIndex.dlt_mem_Tset _ _ (c.lw a).deg.2 b hb, UnitaryCusps.ActionFiniteIndex.lam_T _ _ (c.lw a).deg.2 b⟩,
   fun g a => UnitaryCusps.ActionFiniteIndex.cw_inc_eq_apply c g a, fun g => UnitaryCusps.ActionFiniteIndex.inc_mem h c g,
   fun k hk => ⟨fun _ => UnitaryCusps.ActionFiniteIndex.cw_mem_KLf_of_stabilises _ _ hk.1, fun g => UnitaryCusps.ActionFiniteIndex.comm_K c k g⟩,
   fun S => UnitaryCusps.ActionFiniteIndex.fin_idx c S⟩

end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.LevelSubgroupConjugation₂
open IwahoriModel (Rank LocalGL₃ KLf)
open UnitaryVanishing
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
variable [Rank]

theorem mem_levelGroup_iff (c : AllPlacesAboveLSetting) (S : Set (c.ι × ℕ)) (g : GG c.v) :
    g ∈ c.LocalLevelStabiliser S ↔ (∀ a, g a ∈ KLf (c.v a)) ∧
      ∀ x ∈ S, (c.dl x.1 x.2)⁻¹ * g x.1 * c.dl x.1 x.2 ∈ KLf (c.v x.1) := by
  simp only [AllPlacesAboveLSetting.LocalLevelStabiliser, LatticeChainStabiliser, Subgroup.mem_inf, Subgroup.mem_pi, Set.mem_univ, true_implies, Subgroup.mem_iInf,
    Subgroup.mem_comap, Pi.evalMonoidHom_apply, Subgroup.mem_map]
  refine and_congr Iff.rfl (forall_congr' fun x => forall_congr' fun _ => ?_)
  constructor
  · rintro ⟨y, hy, e⟩
    rw [← e]
    convert hy using 1
    simp [MulAut.conj_apply, mul_assoc]
  · intro hm
    refine ⟨_, hm, ?_⟩
    simp [MulAut.conj_apply, mul_assoc]

theorem conj_mem (c : AllPlacesAboveLSetting) (h3 : LocalGroupProperties) {k : c.D.G} (hk : k ∈ c.i.K) (a : c.ι) (δ : LocalGL₃ (c.v a)) :
    ((c.lw a).inc δ)⁻¹ * k * (c.lw a).inc δ ∈ c.i.K ↔ δ⁻¹ * (c.lw a).cw k * δ ∈ KLf (c.v a) := by
  obtain ⟨-, -, hK, h4, -⟩ := h3 c
  obtain ⟨hl, hc⟩ := h4 k hk
  set g : GG c.v := fun b => (c.lw b).cw k with hgdef
  have hg : c.inc g ∈ c.i.K := (hK g).2 hl
  set hh := k * (c.inc g)⁻¹ with hhdef
  have hhK : hh ∈ c.i.K := mul_mem hk (inv_mem hg)
  have hk' : k = hh * c.inc g := by simp [hh]
  have hcm : (c.inc (Pi.mulSingle a δ))⁻¹ * hh = hh * (c.inc (Pi.mulSingle a δ))⁻¹ := by
    rw [← map_inv]; exact ((hc _).eq).symm
  have e : ((c.lw a).inc δ)⁻¹ * k * (c.lw a).inc δ =
      hh * c.inc ((Pi.mulSingle a δ)⁻¹ * g * Pi.mulSingle a δ) := by
    rw [← c.inc_one, map_mul, map_mul, map_inv]
    conv_lhs => rw [hk']
    calc (c.inc (Pi.mulSingle a δ))⁻¹ * (hh * c.inc g) * c.inc (Pi.mulSingle a δ)
        = ((c.inc (Pi.mulSingle a δ))⁻¹ * hh) * c.inc g * c.inc (Pi.mulSingle a δ) := by simp only [mul_assoc]
      _ = hh * ((c.inc (Pi.mulSingle a δ))⁻¹ * c.inc g * c.inc (Pi.mulSingle a δ)) := by
        rw [hcm]; simp only [mul_assoc]
  rw [e, mul_mem_cancel_left hhK, hK]
  constructor
  · intro H
    simpa [g] using H a
  · intro H b
    by_cases hb : b = a
    · subst hb
      simpa [g] using H
    · simpa [g, Pi.mulSingle_eq_of_ne hb] using hl b

theorem exists_ofP (c : AllPlacesAboveLSetting) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {s : c.O₀ →+* Ω}
    (hs : Function.Injective s) (p : InfiniteLevelPoint c.D (s.comp c.s₀)) : ∃ y, c.cx.IsPointOfTowerPoint s p y := by
  obtain ⟨u, hu⟩ := IwahoriModel.SG.Done.entry c.k c.D Ω (s.comp c.s₀) c.i p
  have ad := ((IwahoriModel.SG.Done.levelStructureCalculus_holds c.k c.D Ω (s.comp c.s₀) c.i (HeckeCorrLegsFinite.isUnit_comp_dis c.cx s)).1 u).2 ⟨p, hu⟩
  obtain ⟨y, hy⟩ := (c.S.adm s u hs).2 ad
  exact ⟨y, u, hu, hy⟩

theorem xl (h : ModuliProblemHypotheses) (h3 : LocalGroupProperties) : LevelModelGeometricPoints := by
  intro c S hS Ω _ _ _ s hs
  have hb : ∀ x ∈ S, 1 ≤ x.2 ∧ x.2 < 2 * Rank.r := fun x hx => hS hx
  have hδ : ∀ x ∈ S, c.dl x.1 x.2 ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ (c.v x.1) (2 * Rank.r) (2 * Rank.r - x.2) := fun x hx =>
    ((h3 c).1 x.1 x.2 (by have := hb x hx; omega)).1
  have P := fun x (hx : x ∈ S) => h.cjPts c.cx (c.w x.1) _ (c.SubgroupSchemeAtPlace x.1 x.2) c.E (c.v x.1) (c.lw x.1) Ω s
    (by have := hb x hx; omega) (Nat.sub_le _ _) hs (c.dl x.1 x.2) (hδ x hx)
  refine ⟨fun p => ?_, fun y z p y' z' p' H H' => ?_⟩
  · obtain ⟨y, hy⟩ := exists_ofP c hs p
    have ex : ∀ x (hx : x ∈ S), ∃ zz : Sp Ω ⟶ (c.SubgroupSchemeAtPlace x.1 x.2).C, ∃ p',
        IsPt (c.SubgroupSchemeAtPlace x.1 x.2) s ((c.lw x.1).inc (c.dl x.1 x.2)) zz p p' := by
      intro x hx
      obtain ⟨p', hp'⟩ := HeckeCorrLegsFinite.rel_ex (c := c.cx) (s := s) p ((c.lw x.1).inc (c.dl x.1 x.2))
      obtain ⟨zz, hz, -⟩ := (P x hx).1 p p' hp'
      exact ⟨zz, p', hz⟩
    choose zz hz using ex
    exact ⟨y, zz, hy, hz⟩
  · obtain ⟨hy, hz⟩ := H
    obtain ⟨hy', hz'⟩ := H'
    constructor
    · rintro ⟨rfl, rfl⟩
      obtain ⟨a, haK, hr⟩ := HeckeCorrLegsFinite.exists_rel_of_ofP hy hy'
      refine ⟨a, ⟨haK, (mem_levelGroup_iff c S _).2 ⟨((h3 c).2.2.2.1 a haK).1, fun x hx => ?_⟩⟩, hr⟩
      obtain ⟨q, hq⟩ := hz x hx
      obtain ⟨q', hq'⟩ := hz' x hx
      obtain ⟨a', ha'K, hr', hc⟩ := ((P x hx).2.2.2.2 _ (hδ x hx) _ _ _ _ _ _ hq hq').1 rfl
      have e : a = a' := by
        have := HeckeCorrLegsFinite.rel_free (mul_mem haK (inv_mem ha'K)) (HeckeCorrLegsFinite.rel_mul hr (HeckeCorrLegsFinite.rel_inv hr'))
        exact mul_inv_eq_one.1 this
      subst e
      exact (conj_mem c h3 haK x.1 _).1 hc
    · rintro ⟨k, ⟨hkK, hkJ⟩, hr⟩
      refine ⟨HeckeCorrLegsFinite.ofP_eq_of_rel hkK hr hy hy', ?_⟩
      funext x hx
      obtain ⟨q, hq⟩ := hz x hx
      obtain ⟨q', hq'⟩ := hz' x hx
      exact ((P x hx).2.2.2.2 _ (hδ x hx) _ _ _ _ _ _ hq hq').2
        ⟨k, hkK, hr, (conj_mem c h3 hkK x.1 _).2 (((mem_levelGroup_iff c S _).1 hkJ).2 x hx)⟩

end UnitaryCusps.LevelSubgroupConjugation₂

namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
theorem levelModelPoints_of (h : ModuliProblemHypotheses) (h3 : LocalGroupProperties) : LevelModelGeometricPoints := UnitaryCusps.LevelSubgroupConjugation₂.xl h h3
end UnitaryVanishing
end
end
section
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
theorem torsInv_of (h : ModuliProblemHypotheses) (h3 : LocalGroupProperties) : TorsInv :=
  TorsionInvarianceFromBijection.torsion_invariance_of_bijection_transport h (TorsionBijectionExistence.bij_of h (specialisation_bijective_on_torsion h)) (TransportByRealization.transp_rc (realise_holds₂ h h3) (compare_holds h h3))
end UnitaryVanishing
end
end
section
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
theorem levelModelExists_all (h : ModuliProblemHypotheses) : LevelModelsExist :=
  levelModelExists_of h (torsInv_of h (grpM_of h)) (kerPt_of h) (grpM_of h) (levelModelPoints_of h (grpM_of h))
theorem correspondenceModelExists_all (h : ModuliProblemHypotheses) : CorrespondenceModelsExist :=
  correspondenceModelExists_of h (torsInv_of h (grpM_of h)) (kerPt_of h) (grpM_of h) (levelModelPoints_of h (grpM_of h))
end UnitaryVanishing
end
end
