import Gln.Reciprocity.RegularWeight.ModuliSpaces.AutomorphyFactor.ChartData
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryHeckeMaps.CorrespondenceFromRelation
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.PELDatum
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.CMPointFrame
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.RestrictionTheorem
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.Main
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.ComplexFibre
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open _root_.IwahoriModel.IsogenyCorrespondence
open _root_.IwahoriModel.SG (Dat InfiniteLevelPoint Rel IsImageAtLevel Lev NaiveModuliObject OvL Sh LevelStructureCalculus)
noncomputable section
namespace IwahoriModel.ComplexFramePoints
open _root_.MiddleDegreeVanishing.ComplexFramePoints (p₁)
section tr
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {σ σ' : 𝓞 k →+* ℂ}
def tc (h : σ = σ') (p : InfiniteLevelPoint D σ) : InfiniteLevelPoint D σ' := h ▸ p
theorem rel_transport_iff (h : σ = σ') (a : D.G) (p p' : InfiniteLevelPoint D σ) : Rel a (tc h p) (tc h p') ↔ Rel a p p' := by subst h; rfl
theorem levelImage_transport_iff (h : σ = σ') (i : Lev D) (p : InfiniteLevelPoint D σ) (u : NaiveModuliObject i ℂ) : IsImageAtLevel i (tc h p) u ↔ IsImageAtLevel i p u := by subst h; rfl
theorem attached_transport_iff (h : σ = σ') {i : Lev D} (m : ℕ) (a : D.G) (p p' : InfiniteLevelPoint D σ) (u u' : NaiveModuliObject i ℂ)
    (φ : _root_.UnitaryShimuraModels.AbS.Hom u.X u'.X) : IsAttachedIsogeny m a (tc h p) (tc h p') u u' φ ↔ IsAttachedIsogeny m a p p' u u' φ := by subst h; rfl
theorem transport_transport_symm (h : σ = σ') (p : InfiniteLevelPoint D σ') : tc h (tc h.symm p) = p := by subst h; rfl
end tr
variable (F : Type) [Field F] [NumberField F] [IsCMField F]
structure ModelWithComplexEmbedding : Type 1 where
  c : UnitaryPELSetting F
  i : Lev c.D
  L : SplitPlaceIdempotents c.D.O c.D.I
  O₀ : Type
  [cr : CommRing O₀]
  [dom : IsDomain O₀]
  [dvr : IsDiscreteValuationRing O₀]
  [cz : CharZero O₀]
  s₀ : 𝓞 c.k →+* O₀
  inj : Function.Injective s₀
  ok : i.Ok s₀
  ov : OvL L s₀
  hn : ¬ L.l ∣ i.n
  ht : ¬ L.l ∣ i.t
  hm : ¬ L.l ∣ i.m
  S : Sh i s₀
  dm : ℕ
  [sm : SmoothOfRelativeDimension dm S.f]
  Xb : EtaleCohomologyTheory.SmallScheme₂
  fb : Xb ⟶ Sp O₀
  proj : EtaleCohomologyTheory.IsProj fb
  jX : S.X ⟶ Xb
  [op : IsOpenImmersion jX]
  jf : jX ≫ fb = S.f
  s : O₀ →+* ℂ
  hs : s.comp s₀ = c.sC
  embeddingInjective : Function.Injective s
attribute [instance] ModelWithComplexEmbedding.cr ModelWithComplexEmbedding.dom ModelWithComplexEmbedding.dvr ModelWithComplexEmbedding.cz ModelWithComplexEmbedding.sm ModelWithComplexEmbedding.op
variable {F}
abbrev ModelWithComplexEmbedding.cx (b : ModelWithComplexEmbedding F) : Cx := ⟨b.c.k, b.c.D, b.i, b.L, b.O₀, b.s₀, b.inj, b.ok, b.ov, b.hn, b.ht, b.hm, b.S, b.dm, b.Xb, b.fb,
  b.proj, b.jX, b.jf⟩
structure ComplexBaseChangeCorrespondence (b : ModelWithComplexEmbedding F) {w : b.c.D.I} {j : ℕ} (J : HeckeCorrespondenceScheme b.cx w j) : Type 1 where
  X : EtaleCohomologyTheory.SmallScheme₂
  C : EtaleCohomologyTheory.SmallScheme₂
  fe : X ⟶ Sp ℂ
  gX : X ⟶ b.S.X
  bC : C ⟶ J.C
  c₁ : C ⟶ X
  c₂ : C ⟶ X
  pb : IsPullback gX fe b.S.f (specMapOfRingHom₂ b.s)
  pbC : IsPullback bC c₂ J.c₂ gX
  q₁ : c₁ ≫ gX = bC ≫ J.c₁
  hov : c₂ ≫ fe = c₁ ≫ fe
variable {b : ModelWithComplexEmbedding F} {w : b.c.D.I} {j : ℕ} {J : HeckeCorrespondenceScheme b.cx w j} {Δ : b.c.D.G} {Θ : Set b.c.D.G}
abbrev ModelWithComplexEmbedding.up (b : ModelWithComplexEmbedding F) (p : InfiniteLevelPoint b.c.D b.c.sC) : InfiniteLevelPoint b.c.D (b.s.comp b.s₀) := tc b.hs.symm p
structure CorrespondencePointsDescription (J : HeckeCorrespondenceScheme b.cx w j) (Δ : b.c.D.G) (Θ : Set b.c.D.G) : Prop where
  mem : Δ ∈ Θ
  p1 : ∀ p p', Rel Δ p p' → ∃ z, IsPt J b.s Δ z p p'
  p2 : ∀ z p p', IsPt J b.s Δ z p p' → b.cx.IsPointOfTowerPoint b.s p (z ≫ J.c₂) ∧ b.cx.IsPointOfTowerPoint b.s p' (z ≫ J.c₁)
  p3 : ∀ z : Sp ℂ ⟶ J.C, z ≫ J.c₂ ≫ b.S.f = specMapOfRingHom₂ b.s → ∃ p p', IsPt J b.s Δ z p p'
  p4 : ∀ (z : Sp ℂ ⟶ J.C) p, b.cx.IsPointOfTowerPoint b.s p (z ≫ J.c₂) → ∃ Δ' ∈ Θ, ∃ p', IsPt J b.s Δ' z p p'
  p5 : ∀ Δ' ∈ Θ, ∀ z z' p p' q q', IsPt J b.s Δ z p p' → IsPt J b.s Δ' z' q q' →
    (z = z' ↔ ∃ a ∈ b.i.K, Rel a p q ∧ Δ⁻¹ * a * Δ' ∈ b.i.K)
def FramePairRelation (c : UnitaryPELSetting F) (Z : UnitaryCusps.InfiniteFrame F) (x : GUa F) (Z' : UnitaryCusps.InfiniteFrame F) (x' : GUa F) (a : c.D.G) : Prop :=
  ∃ γ ∈ GUq F, (∃ h : UnitaryCusps.PlacewiseMatrix F, UnitaryCusps.placeDetProduct h ≠ 0 ∧ Z' = UnitaryCusps.changeFrame₂ (UnitaryCusps.actF γ.val Z) h) ∧ x'.1 = rationalToAdelicGL₂ γ * x.1 * (c.eG a).1
def IsPointOfFramePair (G : ComplexBaseChangeCorrespondence b J) (Z : UnitaryCusps.InfiniteFrame F) (x : GUa F) (y : Sp ℂ ⟶ G.X) : Prop :=
  y ≫ G.fe = 𝟙 _ ∧ ∃ (p : InfiniteLevelPoint b.c.D b.c.sC) (o : NaiveModuliObject b.i ℂ), IsImageAtLevel b.i p o ∧ IsUniformisedBy b.c p Z x ∧ y ≫ G.gX ≫ b.S.c = b.S.pt b.s o
def IsCorrespondencePointOfPair (G : ComplexBaseChangeCorrespondence b J) (Δ : b.c.D.G) (Z : UnitaryCusps.InfiniteFrame F) (x : GUa F) (z : UniformisedCohomology.Pts (G.c₁ ≫ G.fe)) : Prop :=
  ∃ p p' : InfiniteLevelPoint b.c.D b.c.sC, IsUniformisedBy b.c p Z x ∧ IsUniformisedBy b.c p' Z (x * b.c.eG Δ) ∧ IsPt J b.s Δ (z.1 ≫ G.bC) (b.up p) (b.up p')
namespace ComplexBaseChangeCorrespondence
variable (G : ComplexBaseChangeCorrespondence b J)
theorem over₂ (z : UniformisedCohomology.Pts (G.c₁ ≫ G.fe)) : z.1 ≫ G.c₂ ≫ G.fe = 𝟙 _ := by rw [G.hov]; exact z.2
theorem lift_ex (z₀ : Sp ℂ ⟶ J.C) (h : z₀ ≫ J.c₂ ≫ b.S.f = specMapOfRingHom₂ b.s) : ∃ z : UniformisedCohomology.Pts (G.c₁ ≫ G.fe), z.1 ≫ G.bC = z₀ := by
  let y := G.pb.lift (z₀ ≫ J.c₂) (𝟙 _) (by rw [Category.assoc, h, Category.id_comp])
  have hy : y ≫ G.gX = z₀ ≫ J.c₂ := G.pb.lift_fst _ _ _
  have hf : y ≫ G.fe = 𝟙 _ := G.pb.lift_snd _ _ _
  let z := G.pbC.lift z₀ y hy.symm
  have h1 : z ≫ G.bC = z₀ := G.pbC.lift_fst _ _ _
  have h2 : z ≫ G.c₂ = y := G.pbC.lift_snd _ _ _
  exact ⟨⟨z, by rw [← G.hov, ← Category.assoc, h2, hf]⟩, h1⟩
theorem pt_inj {z z' : UniformisedCohomology.Pts (G.c₁ ≫ G.fe)} (h : z.1 ≫ G.bC = z'.1 ≫ G.bC) : z = z' := by
  refine Subtype.ext (G.pbC.hom_ext h (G.pb.hom_ext ?_ ?_))
  · rw [Category.assoc, Category.assoc, ← G.pbC.w, ← Category.assoc, h, Category.assoc]
  · rw [Category.assoc, Category.assoc, G.over₂, G.over₂]
variable {G}
theorem rel_iff_framePairRelation (ui : UnIff) {p p' : InfiniteLevelPoint b.c.D b.c.sC} {Z Z' x x'} (a : b.c.D.G) (hZ : UnitaryCusps.IsNeg Z) (hZ' : UnitaryCusps.IsNeg Z')
    (h : IsUniformisedBy b.c p Z x) (h' : IsUniformisedBy b.c p' Z' x') : Rel a p p' ↔ FramePairRelation b.c Z x Z' x' a :=
  ui F b.c p p' Z Z' x x' a hZ hZ' h h'
theorem framePairRelation_self (x : GUa F) (Z : UnitaryCusps.InfiniteFrame F) : FramePairRelation b.c Z x Z x 1 := by
  refine ⟨1, (GUq F).one_mem, ⟨fun _ => 1, by simp [UnitaryCusps.placeDetProduct], ?_⟩, ?_⟩
  · funext w
    simp [UnitaryCusps.changeFrame₂, UnitaryCusps.actF]
  · simp [rationalToAdelicGL₂]
theorem framePairRelation_mul (x : GUa F) (Z : UnitaryCusps.InfiniteFrame F) (a : b.c.D.G) : FramePairRelation b.c Z x Z (x * b.c.eG a) a := by
  refine ⟨1, (GUq F).one_mem, ⟨fun _ => 1, by simp [UnitaryCusps.placeDetProduct], ?_⟩, ?_⟩
  · funext w
    simp [UnitaryCusps.changeFrame₂, UnitaryCusps.actF]
  · simp [rationalToAdelicGL₂]
theorem ex_U (ui : UnIff) (us : UniformisationSurjective) (P : CorrespondencePointsDescription J Δ Θ) (Z : UnitaryCusps.InfiniteFrame F) (x : GUa F) (hZ : UnitaryCusps.IsNeg Z) :
    ∃ z, IsCorrespondencePointOfPair G Δ Z x z := by
  obtain ⟨p, hp⟩ := us F b.c Z x hZ
  obtain ⟨p', hp'⟩ := us F b.c Z (x * b.c.eG Δ) hZ
  have hr : Rel Δ p p' := (rel_iff_framePairRelation ui Δ hZ hZ hp hp').2 (framePairRelation_mul x Z Δ)
  obtain ⟨z₀, hz⟩ := P.p1 (b.up p) (b.up p') ((rel_transport_iff _ _ _ _).2 hr)
  obtain ⟨⟨u, -, hu⟩, -⟩ := P.p2 _ _ _ hz
  have := G.lift_ex z₀ (by
    have e : z₀ ≫ J.c₂ ≫ b.S.f = (z₀ ≫ J.c₂ ≫ b.S.c) ≫ b.S.π := by simp [Sh.f]
    have e2 : (z₀ ≫ J.c₂) ≫ b.S.c = b.S.pt b.s u := hu
    rw [e, show z₀ ≫ J.c₂ ≫ b.S.c = b.S.pt b.s u by rw [← Category.assoc]; exact e2, b.S.pt_over])
  obtain ⟨z, rfl⟩ := this
  exact ⟨z, p, p', hp, hp', hz⟩
theorem eq_U (ui : UnIff) (P : CorrespondencePointsDescription J Δ Θ) {Z Z' x x' z z'} (hZ : UnitaryCusps.IsNeg Z) (hZ' : UnitaryCusps.IsNeg Z') (h : IsCorrespondencePointOfPair G Δ Z x z)
    (h' : IsCorrespondencePointOfPair G Δ Z' x' z') : z = z' ↔ ∃ a ∈ b.i.K, FramePairRelation b.c Z x Z' x' a ∧ Δ⁻¹ * a * Δ ∈ b.i.K := by
  obtain ⟨p, p', hp, -, hz⟩ := h
  obtain ⟨q, q', hq, -, hz'⟩ := h'
  have := P.p5 Δ P.mem _ _ _ _ _ _ hz hz'
  constructor
  · rintro rfl
    obtain ⟨a, ha, h1, h2⟩ := this.1 rfl
    exact ⟨a, ha, (rel_iff_framePairRelation ui a hZ hZ' hp hq).1 ((rel_transport_iff _ _ _ _).1 h1), h2⟩
  · rintro ⟨a, ha, h1, h2⟩
    exact G.pt_inj (this.2 ⟨a, ha, (rel_transport_iff _ _ _ _).2 ((rel_iff_framePairRelation ui a hZ hZ' hp hq).2 h1), h2⟩)
theorem U_of (ui : UnIff) (us : UniformisationSurjective) (P : CorrespondencePointsDescription J Δ Θ) {z q q' Zq xq Z x a} (hz : IsPt J b.s Δ (z.1 ≫ G.bC) (b.up q) q')
    (hq : IsUniformisedBy b.c q Zq xq) (nq : UnitaryCusps.IsNeg Zq) (nZ : UnitaryCusps.IsNeg Z) (hr : FramePairRelation b.c Zq xq Z x a) (ha : a ∈ b.i.K)
    (ha' : Δ⁻¹ * a * Δ ∈ b.i.K) : IsCorrespondencePointOfPair G Δ Z x z := by
  obtain ⟨z₂, hz₂⟩ := ex_U (G := G) ui us P Z x nZ
  obtain ⟨r, r', hr1, hr2, h3⟩ := id hz₂
  have : z = z₂ := G.pt_inj ((P.p5 Δ P.mem _ _ _ _ _ _ hz h3).2
    ⟨a, ha, (rel_transport_iff _ _ _ _).2 ((rel_iff_framePairRelation ui a nq nZ hq hr1).2 hr), ha'⟩)
  rw [this]
  exact hz₂
theorem legs (P : CorrespondencePointsDescription J Δ Θ) {Z x z} (h : IsCorrespondencePointOfPair G Δ Z x z) :
    IsPointOfFramePair G Z x (z.1 ≫ G.c₂) ∧ IsPointOfFramePair G Z (x * b.c.eG Δ) (z.1 ≫ G.c₁) := by
  obtain ⟨p, p', hp, hp', hz⟩ := h
  obtain ⟨⟨u, h1, h2⟩, ⟨u', h3, h4⟩⟩ := P.p2 _ _ _ hz
  have e : (z.1 ≫ G.c₂) ≫ G.gX = (z.1 ≫ G.bC) ≫ J.c₂ := by rw [Category.assoc, ← G.pbC.w, Category.assoc]
  have e' : (z.1 ≫ G.c₁) ≫ G.gX = (z.1 ≫ G.bC) ≫ J.c₁ := by rw [Category.assoc, G.q₁, Category.assoc]
  refine ⟨⟨G.over₂ z, p, u, (levelImage_transport_iff _ _ _ _).1 h1, hp, ?_⟩, ⟨by rw [Category.assoc]; exact z.2, p', u', (levelImage_transport_iff _ _ _ _).1 h3, hp', ?_⟩⟩
  · rw [← Category.assoc, e]
    exact h2
  · rw [← Category.assoc, e']
    exact h4
theorem eq_X (ui : UnIff) (lc : LevelStructureCalculus) {Z x y y'} (nZ : UnitaryCusps.IsNeg Z) (h : IsPointOfFramePair G Z x y) (h' : IsPointOfFramePair G Z x y') : y = y' := by
  obtain ⟨f1, p, o, l, hp, e⟩ := h
  obtain ⟨f2, p', o', l', hp', e'⟩ := h'
  have hd : IsUnit (b.c.sC b.c.D.dis) := by
    rw [← b.hs]
    exact b.ok.2.2.map b.s
  have hi : o.Iso o' := ((lc b.c.k b.c.D ℂ b.c.sC b.i hd).2.2 p p' o o' l l').2
    ⟨1, b.i.K.one_mem, (rel_iff_framePairRelation ui 1 nZ nZ hp hp').2 (framePairRelation_self x Z)⟩
  have e3 := (b.S.pt_iff b.s o o').2 hi
  have := b.S.cl
  have e2 : y ≫ G.gX = y' ≫ G.gX := by
    rw [← cancel_mono b.S.c, Category.assoc, Category.assoc, e, e', e3]
  exact G.pb.hom_ext e2 (f1.trans f2.symm)
theorem of_leg (ui : UnIff) (us : UniformisationSurjective) (ue : ComplexPointsUniformised) (hU : UnitaryLift.Unr F) (P : CorrespondencePointsDescription J Δ Θ) {Z x z} (nZ : UnitaryCusps.IsNeg Z)
    (h : IsPointOfFramePair G Z x (z.1 ≫ G.c₂)) : ∃ a ∈ b.i.K, IsCorrespondencePointOfPair G Δ Z (x * b.c.eG a) z := by
  obtain ⟨-, p₁, o₁, l, hp, e⟩ := h
  have e1 : (z.1 ≫ G.c₂) ≫ G.gX = (z.1 ≫ G.bC) ≫ J.c₂ := by rw [Category.assoc, ← G.pbC.w, Category.assoc]
  have of₁ : b.cx.IsPointOfTowerPoint b.s (b.up p₁) ((z.1 ≫ G.bC) ≫ J.c₂) := ⟨o₁, (levelImage_transport_iff _ _ _ _).2 l, by
    show ((z.1 ≫ G.bC) ≫ J.c₂) ≫ b.S.c = _
    rw [← e1, Category.assoc]
    exact e⟩
  obtain ⟨Δ', hΔ', p', hz⟩ := P.p4 _ _ of₁
  have hov' : (z.1 ≫ G.bC) ≫ J.c₂ ≫ b.S.f = specMapOfRingHom₂ b.s := by
    rw [← Category.assoc, ← e1, Category.assoc, Category.assoc, G.pb.w, ← Category.assoc, ← Category.assoc]
    rw [Category.assoc z.1, G.over₂, Category.id_comp]
  obtain ⟨q, q', hq⟩ := P.p3 _ hov'
  obtain ⟨a, ha, h1, -⟩ := (P.p5 Δ' hΔ' _ _ _ _ _ _ hq hz).1 rfl
  have hq0 : b.up (tc b.hs q) = q := transport_transport_symm b.hs.symm q
  rw [← hq0] at hq h1
  obtain ⟨Zq, xq, nq, hq₀⟩ := ue F b.c (tc b.hs q) hU
  obtain ⟨γ, hγ, hf, hx⟩ := (rel_iff_framePairRelation ui a nq nZ hq₀ hp).1 ((rel_transport_iff _ _ _ _).1 h1)
  have e2 : (b.c.eG a).1 * (b.c.eG a⁻¹).1 = 1 := by
    rw [← Subgroup.coe_mul, ← map_mul, mul_inv_cancel, map_one]
    rfl
  refine ⟨a⁻¹, b.i.K.inv_mem ha, U_of ui us P hq hq₀ nq nZ (a := 1) ⟨γ, hγ, hf, ?_⟩ b.i.K.one_mem (by simp [b.i.K.one_mem])⟩
  rw [Subgroup.coe_mul, hx, map_one, mul_assoc (rationalToAdelicGL₂ γ * xq.1), e2]
  simp
end ComplexBaseChangeCorrespondence
end IwahoriModel.ComplexFramePoints
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex PerfectRingCohomology _root_.IwahoriModel.MatrixMoebiusCocycle
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open _root_.IwahoriModel.IsogenyCorrespondence
open _root_.IwahoriModel.SG (Dat InfiniteLevelPoint Rel IsImageAtLevel Lev NaiveModuliObject OvL Sh LevelStructureCalculus)
open scoped ComplexOrder
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace IwahoriModel.ComplexFramePoints
open _root_.MiddleDegreeVanishing.ComplexFramePoints (chart_inv evA fS fS_over ptOf pointOf_evalAlgHom ptOf_inj smooth_chart)
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def zf (Z : UnitaryCusps.InfiniteFrame F) : UnitaryCusps.PlacewiseMatrix F := fun pl => (Z pl).toRows₁ * ((Z pl).toRows₂)⁻¹
theorem det_ne_zero_and_posDef_of_isNeg {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) (pl) : (Z pl).toRows₂.det ≠ 0 ∧
    (-((Z pl).toRows₁ * ((Z pl).toRows₂)⁻¹ + ((Z pl).toRows₁ * ((Z pl).toRows₂)⁻¹)ᴴ)).PosDef :=
  neg_rows _ _ (by
    rw [← form_rows]
    have : Z pl = stackedBlockRows (Z pl).toRows₁ (Z pl).toRows₂ := (fromRows_toRows _).symm
    rw [← this]
    exact hZ pl)
theorem frameCoordinate_inDom {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) : UnitaryCusps.InDom (zf Z) := fun pl => (det_ne_zero_and_posDef_of_isNeg hZ pl).2
theorem exists_stdFrame_frameCoordinate_eq {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) : ∃ h : UnitaryCusps.PlacewiseMatrix F, UnitaryCusps.placeDetProduct h ≠ 0 ∧
    UnitaryCusps.standardFrame (zf Z) = UnitaryCusps.changeFrame₂ (UnitaryCusps.actF (1 : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F).val Z) h := by
  have hZw : ∀ w, Z w = stackedBlockRows (Z w).toRows₁ (Z w).toRows₂ := fun w => (fromRows_toRows _).symm
  refine ⟨fun w => ((Z w).toRows₂)⁻¹,
    Finset.prod_ne_zero_iff.2 fun w _ => (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 (det_ne_zero_and_posDef_of_isNeg hZ w).1)).ne_zero, ?_⟩
  funext w
  show stackedBlockRows _ 1 = (1 : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F).val.map w.embedding * Z w * _
  rw [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, hZw w, rows_mul]
  show stackedBlockRows ((Z w).toRows₁ * ((Z w).toRows₂)⁻¹) 1 = stackedBlockRows ((Z w).toRows₁ * ((Z w).toRows₂)⁻¹) ((Z w).toRows₂ * ((Z w).toRows₂)⁻¹)
  rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_ne_zero_and_posDef_of_isNeg hZ w).1)]
theorem frameCoordinate_changeFrame_stdFrame (ζ : UnitaryCusps.PlacewiseMatrix F) {h : UnitaryCusps.PlacewiseMatrix F} (hd : UnitaryCusps.placeDetProduct h ≠ 0) : zf (UnitaryCusps.changeFrame₂ (UnitaryCusps.standardFrame ζ) h) = ζ := by
  funext w
  have hw : (h w).det ≠ 0 := (Finset.prod_ne_zero_iff.1 hd) w (Finset.mem_univ _)
  show ((stackedBlockRows (ζ w) 1) * h w).toRows₁ * (((stackedBlockRows (ζ w) 1) * h w).toRows₂)⁻¹ = _
  rw [rows_mul, Matrix.one_mul]
  show (ζ w * h w) * (h w)⁻¹ = _
  rw [Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hw), Matrix.mul_one]
theorem continuous_frameCoordinate {Y : Type} [TopologicalSpace Y] {w : Y → UnitaryCusps.InfiniteFrame F} (hw : Continuous w)
    (hd : ∀ y pl, (w y pl).toRows₂.det ≠ 0) : Continuous fun y => zf (w y) := by
  refine continuous_pi fun pl => ?_
  have h0 : Continuous fun y => w y pl := (continuous_apply pl).comp hw
  have h1 : Continuous fun y => (w y pl).toRows₁ := continuous_matrix fun i j => h0.matrix_elem _ _
  have h2 : Continuous fun y => (w y pl).toRows₂ := continuous_matrix fun i j => h0.matrix_elem _ _
  have h3 : Continuous fun y => ((w y pl).toRows₂)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (h2.matrix_det.inv₀ fun y => hd y pl).smul h2.matrix_adjugate
  exact h1.matrix_mul h3
theorem rho_ex {Y D : Type} [TopologicalSpace Y] [TopologicalSpace D] {B : Set Y} (eD : D ≃ₜ HermitianDomain F) (ζ₀ : D)
    {w : Y → UnitaryCusps.InfiniteFrame F} (wc : ContinuousOn w B) (nw : ∀ z ∈ B, UnitaryCusps.IsNeg (w z)) :
    ∃ ρ₀ : Y → D, ContinuousOn ρ₀ B ∧ ∀ z (hz : z ∈ B), eD (ρ₀ z) = ⟨zf (w z), frameCoordinate_inDom (nw z hz)⟩ := by
  classical
  let ρ₀ : Y → D := fun z => if h : UnitaryCusps.InDom (zf (w z)) then eD.symm ⟨_, h⟩ else ζ₀
  refine ⟨ρ₀, continuousOn_iff_continuous_domRestrict.2 ?_, fun z hz => ?_⟩
  · have e1 : (fun z : B => ρ₀ z.1) = fun z : B => eD.symm (Subtype.mk (zf (w z.1)) (frameCoordinate_inDom (nw z.1 z.2))) := by
      funext z
      simp only [ρ₀, dif_pos (frameCoordinate_inDom (nw z.1 z.2))]
    refine (congrArg Continuous e1).mpr ?_
    have hwr : Continuous fun z : B => w z.1 := continuousOn_iff_continuous_domRestrict.1 wc
    exact eD.symm.continuous.comp (Continuous.subtype_mk (continuous_frameCoordinate hwr fun y pl => (det_ne_zero_and_posDef_of_isNeg (nw y.1 y.2) pl).1) _)
  · simp only [ρ₀, dif_pos (frameCoordinate_inDom (nw z hz)), Homeomorph.apply_symm_apply]
variable {b : ModelWithComplexEmbedding F} {w : b.c.D.I} {j : ℕ} {J : HeckeCorrespondenceScheme b.cx w j} {Δ : b.c.D.G} {Θ : Set b.c.D.G}
theorem U_chg (G : ComplexBaseChangeCorrespondence b J) (ui : UnIff) (us : UniformisationSurjective) (P : CorrespondencePointsDescription J Δ Θ) {Z x z} (nZ : UnitaryCusps.IsNeg Z) (h : IsCorrespondencePointOfPair G Δ Z x z) :
    IsCorrespondencePointOfPair G Δ (UnitaryCusps.standardFrame (zf Z)) x z := by
  obtain ⟨p, p', hp, -, hz⟩ := h
  obtain ⟨hh, hd, e⟩ := exists_stdFrame_frameCoordinate_eq nZ
  refine ComplexBaseChangeCorrespondence.U_of ui us P hz hp nZ (NegativeFrameRationalAction.neg_std ⟨_, frameCoordinate_inDom nZ⟩) (a := 1) ⟨1, (GUq F).one_mem, ⟨hh, hd, e⟩, ?_⟩ b.i.K.one_mem
    (by simp [b.i.K.one_mem])
  simp [rationalToAdelicGL₂]
section fam
variable (G : ComplexBaseChangeCorrespondence b J) (ob : ObjAt) {W : G.C.Opens} (hW : IsAffineOpen W)
abbrev sT (b : ModelWithComplexEmbedding F) (T : Type) [CommRing T] [Algebra ℂ T] : b.O₀ →+* T := (algebraMap ℂ T).comp b.s
theorem sT_comp {T : Type} [CommRing T] [Algebra ℂ T] (σ : T →ₐ[ℂ] ℂ) : σ.toRingHom.comp (sT b T) = b.s := by
  ext a
  exact σ.commutes _
abbrev zT : Sp (Sec (G.c₁ ≫ G.fe) W) ⟶ J.C := fS _ hW ≫ G.bC
theorem over_zT₂ : zT G hW ≫ J.c₂ ≫ b.S.f = specMapOfRingHom₂ (sT b (Sec (G.c₁ ≫ G.fe) W)) := by
  have e1 : fS (G.c₁ ≫ G.fe) hW ≫ G.c₁ ≫ G.fe = specMapOfRingHom₂ (algebraMap ℂ (Sec (G.c₁ ≫ G.fe) W)) := fS_over hW
  have e2 : specMapOfRingHom₂ (sT b (Sec (G.c₁ ≫ G.fe) W)) = specMapOfRingHom₂ (algebraMap ℂ (Sec (G.c₁ ≫ G.fe) W)) ≫ specMapOfRingHom₂ b.s := by
    unfold specMapOfRingHom₂
    rw [← Spec.map_comp]
    rfl
  have e3 : G.bC ≫ J.c₂ ≫ b.S.f = G.c₂ ≫ G.fe ≫ specMapOfRingHom₂ b.s := by
    rw [← Category.assoc, G.pbC.w, Category.assoc, G.pb.w]
  have e4 : G.c₂ ≫ G.fe ≫ specMapOfRingHom₂ b.s = G.c₁ ≫ G.fe ≫ specMapOfRingHom₂ b.s := by
    rw [← Category.assoc, G.hov, Category.assoc]
  rw [Category.assoc, e3, e4, e2, ← e1]
  simp only [Category.assoc]
theorem over_zT₁ : zT G hW ≫ J.c₁ ≫ b.S.f = specMapOfRingHom₂ (sT b (Sec (G.c₁ ≫ G.fe) W)) := by
  rw [J.ov]
  exact over_zT₂ G hW
variable {G ob hW}
include ob
theorem fib {u u' : NaiveModuliObject b.i (Sec (G.c₁ ≫ G.fe) W)} {φ : _root_.UnitaryShimuraModels.AbS.Hom u.X u'.X}
    (hu : b.cx.IsObjectAtPoint (sT b _) (zT G hW ≫ J.c₂) u) (hu' : b.cx.IsObjectAtPoint (sT b _) (zT G hW ≫ J.c₁) u')
    (R : J.Rep (sT b _) (zT G hW) u u' φ) [IsNoetherianRing (Sec (G.c₁ ≫ G.fe) W)] (σ : Sec (G.c₁ ≫ G.fe) W →ₐ[ℂ] ℂ)
    {v v' : NaiveModuliObject b.i ℂ} (hv : b.cx.IsObjectAtPoint b.s ((specMapOfRingHom₂ σ.toRingHom ≫ zT G hW) ≫ J.c₂) v)
    (hv' : b.cx.IsObjectAtPoint b.s ((specMapOfRingHom₂ σ.toRingHom ≫ zT G hW) ≫ J.c₁) v') :
    ∃ (g : v.X.A ⟶ u.X.A) (g' : v'.X.A ⟶ u'.X.A) (φ' : _root_.UnitaryShimuraModels.AbS.Hom v.X v'.X), IsBaseChangeUpToLocallyTrivial σ.toRingHom u v g ∧
      IsBaseChangeUpToLocallyTrivial σ.toRingHom u' v' g' ∧ _root_.UnitaryShimuraModels.AbS.Hom.m φ' ≫ g' = g ≫ _root_.UnitaryShimuraModels.AbS.Hom.m φ ∧
      J.Rep b.s (specMapOfRingHom₂ σ.toRingHom ≫ zT G hW) v v' φ' := by
  have hc := sT_comp (b := b) σ
  obtain ⟨g, h1⟩ := ((ob b.cx).2.2.1 _ ℂ (sT b _) σ.toRingHom _ u v hu).1 (by
    rw [hc, ← Category.assoc]
    exact hv)
  obtain ⟨g', h2⟩ := ((ob b.cx).2.2.1 _ ℂ (sT b _) σ.toRingHom _ u' v' hu').1 (by
    rw [hc, ← Category.assoc]
    exact hv')
  obtain ⟨B, hB⟩ := _root_.UnitaryShimuraModels.bcHom_holds _ ℂ σ.toRingHom _ _ u.X v.X g u'.X v'.X g' h1.1 h2.1
  have R' := J.bc σ.toRingHom v v' (B φ) g g' R h1 h2 (hB φ).1
  rw [hc] at R'
  exact ⟨g, g', B φ, h1, h2, (hB φ).1, R'⟩
omit ob
theorem specMap_algHom_comp_structure {T : Type} [CommRing T] [Algebra ℂ T] (σ : T →ₐ[ℂ] ℂ) : specMapOfRingHom₂ σ.toRingHom ≫ specMapOfRingHom₂ (sT b T) = specMapOfRingHom₂ b.s := by
  rw [← sT_comp (b := b) σ]
  unfold specMapOfRingHom₂
  rw [← Spec.map_comp]
  rfl
variable (G ob)
include ob
set_option maxHeartbeats 1600000 in
theorem loc_Q (ui : UnIff) (us : UniformisationSurjective) (uh : HolomorphicIsogenySpreading) (hU : UnitaryLift.Unr F) (P : CorrespondencePointsDescription J Δ Θ) {e : ℕ}
    [SmoothOfRelativeDimension e (G.c₁ ≫ G.fe)] {D : Type} [TopologicalSpace D] (hm : D ≃ₜ (Fin (2 * e) → ℝ))
    (eD : D ≃ₜ HermitianDomain F) (ζ₀ : D) (x : GUa F) (z₀ : UniformisedCohomology.Pts (G.c₁ ≫ G.fe)) (h : IsCorrespondencePointOfPair G Δ (UnitaryCusps.standardFrame (eD ζ₀).1) x z₀) :
    ∃ (N : Set (UniformisedCohomology.Pts (G.c₁ ≫ G.fe))) (ρ : UniformisedCohomology.Pts (G.c₁ ≫ G.fe) → D), IsOpen N ∧ z₀ ∈ N ∧ ρ z₀ = ζ₀ ∧ ContinuousOn ρ N ∧
      (∀ z ∈ N, IsCorrespondencePointOfPair G Δ (UnitaryCusps.standardFrame (eD (ρ z)).1) x z) ∧ ∀ O, IsOpen O → O ⊆ N → IsOpen (ρ '' O) := by
  classical
  obtain ⟨W, hW, hx, hsm⟩ := smooth_chart (f₀ := G.c₁ ≫ G.fe) e z₀.pt
  have := hsm
  have hss : Algebra.IsStandardSmooth ℂ (Sec (G.c₁ ≫ G.fe) W) := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth e
  have : Algebra.FinitePresentation ℂ (Sec (G.c₁ ≫ G.fe) W) := inferInstance
  have : Algebra.FiniteType ℂ (Sec (G.c₁ ≫ G.fe) W) := inferInstance
  have : IsNoetherianRing (Sec (G.c₁ ≫ G.fe) W) := Algebra.FiniteType.isNoetherianRing ℂ _
  have h0 : ⊤ ≤ z₀.1 ⁻¹ᵁ W := UniformisedCohomology.EvaluationPointContinuity.top_le_of_mem _ _ hx
  have hz₀ : ptOf hW (evA z₀ h0) = z₀ := pointOf_evalAlgHom hW z₀ h0
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀, σ₀ = evA z₀ h0 := ⟨_, rfl⟩
  rw [← hσ₀] at hz₀
  have e0 : z₀.1 = specMapOfRingHom₂ σ₀.toRingHom ≫ fS _ hW := (congrArg Subtype.val hz₀).symm
  obtain ⟨u, hu⟩ := (ob b.cx).1 _ (sT b _) (zT G hW ≫ J.c₂) (by rw [Category.assoc]; exact over_zT₂ G hW)
  obtain ⟨u', hu'⟩ := (ob b.cx).1 _ (sT b _) (zT G hW ≫ J.c₁) (by rw [Category.assoc]; exact over_zT₁ G hW)
  obtain ⟨φ, R⟩ := J.ex (sT b _) (zT G hW) u u' hu hu'
  obtain ⟨p, p', hp, hp', -, u₁, u₁', φ₁, att, R₁⟩ := h
  have ez₀ : z₀.1 ≫ G.bC = specMapOfRingHom₂ σ₀.toRingHom ≫ zT G hW := by rw [e0, Category.assoc]
  rw [ez₀] at R₁
  obtain ⟨g, g', ψ, h1, h2, sq, R₂⟩ := fib (ob := ob) hu hu' R σ₀ (J.at₂ R₁) (J.at₁ R₁)
  have eψ : φ₁ = ψ := (J.eq_iff R₁ R₂).1 rfl
  subst eψ
  obtain ⟨ch, w, wc, ⟨h₀, hd₀, hw0⟩, hw⟩ := uh F b.c b.i _ e σ₀ u u' φ b.L.l Δ _ x p p' u₁ u₁' g g' φ₁ hU b.L.prime.pos
    (NegativeFrameRationalAction.neg_std (eD ζ₀)) hp hp' h1 h2 sq ((attached_transport_iff _ _ _ _ _ _ _ _).1 att)
  have key : ∀ z ∈ Metric.ball (0 : Fin e → ℂ) ch.r, IsCorrespondencePointOfPair G Δ (w z) x (ptOf hW (ch.σ z)) := by
    intro z hz
    have ez : (ptOf hW (ch.σ z)).1 ≫ G.bC = specMapOfRingHom₂ (ch.σ z).toRingHom ≫ zT G hW := Category.assoc _ _ _
    obtain ⟨v, hv⟩ := (ob b.cx).1 ℂ b.s ((specMapOfRingHom₂ (ch.σ z).toRingHom ≫ zT G hW) ≫ J.c₂) (by
      rw [Category.assoc, Category.assoc, over_zT₂, specMap_algHom_comp_structure])
    obtain ⟨v', hv'⟩ := (ob b.cx).1 ℂ b.s ((specMapOfRingHom₂ (ch.σ z).toRingHom ≫ zT G hW) ≫ J.c₁) (by
      rw [Category.assoc, Category.assoc, over_zT₁, specMap_algHom_comp_structure])
    obtain ⟨g₁, g₁', φ', k1, k2, sq', R'⟩ := fib (ob := ob) hu hu' R (ch.σ z) hv hv'
    obtain ⟨nw, hh⟩ := hw z hz
    obtain ⟨q, q', hq, hq', at'⟩ := hh v v' g₁ g₁' φ' k1 k2 sq'
    exact ⟨q, q', hq, hq', (rel_transport_iff _ _ _ _).2 ((ComplexBaseChangeCorrespondence.rel_iff_framePairRelation ui Δ nw nw hq hq').2 (ComplexBaseChangeCorrespondence.framePairRelation_mul x _ Δ)), v, v', φ',
      (attached_transport_iff _ _ _ _ _ _ _ _).2 at', by rw [ez]; exact R'⟩
  have nw := fun z hz => (hw z hz).1
  obtain ⟨ρ₀, hc, hρ⟩ := rho_ex eD ζ₀ wc nw
  have hi : Set.InjOn ρ₀ (Metric.ball 0 ch.r) := by
    intro z hz z' hz' e1
    have e2 : zf (w z) = zf (w z') := by
      have := congrArg eD e1
      rw [hρ z hz, hρ z' hz'] at this
      exact congrArg Subtype.val this
    have U1 := U_chg G ui us P (nw z hz) (key z hz)
    have U2 := U_chg G ui us P (nw z' hz') (key z' hz')
    rw [e2] at U1
    have nS := NegativeFrameRationalAction.neg_std ⟨_, frameCoordinate_inDom (nw z' hz')⟩
    have := (ComplexBaseChangeCorrespondence.eq_U ui P nS nS U1 U2).2 ⟨1, b.i.K.one_mem, ComplexBaseChangeCorrespondence.framePairRelation_self x _, by simp [b.i.K.one_mem]⟩
    exact ch.inj hz hz' (ptOf_inj hW this)
  obtain ⟨N, ρ, hN, hin, h00, hcont, hy, hop⟩ := chart_inv hW ch hm hc hi
  refine ⟨N, ρ, hN, hz₀ ▸ hin, ?_, hcont, fun y hyN => ?_, hop⟩
  · rw [← hz₀, h00]
    apply eD.injective
    rw [hρ 0 (Metric.mem_ball_self ch.pos)]
    refine Subtype.ext ?_
    show zf (w 0) = _
    rw [hw0]
    exact frameCoordinate_changeFrame_stdFrame _ hd₀
  · obtain ⟨z, hz, e1, e2⟩ := hy y hyN
    rw [e2, hρ z hz]
    subst e1
    exact U_chg G ui us P (nw z hz) (key z hz)
end fam
end IwahoriModel.ComplexFramePoints
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open CategoryTheory.Limits
noncomputable section
namespace IwahoriModel.ComplexFramePoints
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable {b : ModelWithComplexEmbedding F} {w : b.c.D.I} {j : ℕ} {J : IwahoriModel.IsogenyCorrespondence.HeckeCorrespondenceScheme b.cx w j}
theorem ComplexBaseChangeCorrespondence.pb₁ (G : ComplexBaseChangeCorrespondence b J) : IsPullback G.bC G.c₁ J.c₁ G.gX := by
  have w1 : ∀ s : PullbackCone J.c₁ G.gX, (s.fst ≫ J.c₂) ≫ b.S.f = (s.snd ≫ G.fe) ≫ specMapOfRingHom₂ b.s := fun s => by
    rw [Category.assoc, ← J.ov, ← Category.assoc, s.condition, Category.assoc, Category.assoc]
    have := G.pb.w
    rw [this]
  let y₂ : ∀ s : PullbackCone J.c₁ G.gX, s.pt ⟶ G.X := fun s => G.pb.lift _ _ (w1 s)
  have y1 : ∀ s, y₂ s ≫ G.gX = s.fst ≫ J.c₂ := fun s => G.pb.lift_fst _ _ _
  have y2 : ∀ s, y₂ s ≫ G.fe = s.snd ≫ G.fe := fun s => G.pb.lift_snd _ _ _
  let l : ∀ s : PullbackCone J.c₁ G.gX, s.pt ⟶ G.C := fun s => G.pbC.lift s.fst (y₂ s) (y1 s).symm
  have l1 : ∀ s, l s ≫ G.bC = s.fst := fun s => G.pbC.lift_fst _ _ _
  have l2 : ∀ s, l s ≫ G.c₂ = y₂ s := fun s => G.pbC.lift_snd _ _ _
  refine ⟨⟨G.q₁.symm⟩, ⟨PullbackCone.IsLimit.mk _ l l1 (fun s => ?_) (fun s m h1 h2 => ?_)⟩⟩
  · refine G.pb.hom_ext ?_ ?_
    · rw [Category.assoc, G.q₁, ← Category.assoc, l1, s.condition]
    · rw [Category.assoc, ← G.hov, ← Category.assoc, l2, y2]
  · refine G.pbC.hom_ext (h1.trans (l1 s).symm) (G.pb.hom_ext ?_ ?_)
    · rw [Category.assoc, Category.assoc, ← G.pbC.w, ← Category.assoc, h1, ← Category.assoc, l1]
    · rw [Category.assoc, G.hov, ← Category.assoc, h2, l2, y2]
end IwahoriModel.ComplexFramePoints
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace IwahoriModel
namespace ComplexFramePoints
open _root_.MiddleDegreeVanishing.ComplexFramePoints (assemble)
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem mem_K {A B Gp : Type} [Group A] [Group B] [Group Gp] (e₁ : A ≃* Gp) (e₂ : B ≃* Gp) {K : Subgroup A} {L : Subgroup B}
    (h : K.map e₁.toMonoidHom = L.map e₂.toMonoidHom) {k : A} {a : B} (e : e₁ k = e₂ a) : k ∈ K ↔ a ∈ L := by
  constructor
  · intro hk
    have : e₁ k ∈ L.map e₂.toMonoidHom := h ▸ Subgroup.mem_map_of_mem _ hk
    obtain ⟨a', ha', e'⟩ := this
    rwa [← e₂.injective (e'.trans e)]
  · intro ha
    have : e₂ a ∈ K.map e₁.toMonoidHom := h ▸ Subgroup.mem_map_of_mem _ ha
    obtain ⟨k', hk', e'⟩ := this
    rwa [← e₁.injective (e'.trans e.symm)]
end ComplexFramePoints
open _root_.MiddleDegreeVanishing.ComplexFramePoints (assemble) in
open ComplexFramePoints in
theorem isCorrU (uh : HolomorphicIsogenySpreading) (ui : UnIff) (us : UniformisationSurjective) (ue : ComplexPointsUniformised) (ob : IwahoriModel.IsogenyCorrespondence.ObjAt) : IsHeckeCorrespondenceComplex := by
  intro F _ _ _ c g e𝒢 eΓ n t hn h3 ht V SX e eD L O₀ _ _ _ _ s₀ inj ok ov hn' ht' hm' S dm _ Xb fb proj jX _ jf s a w u lw j J
    δ C' bC c₁ c₂ hU hK hef hε hsinj hs ha hobj hV hmoeb hι hinc hj1 hj4 hδ hov pbC q₁ cp ce
  let b : ModelWithComplexEmbedding F := ⟨c, principalLevelOfType c.D n t h3 ht, L, O₀, s₀, inj, ok, ov, hn', ht', hm', S, dm, Xb, fb, proj, jX, jf, s, hs, hsinj⟩
  let J' : IwahoriModel.IsogenyCorrespondence.HeckeCorrespondenceScheme b.cx w j := J
  have pb : IsPullback (e.hom ≫ a) (V.j ≫ V.f) S.f (specMapOfRingHom₂ s) :=
    IsPullback.of_iso ha e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp [← hef]) (by simp) (by simp)
  let G : ComplexBaseChangeCorrespondence b J' := ⟨V.X, C', V.j ≫ V.f, e.hom ≫ a, bC, c₁, c₂, pb, pbC, q₁, hov⟩
  obtain ⟨k1, k2, k3, k4, k5⟩ := cp b.cx w j J' F u lw ℂ b.s hj1 hj4 hsinj δ hδ
  have P : CorrespondencePointsDescription J' (lw.inc δ) (lw.inc '' UnitarySimilitudeShimura.HeckeDoubleCoset₂ u (2 * Rank.r) j) :=
    ⟨⟨δ, hδ, rfl⟩, fun p p' hr => (k1 p p' hr).exists, k2, k3, fun z p h => by
      obtain ⟨δ', h1, p', h2⟩ := k4 z p h
      exact ⟨_, ⟨δ', h1, rfl⟩, p', h2⟩, by
      rintro _ ⟨δ', h1, rfl⟩
      exact k5 δ' h1⟩
  obtain ⟨f₂, e₂⟩ := ce b.cx w j J' F u lw ℂ s V.X C' (e.hom ≫ a) (V.j ≫ V.f) bC c₂ hj1 hj4 hsinj pb (Or.inl pbC)
  obtain ⟨f₁, e₁⟩ := ce b.cx w j J' F u lw ℂ s V.X C' (e.hom ≫ a) (V.j ≫ V.f) bC c₁ hj1 hj4 hsinj pb (Or.inr G.pb₁)
  have lc := IwahoriModel.SG.Done.levelStructureCalculus_holds
  have nS : ∀ ζ, UnitaryCusps.IsNeg (UnitaryCusps.standardFrame (eD ζ).1) := fun ζ => NegativeFrameRationalAction.neg_std (eD ζ)
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = lw.inc δ := ⟨_, rfl⟩
  rw [← hΔ] at P ⊢
  obtain ⟨δ', hδ'⟩ : ∃ δ', δ' = e𝒢.symm (c.eG Δ) := ⟨_, rfl⟩
  rw [← hδ']
  have hδe : e𝒢 δ' = c.eG Δ := by rw [hδ', e𝒢.apply_symm_apply]
  have hKm : ∀ (k : g.𝒢) (a₀ : c.D.G), e𝒢 k = c.eG a₀ → (k ∈ g.K n ↔ a₀ ∈ (principalLevelOfType c.D n t h3 ht).K) :=
    fun k a₀ h => mem_K e𝒢 c.eG hK h
  have hPt : ∀ ζ (x : g.𝒢), IsPointOfFramePair G (UnitaryCusps.standardFrame (eD ζ).1) (e𝒢 x) (V.u ζ (x : g.𝒢 ⧸ g.K n)).1 := fun ζ x => by
    obtain ⟨-, p, o, l, hu, hy⟩ := hV ζ x
    refine ⟨(V.u ζ x).2, p, o, l, hu, ?_⟩
    show (V.u ζ x).1 ≫ (e.hom ≫ a) ≫ S.c = _
    rw [Category.assoc e.hom, ← Category.assoc]
    exact hobj o _ hy
  have sm : SmoothOfRelativeDimension (Rank.r ^ 2 * Fintype.card (InfinitePlace F)) (c₁ ≫ V.j ≫ V.f) := by
    have : SmoothOfRelativeDimension (0 + Rank.r ^ 2 * Fintype.card (InfinitePlace F)) (c₁ ≫ V.j ≫ V.f) := inferInstance
    rwa [zero_add] at this
  have heq : ∀ (ζ : V.D) (x : g.𝒢) (z : UniformisedCohomology.Pts (c₁ ≫ V.j ≫ V.f)) (ζ' : V.D) (x' : g.𝒢) (z' : UniformisedCohomology.Pts (c₁ ≫ V.j ≫ V.f)),
      IsCorrespondencePointOfPair G Δ (UnitaryCusps.standardFrame (eD ζ).1) (e𝒢 x) z → IsCorrespondencePointOfPair G Δ (UnitaryCusps.standardFrame (eD ζ').1) (e𝒢 x') z' →
      (z = z' ↔ ∃ γ : g.Γ, γ • ζ = ζ' ∧ (g.ι γ * x)⁻¹ * x' ∈ g.K n ∧ δ'⁻¹ * ((g.ι γ * x)⁻¹ * x') * δ' ∈ g.K n) := by
    intro ζ x z ζ' x' z' q q'
    rw [ComplexBaseChangeCorrespondence.eq_U ui P (nS ζ) (nS ζ') q q']
    constructor
    · rintro ⟨a₀, ha₀, ⟨γ₀, hγ, hf, hx⟩, hb⟩
      obtain ⟨γ, eγ⟩ : ∃ γ, eΓ γ = ⟨γ₀, hγ⟩ := ⟨eΓ.symm _, eΓ.apply_symm_apply _⟩
      obtain ⟨hh, hι'⟩ := hι γ
      have he : e𝒢 ((g.ι γ * x)⁻¹ * x') = c.eG a₀ := by
        have : e𝒢 x' = e𝒢 (g.ι γ) * e𝒢 x * c.eG a₀ := Subtype.ext (by
          rw [Subgroup.coe_mul, Subgroup.coe_mul, hι', hx]
          show rationalToAdelicGL₂ γ₀ * _ * _ = rationalToAdelicGL₂ (eΓ γ).1 * _ * _
          rw [show (eΓ γ).1 = γ₀ from congrArg Subtype.val eγ])
        rw [map_mul, map_inv, map_mul, this]
        group
      refine ⟨γ, ?_, (hKm _ _ he).2 ha₀, (hKm _ (Δ⁻¹ * a₀ * Δ) ?_).2 hb⟩
      · apply eD.injective
        apply Subtype.ext
        rw [hmoeb, eγ]
        exact ((NegativeFrameRationalAction.frame_iff ⟨γ₀, hγ⟩ (eD ζ) (eD ζ')).1 hf).symm
      · rw [map_mul, map_mul, he, map_inv, hδe, map_mul, map_mul, map_inv]
    · rintro ⟨γ, hγ, hk, hk'⟩
      obtain ⟨k, hkd⟩ : ∃ k, k = (g.ι γ * x)⁻¹ * x' := ⟨_, rfl⟩
      rw [← hkd] at hk hk'
      obtain ⟨hh, hι'⟩ := hι γ
      obtain ⟨a₀, he⟩ : ∃ a₀, e𝒢 k = c.eG a₀ := ⟨c.eG.symm _, (c.eG.apply_symm_apply _).symm⟩
      have e2 : e𝒢 x' = e𝒢 (g.ι γ) * e𝒢 x * e𝒢 k := by
        rw [← map_mul, ← map_mul, hkd]
        group
      refine ⟨a₀, (hKm _ _ he).1 hk, ⟨(eΓ γ).1, (eΓ γ).2, (NegativeFrameRationalAction.frame_iff (eΓ γ) (eD ζ) (eD ζ')).2 ?_, ?_⟩,
        (hKm _ _ ?_).1 hk'⟩
      · rw [← hγ]
        exact hmoeb γ ζ
      · rw [e2, he, hι']
        rfl
      · rw [map_mul, map_mul, he, map_inv, hδe, map_mul, map_mul, map_inv]
  have hsrj : ∀ z : UniformisedCohomology.Pts (c₁ ≫ V.j ≫ V.f), ∃ (ζ : V.D) (x : g.𝒢), IsCorrespondencePointOfPair G Δ (UnitaryCusps.standardFrame (eD ζ).1) (e𝒢 x) z := by
    intro z
    obtain ⟨ζ, s', hs'⟩ := V.unif.srj (z.map c₂ hov)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective s'
    have h1 := hPt ζ x
    rw [show (V.u ζ (x : g.𝒢 ⧸ g.K n)) = _ from hs'] at h1
    obtain ⟨a₀, -, hq⟩ := ComplexBaseChangeCorrespondence.of_leg (G := G) ui us ue hU P (nS ζ) (z := z) h1
    refine ⟨ζ, x * e𝒢.symm (c.eG a₀), ?_⟩
    rw [map_mul, e𝒢.apply_symm_apply]
    exact hq
  refine ⟨f₁, e₁, f₂, e₂, hov, ?_⟩
  exact assemble (K := g.K n) g.ι δ' (fun _ _ => rfl) (V.j ≫ V.f) c₁ c₂ hov V.u V.unif
    (fun ζ x z => IsCorrespondencePointOfPair G Δ (UnitaryCusps.standardFrame (eD ζ).1) (e𝒢 x) z) (fun ζ x => ComplexBaseChangeCorrespondence.ex_U (G := G) ui us P _ (e𝒢 x) (nS ζ))
    (fun ζ x z q => Subtype.ext (ComplexBaseChangeCorrespondence.eq_X ui lc (nS ζ) (ComplexBaseChangeCorrespondence.legs P q).1 (hPt ζ x)))
    (fun ζ x z q => Subtype.ext (ComplexBaseChangeCorrespondence.eq_X ui lc (nS ζ) (ComplexBaseChangeCorrespondence.legs P q).2 (by
      have := hPt ζ (x * δ')
      rwa [map_mul, hδe] at this))) heq hsrj
    (fun ζ₀ x z₀ q => loc_Q G ob ui us uh hU P V.cell.some eD ζ₀ _ z₀ q)
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace IwahoriModel
open _root_.MiddleDegreeVanishing.ComplexFramePoints (assemble) in
open ComplexFramePoints in
theorem isCorrG (uh : HolomorphicIsogenySpreading) (ui : UnIff) (us : UniformisationSurjective) (ue : ComplexPointsUniformised) (ob : IwahoriModel.IsogenyCorrespondence.ObjAt) : IsHeckeCorrAnyLevel := by
  intro F _ _ _ c g e𝒢 eΓ n i V SX e eD L O₀ _ _ _ _ s₀ inj ok ov hn' ht' hm' S dm _ Xb fb proj jX _ jf s a w u lw j J
    δ C' bC c₁ c₂ hU hK hef hε hsinj hs ha hobj hV hmoeb hι hinc hj1 hj4 hδ hov pbC q₁ cp ce
  let b : ModelWithComplexEmbedding F := ⟨c, i, L, O₀, s₀, inj, ok, ov, hn', ht', hm', S, dm, Xb, fb, proj, jX, jf, s, hs, hsinj⟩
  let J' : IwahoriModel.IsogenyCorrespondence.HeckeCorrespondenceScheme b.cx w j := J
  have pb : IsPullback (e.hom ≫ a) (V.j ≫ V.f) S.f (specMapOfRingHom₂ s) :=
    IsPullback.of_iso ha e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp [← hef]) (by simp) (by simp)
  let G : ComplexBaseChangeCorrespondence b J' := ⟨V.X, C', V.j ≫ V.f, e.hom ≫ a, bC, c₁, c₂, pb, pbC, q₁, hov⟩
  obtain ⟨k1, k2, k3, k4, k5⟩ := cp b.cx w j J' F u lw ℂ b.s hj1 hj4 hsinj δ hδ
  have P : CorrespondencePointsDescription J' (lw.inc δ) (lw.inc '' UnitarySimilitudeShimura.HeckeDoubleCoset₂ u (2 * Rank.r) j) :=
    ⟨⟨δ, hδ, rfl⟩, fun p p' hr => (k1 p p' hr).exists, k2, k3, fun z p h => by
      obtain ⟨δ', h1, p', h2⟩ := k4 z p h
      exact ⟨_, ⟨δ', h1, rfl⟩, p', h2⟩, by
      rintro _ ⟨δ', h1, rfl⟩
      exact k5 δ' h1⟩
  obtain ⟨f₂, e₂⟩ := ce b.cx w j J' F u lw ℂ s V.X C' (e.hom ≫ a) (V.j ≫ V.f) bC c₂ hj1 hj4 hsinj pb (Or.inl pbC)
  obtain ⟨f₁, e₁⟩ := ce b.cx w j J' F u lw ℂ s V.X C' (e.hom ≫ a) (V.j ≫ V.f) bC c₁ hj1 hj4 hsinj pb (Or.inr G.pb₁)
  have lc := IwahoriModel.SG.Done.levelStructureCalculus_holds
  have nS : ∀ ζ, UnitaryCusps.IsNeg (UnitaryCusps.standardFrame (eD ζ).1) := fun ζ => NegativeFrameRationalAction.neg_std (eD ζ)
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = lw.inc δ := ⟨_, rfl⟩
  rw [← hΔ] at P ⊢
  obtain ⟨δ', hδ'⟩ : ∃ δ', δ' = e𝒢.symm (c.eG Δ) := ⟨_, rfl⟩
  rw [← hδ']
  have hδe : e𝒢 δ' = c.eG Δ := by rw [hδ', e𝒢.apply_symm_apply]
  have hKm : ∀ (k : g.𝒢) (a₀ : c.D.G), e𝒢 k = c.eG a₀ → (k ∈ g.K n ↔ a₀ ∈ i.K) :=
    fun k a₀ h => mem_K e𝒢 c.eG hK h
  have hPt : ∀ ζ (x : g.𝒢), IsPointOfFramePair G (UnitaryCusps.standardFrame (eD ζ).1) (e𝒢 x) (V.u ζ (x : g.𝒢 ⧸ g.K n)).1 := fun ζ x => by
    obtain ⟨-, p, o, l, hu, hy⟩ := hV ζ x
    refine ⟨(V.u ζ x).2, p, o, l, hu, ?_⟩
    show (V.u ζ x).1 ≫ (e.hom ≫ a) ≫ S.c = _
    rw [Category.assoc e.hom, ← Category.assoc]
    exact hobj o _ hy
  have sm : SmoothOfRelativeDimension (Rank.r ^ 2 * Fintype.card (InfinitePlace F)) (c₁ ≫ V.j ≫ V.f) := by
    have : SmoothOfRelativeDimension (0 + Rank.r ^ 2 * Fintype.card (InfinitePlace F)) (c₁ ≫ V.j ≫ V.f) := inferInstance
    rwa [zero_add] at this
  have heq : ∀ (ζ : V.D) (x : g.𝒢) (z : UniformisedCohomology.Pts (c₁ ≫ V.j ≫ V.f)) (ζ' : V.D) (x' : g.𝒢) (z' : UniformisedCohomology.Pts (c₁ ≫ V.j ≫ V.f)),
      IsCorrespondencePointOfPair G Δ (UnitaryCusps.standardFrame (eD ζ).1) (e𝒢 x) z → IsCorrespondencePointOfPair G Δ (UnitaryCusps.standardFrame (eD ζ').1) (e𝒢 x') z' →
      (z = z' ↔ ∃ γ : g.Γ, γ • ζ = ζ' ∧ (g.ι γ * x)⁻¹ * x' ∈ g.K n ∧ δ'⁻¹ * ((g.ι γ * x)⁻¹ * x') * δ' ∈ g.K n) := by
    intro ζ x z ζ' x' z' q q'
    rw [ComplexBaseChangeCorrespondence.eq_U ui P (nS ζ) (nS ζ') q q']
    constructor
    · rintro ⟨a₀, ha₀, ⟨γ₀, hγ, hf, hx⟩, hb⟩
      obtain ⟨γ, eγ⟩ : ∃ γ, eΓ γ = ⟨γ₀, hγ⟩ := ⟨eΓ.symm _, eΓ.apply_symm_apply _⟩
      obtain ⟨hh, hι'⟩ := hι γ
      have he : e𝒢 ((g.ι γ * x)⁻¹ * x') = c.eG a₀ := by
        have : e𝒢 x' = e𝒢 (g.ι γ) * e𝒢 x * c.eG a₀ := Subtype.ext (by
          rw [Subgroup.coe_mul, Subgroup.coe_mul, hι', hx]
          show rationalToAdelicGL₂ γ₀ * _ * _ = rationalToAdelicGL₂ (eΓ γ).1 * _ * _
          rw [show (eΓ γ).1 = γ₀ from congrArg Subtype.val eγ])
        rw [map_mul, map_inv, map_mul, this]
        group
      refine ⟨γ, ?_, (hKm _ _ he).2 ha₀, (hKm _ (Δ⁻¹ * a₀ * Δ) ?_).2 hb⟩
      · apply eD.injective
        apply Subtype.ext
        rw [hmoeb, eγ]
        exact ((NegativeFrameRationalAction.frame_iff ⟨γ₀, hγ⟩ (eD ζ) (eD ζ')).1 hf).symm
      · rw [map_mul, map_mul, he, map_inv, hδe, map_mul, map_mul, map_inv]
    · rintro ⟨γ, hγ, hk, hk'⟩
      obtain ⟨k, hkd⟩ : ∃ k, k = (g.ι γ * x)⁻¹ * x' := ⟨_, rfl⟩
      rw [← hkd] at hk hk'
      obtain ⟨hh, hι'⟩ := hι γ
      obtain ⟨a₀, he⟩ : ∃ a₀, e𝒢 k = c.eG a₀ := ⟨c.eG.symm _, (c.eG.apply_symm_apply _).symm⟩
      have e2 : e𝒢 x' = e𝒢 (g.ι γ) * e𝒢 x * e𝒢 k := by
        rw [← map_mul, ← map_mul, hkd]
        group
      refine ⟨a₀, (hKm _ _ he).1 hk, ⟨(eΓ γ).1, (eΓ γ).2, (NegativeFrameRationalAction.frame_iff (eΓ γ) (eD ζ) (eD ζ')).2 ?_, ?_⟩,
        (hKm _ _ ?_).1 hk'⟩
      · rw [← hγ]
        exact hmoeb γ ζ
      · rw [e2, he, hι']
        rfl
      · rw [map_mul, map_mul, he, map_inv, hδe, map_mul, map_mul, map_inv]
  have hsrj : ∀ z : UniformisedCohomology.Pts (c₁ ≫ V.j ≫ V.f), ∃ (ζ : V.D) (x : g.𝒢), IsCorrespondencePointOfPair G Δ (UnitaryCusps.standardFrame (eD ζ).1) (e𝒢 x) z := by
    intro z
    obtain ⟨ζ, s', hs'⟩ := V.unif.srj (z.map c₂ hov)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective s'
    have h1 := hPt ζ x
    rw [show (V.u ζ (x : g.𝒢 ⧸ g.K n)) = _ from hs'] at h1
    obtain ⟨a₀, -, hq⟩ := ComplexBaseChangeCorrespondence.of_leg (G := G) ui us ue hU P (nS ζ) (z := z) h1
    refine ⟨ζ, x * e𝒢.symm (c.eG a₀), ?_⟩
    rw [map_mul, e𝒢.apply_symm_apply]
    exact hq
  refine ⟨f₁, e₁, f₂, e₂, hov, ?_⟩
  exact assemble (K := g.K n) g.ι δ' (fun _ _ => rfl) (V.j ≫ V.f) c₁ c₂ hov V.u V.unif
    (fun ζ x z => IsCorrespondencePointOfPair G Δ (UnitaryCusps.standardFrame (eD ζ).1) (e𝒢 x) z) (fun ζ x => ComplexBaseChangeCorrespondence.ex_U (G := G) ui us P _ (e𝒢 x) (nS ζ))
    (fun ζ x z q => Subtype.ext (ComplexBaseChangeCorrespondence.eq_X ui lc (nS ζ) (ComplexBaseChangeCorrespondence.legs P q).1 (hPt ζ x)))
    (fun ζ x z q => Subtype.ext (ComplexBaseChangeCorrespondence.eq_X ui lc (nS ζ) (ComplexBaseChangeCorrespondence.legs P q).2 (by
      have := hPt ζ (x * δ')
      rwa [map_mul, hδe] at this))) heq hsrj
    (fun ζ₀ x z₀ q => loc_Q G ob ui us uh hU P V.cell.some eD ζ₀ _ z₀ q)
end IwahoriModel
end
end
