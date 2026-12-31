import Gln.Reciprocity.RegularWeight.ModuliSpaces.ExtremeCell.OrdinaryLocus
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HomomorphismBaseChange
import Gln.Reciprocity.RegularWeight.ModuliSpaces.ParahoricCells.ChainExistence
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.Main
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
namespace InvertibleLocusCharts
variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ}
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
instance instIsAlgClosedKappaChain (c : AllPlacesAboveLSetting) : IsAlgClosed c.κ := c.tr.cl'
instance isLocalHom_residueMap_chain (c : AllPlacesAboveLSetting) : IsLocalHom c.sκ := inferInstanceAs (IsLocalHom ((residue c.𝒪).comp c.r))
theorem l_zero (c : AllPlacesAboveLSetting) : (c.L.l : c.κ) = 0 := by
  have h : ((c.L.l : ℕ) : c.κ) = c.sκ ((c.L.l : ℕ) : c.O₀) := (map_natCast c.sκ _).symm
  rw [h]
  show residue c.𝒪 (c.r _) = 0
  rw [residue_eq_zero_iff]
  exact map_nonunit c.r _ c.ov.1
def StepChartDatum (X : FlagLevelScheme c (sJ Jf)) (a : c.ι) (i j : ℕ) (w' : c.D.I) (x' : Sp c.κ ⟶ X.C) (p : Prop) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (σ : R →+* c.κ) (Z Y₀ Y₁ : AbelianSchemeWithAction c.D.O R c.D.g) (φ₀ : Hom Z.X Y₀.X) (φ₁ : Hom Z.X Y₁.X)
    (ρ : Hom Y₀.X Y₁.X) (β : c.D.O) (E : PlaceEmbeddings c.L R) (F₀ : Frm E Y₀) (F₁ : Frm E Y₁),
    c.L.IsUnitAtPlace w' β ∧ Hom.comp φ₁ (End.h (Z.i β)) = Hom.comp ρ φ₀ ∧ (σ (F₀.mat F₁ w' ρ).det ≠ 0 ↔ p) ∧
    ∃ (K : IsogenyChainsAtPoint X c.sκ x') (g : _) (g₀ : _) (g₁ : _), IsActionBaseChange σ Z (toAbelianSchemeWithAction K.u) g ∧ IsActionBaseChange σ Y₀ ((K.C a).y i).Y g₀ ∧
      IsActionBaseChange σ Y₁ ((K.C a).y j).Y g₁ ∧ Hom.m ((K.C a).y i).f ≫ g₀ = g ≫ Hom.m φ₀ ∧
      Hom.m ((K.C a).y j).f ≫ g₁ = g ≫ Hom.m φ₁
theorem exists_step_map_det_of_chart (hD : DK) {X : FlagLevelScheme c (sJ Jf)} {a : c.ι} {i j : ℕ} {w' : c.D.I} {x' : Sp c.κ ⟶ X.C} {p : Prop}
    (h : StepChartDatum X a i j w' x' p) : ∃ (K : IsogenyChainsAtPoint X c.sκ x') (β : c.D.O) (ρ' : Hom ((K.C a).y i).Y.X ((K.C a).y j).Y.X)
      (E' : PlaceEmbeddings c.L c.κ) (δ : c.κ), c.L.IsUnitAtPlace w' β ∧
      Hom.comp ((K.C a).y j).f (End.h ((toAbelianSchemeWithAction K.u).i β)) = Hom.comp ρ' ((K.C a).y i).f ∧ IsDifferentialDetAt E' w' ρ' δ ∧
      (δ ≠ 0 ↔ p) := by
  obtain ⟨R, _, σ, Z, Y₀, Y₁, φ₀, φ₁, ρ, β, E, F₀, F₁, hβ, hρ, hp, K, g, g₀, g₁, hZ, h0, h1, e0, e1⟩ := h
  obtain ⟨ρ', e⟩ := DivisibilityAtPlaceDescent.exists_baseChange_hom h0.bc h1.bc ρ
  obtain ⟨F', G', hFG⟩ := (hD.frCalc _ _ c.L c.D.g R E w').2.2 c.κ σ Y₀ Y₁ _ _ g₀ g₁ h0 h1 F₀ F₁
  refine ⟨K, β, ρ', E.map σ, σ (F₀.mat F₁ w' ρ).det, hβ, ?_, ⟨F', G', ?_⟩, hp⟩
  · refine DivisibilityAtPlaceDescent.baseChange_hom_unique h1.bc (DivisibilityAtPlaceDescent.baseChange_hom_comp (hZ.lin β) e1) ?_
    rw [hρ]
    exact DivisibilityAtPlaceDescent.baseChange_hom_comp e0 e
  · rw [hFG ρ ρ' e w', RingHom.map_det, RingHom.mapMatrix_apply]
theorem StepChartDatum.congr {X : FlagLevelScheme c (sJ Jf)} {a : c.ι} {i j : ℕ} {w' : c.D.I} {x' : Sp c.κ ⟶ X.C} {p q : Prop}
    (h : StepChartDatum X a i j w' x' p) (e : p ↔ q) : StepChartDatum X a i j w' x' q := by
  obtain ⟨R, _, σ, Z, Y₀, Y₁, φ₀, φ₁, ρ, β, E, F₀, F₁, hβ, hρ, hp, rest⟩ := h
  exact ⟨R, _, σ, Z, Y₀, Y₁, φ₀, φ₁, ρ, β, E, F₀, F₁, hβ, hρ, hp.trans e, rest⟩

theorem pt_lift {C : SmallScheme₄} {U : C.Opens} (hU : IsAffineOpen U) (x' : Sp c.κ ⟶ C)
    (hx : x' (closedPoint c.κ) ∈ U) : ∃ σ : Γ(C, U) →+* c.κ, x' = spm σ ≫ hU.fromSpec := by
  have H : Set.range x' ⊆ Set.range hU.fromSpec := by
    rw [IsAffineOpen.range_fromSpec]
    rintro _ ⟨q, rfl⟩
    rwa [show q = closedPoint c.κ from Subsingleton.elim _ _]
  refine ⟨(Spec.preimage (IsOpenImmersion.lift hU.fromSpec x' H)).hom,
    (IsOpenImmersion.lift_fac hU.fromSpec x' H).symm.trans ?_⟩
  congr 1
  exact (Spec.map_preimage _).symm

theorem mem_basicOpen_iff_ne_zero {C : SmallScheme₄} {U : C.Opens} (hU : IsAffineOpen U) (σ : Γ(C, U) →+* c.κ) (g : Γ(C, U)) :
    (spm σ ≫ hU.fromSpec) (closedPoint c.κ) ∈ C.basicOpen g ↔ σ g ≠ 0 := by
  change (spm σ) (closedPoint c.κ) ∈ hU.fromSpec ⁻¹ᵁ C.basicOpen g ↔ _
  rw [hU.fromSpec_preimage_basicOpen]
  change g ∉ Ideal.comap σ (closedPoint c.κ).asIdeal ↔ _
  rw [Ideal.mem_comap]
  change σ g ∉ maximalIdeal c.κ ↔ _
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not]

end InvertibleLocusCharts
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
namespace InvertibleLocusCharts
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ}

theorem specMap_injective_ringHom {A B : Type} [CommRing A] [CommRing B] {s s' : A →+* B} (e : spm s = spm s') : s = s' :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective e)

theorem sk_eq {X : FlagLevelScheme c (sJ Jf)} {V : X.C.Opens} {hV : IsAffineOpen V} (K : UniversalIsogenyChart X V hV) (σ : Γ(X.C, V) →+* c.κ)
    (hx : (spm σ ≫ hV.fromSpec) ≫ X.toXL₀.f = spm c.sκ) : σ.comp K.s = c.sκ := by
  apply specMap_injective_ringHom
  rw [AbS.specMap_comp₂₈, ← hx, Category.assoc, K.ov]

theorem chain_source_baseChange (hK : ModuliProblemHypotheses) {X : FlagLevelScheme c (sJ Jf)} {V : X.C.Opens} {hV : IsAffineOpen V} (K : UniversalIsogenyChart X V hV)
    (σ : Γ(X.C, V) →+* c.κ) (hx : (spm σ ≫ hV.fromSpec) ≫ X.toXL₀.f = spm c.sκ)
    (K' : IsogenyChainsAtPoint X c.sκ (spm σ ≫ hV.fromSpec)) : ∃ g, IsBaseChangeUpToLocallyTrivial σ K.u K'.u g := by
  apply ((hK.objAt c.cx).2.2.1 _ _ K.s σ _ K.u K'.u K.hu).1
  rw [sk_eq K σ hx]
  have h := K'.hu
  rwa [Category.assoc] at h

theorem vertex_baseChange_of_chart (hK : ModuliProblemHypotheses) {X : FlagLevelScheme c (sJ Jf)} {V : X.C.Opens} {hV : IsAffineOpen V} (K : UniversalIsogenyChart X V hV)
    (σ : Γ(X.C, V) →+* c.κ) (hx : (spm σ ≫ hV.fromSpec) ≫ X.toXL₀.f = spm c.sκ)
    (K' : IsogenyChainsAtPoint X c.sκ (spm σ ≫ hV.fromSpec)) {g : K'.u.X.A ⟶ K.u.X.A} (hg : IsBaseChangeUpToLocallyTrivial σ K.u K'.u g)
    (x : c.ι × ℕ) (hx' : x ∈ sJ Jf) : ∃ g₁, IsActionBaseChange σ (toAbelianSchemeWithAction (K.v x hx')) ((K'.C x.1).y x.2).Y g₁ ∧
      Hom.m ((K'.C x.1).y x.2).f ≫ g₁ = g ≫ Hom.m (K.φ x hx') := by
  have := K.noe
  have oa := hK.objAt
  obtain ⟨u', φ', h, R', hy⟩ := K'.rep x hx'
  have R := K.rep x hx'
  have e1 := (c.SubgroupSchemeAtPlace x.1 x.2).at₁ R
  have e2 := (c.SubgroupSchemeAtPlace x.1 x.2).at₁ R'
  obtain ⟨g₁, ng⟩ := ((oa c.cx).2.2.1 _ _ K.s σ _ _ u' e1).1 (by
    rw [sk_eq K σ hx]; simpa only [Category.assoc] using e2)
  obtain ⟨φ'', e⟩ := DivisibilityAtPlaceDescent.exists_baseChange_hom hg.1 ng.1 (K.φ x hx')
  have R'' := (c.SubgroupSchemeAtPlace x.1 x.2).bc σ K'.u u' φ'' g g₁ R hg ng e
  rw [sk_eq K σ hx] at R''
  have : φ'' = φ' := ((c.SubgroupSchemeAtPlace x.1 x.2).eq_iff R'' R').1 (by simp only [Category.assoc])
  subst this
  rw [hy]
  exact ⟨g₁, ⟨ng.1, ng.2.1⟩, e⟩

theorem dividesAtPlace_refl (hK : ModuliProblemHypotheses) (w : c.D.I) {X Y : AbelianSchemeWithAction c.D.O c.κ c.D.g} (f : Hom X.X Y.X) : c.L.DividesAtPlace w f f :=
  ⟨1, Hom.id _, ((hK.basicHypotheses.dv _ _ c.L c.D.g c.κ).1 w).1, by
    rw [map_one]; exact (Hom.comp_id _).trans (Hom.id_comp _).symm⟩

def setTopVertex (hK : ModuliProblemHypotheses) {u : NaiveModuliObject c.i c.κ} {w : c.D.I} {J : Finset ℕ} (C : IsogenyChainAtPlace c.L w c.i.t (toAbelianSchemeWithAction u) (pcl u) J) :
    IsogenyChainAtPlace c.L w c.i.t (toAbelianSchemeWithAction u) (pcl u) J where
  y := Function.update C.y (2 * Rank.r) (KernelDivisibilityAtPoints.topVertexMul u C.pol)
  pol := C.pol
  hgt := C.hgt
  bot := C.bot
  top := C.top
  typ := fun a ha => by
    by_cases h : a = 2 * Rank.r
    · subst h; rw [Function.update_self]; exact ⟨le_rfl, KernelDivisibilityAtPoints.typ_topVertexMul hK w u C.pol⟩
    · rw [Function.update_of_ne h]; exact C.typ a ha
  dv := fun a ha b hb hab => by
    by_cases h2 : b = 2 * Rank.r
    · subst h2
      rw [Function.update_self]
      by_cases h1 : a = 2 * Rank.r
      · rw [h1, Function.update_self]; exact dividesAtPlace_refl hK _ _
      · rw [Function.update_of_ne h1]; exact (C.typ a ha).2.dv
    · have h1 : a ≠ 2 * Rank.r := fun e => h2 (le_antisymm (C.typ b hb).1 (e ▸ hab))
      rw [Function.update_of_ne h2, Function.update_of_ne h1]; exact C.dv a ha b hb hab

def setTop (hK : ModuliProblemHypotheses) {X : FlagLevelScheme c (sJ Jf)} {x : Sp c.κ ⟶ X.C} (K : IsogenyChainsAtPoint X c.sκ x) (a : c.ι) : IsogenyChainsAtPoint X c.sκ x where
  u := K.u
  hu := K.hu
  C := Function.update K.C a (setTopVertex hK (K.C a))
  rep := fun x hx => by
    obtain ⟨u', φ, h, R, hy⟩ := K.rep x hx
    refine ⟨u', φ, h, R, ?_⟩
    by_cases ha : x.1 = a
    · subst ha
      rw [Function.update_self]
      show Function.update (K.C x.1).y (2 * Rank.r) _ x.2 = _
      rw [Function.update_of_ne (Nat.ne_of_lt hx.2.1)]; exact hy
    · rw [Function.update_of_ne ha]; exact hy
  fr := fun E hE => ⟨(K.fr E hE).1, fun a' b hb => by
    by_cases ha : a' = a
    · subst ha
      rw [Function.update_self]
      by_cases h2 : b = 2 * Rank.r
      · subst h2
        show Nonempty (Frm _ (Function.update (K.C a').y (2 * Rank.r) _ (2 * Rank.r)).Y)
        rw [Function.update_self]; exact (K.fr E hE).1
      · show Nonempty (Frm _ (Function.update (K.C a').y (2 * Rank.r) _ b).Y)
        rw [Function.update_of_ne h2]; exact (K.fr E hE).2 a' b hb
    · rw [Function.update_of_ne ha]; exact (K.fr E hE).2 a' b hb⟩

theorem setTop_top (hK : ModuliProblemHypotheses) {X : FlagLevelScheme c (sJ Jf)} {x : Sp c.κ ⟶ X.C} (K : IsogenyChainsAtPoint X c.sκ x) (a : c.ι) :
    ((setTop hK K a).C a).y (2 * Rank.r) = KernelDivisibilityAtPoints.topVertexMul K.u (K.C a).pol := by
  show (Function.update K.C a (setTopVertex hK (K.C a)) a).y (2 * Rank.r) = _
  rw [Function.update_self]
  show Function.update (K.C a).y (2 * Rank.r) _ (2 * Rank.r) = _
  rw [Function.update_self]

def AlgebraicChart (X : FlagLevelScheme c (sJ Jf)) (a : c.ι) (i j : ℕ) (w' : c.D.I) : Prop :=
  ∀ p : X.C, ∃ (V : X.C.Opens) (hV : IsAffineOpen V) (δ : Γ(X.C, V)), p ∈ V ∧
    ∀ σ : Γ(X.C, V) →+* c.κ, (spm σ ≫ hV.fromSpec) ≫ X.toXL₀.f = spm c.sκ →
      StepChartDatum X a i j w' (spm σ ≫ hV.fromSpec) (σ δ ≠ 0)

theorem chart_of (X : FlagLevelScheme c (sJ Jf)) {a : c.ι} {i j : ℕ} {w' : c.D.I} (H : AlgebraicChart X a i j w') (x : Sp c.κ ⟶ X.C) :
    ∃ (U : X.C.Opens) (s : Γ(X.C, U)), x (closedPoint c.κ) ∈ U ∧ ∀ x' : Sp c.κ ⟶ X.C, x' ≫ X.toXL₀.f = spm c.sκ →
      x' (closedPoint c.κ) ∈ U → StepChartDatum X a i j w' x' (x' (closedPoint c.κ) ∈ X.C.basicOpen s) := by
  obtain ⟨V, hV, δ, hx, H'⟩ := H (x (closedPoint c.κ))
  refine ⟨V, δ, hx, fun x' hx' hU' => ?_⟩
  obtain ⟨σ, rfl⟩ := pt_lift hV x' hU'
  exact (H' σ hx').congr (mem_basicOpen_iff_ne_zero hV σ δ).symm

theorem vertex_polarised_isogenyAtPlace (hK : ModuliProblemHypotheses) {X : FlagLevelScheme c (sJ Jf)} {V : X.C.Opens} {hV : IsAffineOpen V} (K : UniversalIsogenyChart X V hV) {x : c.ι × ℕ}
    (hx : x ∈ sJ Jf) : ∃ _ : IsPol (toAbelianSchemeWithAction (K.v x hx)) (pcl (K.v x hx)) c.i.t,
      c.L.AtW (c.w x.1) 1 (X := toAbelianSchemeWithAction K.u) (Y := toAbelianSchemeWithAction (K.v x hx)) (pcl K.u) (pcl (K.v x hx)) (K.φ x hx) ∧
      c.L.DividesAtPlace (c.L.c (c.w x.1)) (X := toAbelianSchemeWithAction K.u) (Y₁ := toAbelianSchemeWithAction K.u) (Y₂ := toAbelianSchemeWithAction (K.v x hx)) (c.L.mul (toAbelianSchemeWithAction K.u) 1) (K.φ x hx) := by
  have := K.noe
  have R := K.rep x hx
  have A := (c.SubgroupSchemeAtPlace x.1 x.2).atPlace₃ R
  exact ⟨((hK.objAt c.cx).2.2.2.1 _ K.s _ _ ((c.SubgroupSchemeAtPlace x.1 x.2).at₁ R)).2.2, A.1, A.2.2⟩

theorem pol_u (hK : ModuliProblemHypotheses) {X : FlagLevelScheme c (sJ Jf)} {V : X.C.Opens} {hV : IsAffineOpen V} (K : UniversalIsogenyChart X V hV) :
    IsPol (toAbelianSchemeWithAction K.u) (pcl K.u) c.i.t := by
  have := K.noe
  exact ((hK.objAt c.cx).2.2.2.1 _ K.s _ K.u K.hu).2.2

end InvertibleLocusCharts
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
namespace InvertibleLocusCharts
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel IwahoriModel.SG IwahoriModel.IsogenyCorrespondence IwahoriModel.IsogenyCorrespondence.HeckeCorrLegLiftUnique
variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ}

theorem dividesAtPlace_trans (hK : ModuliProblemHypotheses) (w : c.D.I) {X Y₁ Y₂ Y₃ : AbelianSchemeWithAction c.D.O c.κ c.D.g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X}
    {f₃ : Hom X.X Y₃.X} (h₁ : c.L.DividesAtPlace w f₁ f₂) (h₂ : c.L.DividesAtPlace w f₂ f₃) : c.L.DividesAtPlace w f₁ f₃ := by
  obtain ⟨b₁, ρ₁, u₁, e₁⟩ := h₁
  obtain ⟨b₂, ρ₂, u₂, e₂⟩ := h₂
  refine ⟨b₂ * b₁, Hom.comp ρ₂ ρ₁, ((hK.basicHypotheses.dv _ _ c.L c.D.g c.κ).1 w).2.2.1 _ _ u₂ u₁, ?_⟩
  calc Hom.comp f₃ (End.h (X.i (b₂ * b₁))) = Hom.comp (Hom.comp f₃ (End.h (X.i b₂))) (End.h (X.i b₁)) := by
        rw [map_mul, Hom.comp_assoc]; rfl
    _ = Hom.comp ρ₂ (Hom.comp f₂ (End.h (X.i b₁))) := by rw [e₂, Hom.comp_assoc]
    _ = Hom.comp (Hom.comp ρ₂ ρ₁) f₁ := by rw [e₁, Hom.comp_assoc]

theorem dvdAt_of_trivial_kernel (hK : ModuliProblemHypotheses) {u : NaiveModuliObject c.i c.κ} {w : c.D.I} {Y Y' : AbelianSchemeWithAction c.D.O c.κ c.D.g} {cY : _root_.UnitaryShimuraModels.Cl.Pic Y.X.A}
    {f : Hom (toAbelianSchemeWithAction u).X Y.X} (A : c.L.IsIsogenyOfHeckeType w (2 * Rank.r - 0) (pcl u) cY f) (f' : Hom (toAbelianSchemeWithAction u).X Y'.X) :
    c.L.DividesAtPlace w f f' := by
  have hq := isLinearQuasiInvertible_of_atW hK.basicHypotheses A.toAtW
  have d0 : c.L.HasKernelDegreeAtPlace w f 0 := by simpa using A.dg
  have D0 := ((hK.basicHypotheses.dg _ _ c.L c.D.g c.κ w (toAbelianSchemeWithAction u) Y Y f hq).2.2.2.2.1).1 d0
  exact dividesAtPlace_trans hK w D0 ⟨1, f', ((hK.basicHypotheses.dv _ _ c.L c.D.g c.κ).1 w).1, by
    rw [map_one]; exact (Hom.comp_id _).trans (Hom.comp_id _).symm⟩

def setBottomVertex (hK : ModuliProblemHypotheses) {u : NaiveModuliObject c.i c.κ} {w : c.D.I} {J : Finset ℕ} (C : IsogenyChainAtPlace c.L w c.i.t (toAbelianSchemeWithAction u) (pcl u) J)
    (t : Tgt (toAbelianSchemeWithAction u) c.i.t) (ht : c.L.IsIsogenyOfHeckeType w (2 * Rank.r - 0) (pcl u) t.c t.f) :
    IsogenyChainAtPlace c.L w c.i.t (toAbelianSchemeWithAction u) (pcl u) J where
  y := Function.update C.y 0 t
  pol := C.pol
  hgt := C.hgt
  bot := C.bot
  top := C.top
  typ := fun a ha => by
    by_cases h : a = 0
    · subst h; rw [Function.update_self]; exact ⟨Nat.zero_le _, ht⟩
    · rw [Function.update_of_ne h]; exact C.typ a ha
  dv := fun a ha b hb hab => by
    by_cases h1 : a = 0
    · subst h1; rw [Function.update_self]; exact dvdAt_of_trivial_kernel hK ht _
    · have h2 : b ≠ 0 := by omega
      rw [Function.update_of_ne h2, Function.update_of_ne h1]; exact C.dv a ha b hb hab

def setBot (hK : ModuliProblemHypotheses) {X : FlagLevelScheme c (sJ Jf)} {x : Sp c.κ ⟶ X.C} (K : IsogenyChainsAtPoint X c.sκ x) (a : c.ι) (t : Tgt (toAbelianSchemeWithAction K.u) c.i.t)
    (ht : c.L.IsIsogenyOfHeckeType (c.w a) (2 * Rank.r - 0) (pcl K.u) t.c t.f)
    (hF : ∀ E : PlaceEmbeddings c.L c.O₀, (∀ j, E.χ j = c.s₀.comp (c.D.τ j)) → Nonempty (Frm (E.map c.sκ) t.Y)) :
    IsogenyChainsAtPoint X c.sκ x where
  u := K.u
  hu := K.hu
  C := Function.update K.C a (setBottomVertex hK (K.C a) t ht)
  rep := fun x hx => by
    obtain ⟨u', φ, h, R, hy⟩ := K.rep x hx
    refine ⟨u', φ, h, R, ?_⟩
    by_cases ha : x.1 = a
    · subst ha
      rw [Function.update_self]
      show Function.update (K.C x.1).y 0 _ x.2 = _
      rw [Function.update_of_ne (Nat.one_le_iff_ne_zero.1 hx.1)]; exact hy
    · rw [Function.update_of_ne ha]; exact hy
  fr := fun E hE => ⟨(K.fr E hE).1, fun a' b hb => by
    by_cases ha : a' = a
    · subst ha
      rw [Function.update_self]
      by_cases h2 : b = 0
      · subst h2
        show Nonempty (Frm _ (Function.update (K.C a').y 0 _ 0).Y)
        rw [Function.update_self]; exact hF E hE
      · show Nonempty (Frm _ (Function.update (K.C a').y 0 _ b).Y)
        rw [Function.update_of_ne h2]; exact (K.fr E hE).2 a' b hb
    · rw [Function.update_of_ne ha]; exact (K.fr E hE).2 a' b hb⟩

theorem setBot_bot (hK : ModuliProblemHypotheses) {X : FlagLevelScheme c (sJ Jf)} {x : Sp c.κ ⟶ X.C} (K : IsogenyChainsAtPoint X c.sκ x) (a : c.ι)
    (t : Tgt (toAbelianSchemeWithAction K.u) c.i.t) (ht) (hF) : ((setBot hK K a t ht hF).C a).y 0 = t := by
  show (Function.update K.C a (setBottomVertex hK (K.C a) t ht) a).y 0 = _
  rw [Function.update_self]
  exact Function.update_self (f := (K.C a).y) 0 t

theorem dvdAt_vertex_zero_one (hK : ModuliProblemHypotheses) (hD : DK) (X : FlagLevelScheme c (sJ Jf)) {T : Type} [CommRing T] [IsNoetherianRing T] (s : c.O₀ →+* T)
    (z : Sp T ⟶ X.C) (hz : z ≫ X.toXL₀.f = spm s) (u : NaiveModuliObject c.i T) (hu : c.cx.IsObjectAtPoint s (z ≫ X.π) u) (a : c.ι)
    (h1 : (a, 1) ∈ sJ Jf) (z0 : Sp T ⟶ (c.SubgroupSchemeAtPlace a 0).C) (hz0 : z0 ≫ (c.SubgroupSchemeAtPlace a 0).c₂ = z ≫ X.π) (u0 u1 : NaiveModuliObject c.i T)
    (φ0 : Hom u.X u0.X) (φ1 : Hom u.X u1.X) (R0 : (c.SubgroupSchemeAtPlace a 0).Rep s z0 u u0 φ0)
    (R1 : (c.SubgroupSchemeAtPlace a 1).Rep s (z ≫ X.pr (a, 1) h1) u u1 φ1) :
    c.L.DividesAtPlace (c.w a) (X := toAbelianSchemeWithAction u) (Y₁ := toAbelianSchemeWithAction u0) (Y₂ := toAbelianSchemeWithAction u1) φ0 φ1 := by
  obtain ⟨q0, f0, hf0⟩ := KernelDivisibilityAtPoints.quasiInvertible_of_rep (c.SubgroupSchemeAtPlace a 0) R0
  have l1 := (KernelDivisibilityAtPoints.quasiInvertible_of_rep (c.SubgroupSchemeAtPlace a 1) R1).1.1
  refine KernelDivisibilityAtPoints.dv_of_kills_cutSq c.L hK.basicHypotheses.dv (c.w a) q0 l1 ?_
  obtain ⟨J, hJ⟩ := (hK.killingLocusClosed T c.D.g u.X u0.X u1.X φ0 (KernelDivisibilityAtPoints.cutSq c.L (c.w a) (X := toAbelianSchemeWithAction u) φ1)).1
    (_root_.UnitaryShimuraModels.isogOf_holds _ _ _ _ _ f0 _ (pow_pos c.L.prime.pos _) hf0).1
  have hJ0 : J = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Ideal.mem_bot]
    refine eq_zero_of_localization x fun P hP => ?_
    have := hP.isPrime
    let σ : T →+* Localization.AtPrime P := algebraMap T _
    have oa := hK.objAt
    have hz' : (spm σ ≫ z) ≫ X.toXL₀.f = spm (σ.comp s) := by
      rw [Category.assoc, hz, ← AbS.specMap_comp₂₈]
    obtain ⟨v, hv⟩ := (oa c.cx).1 _ (σ.comp s) ((spm σ ≫ z) ≫ X.π) (by rw [Category.assoc]; exact hz')
    obtain ⟨e, ne⟩ := ((oa c.cx).2.2.1 _ _ s σ _ u v hu).1 (by simpa only [Category.assoc] using hv)
    obtain ⟨v₁, ψ₁, e₁, R₁, n₁, c₁⟩ := KernelDivisibilityAtPoints.exists_rep_vertex_baseChange hK σ (c.SubgroupSchemeAtPlace a 0) R0 ne
    obtain ⟨v₂, ψ₂, e₂, R₂, n₂, c₂⟩ := KernelDivisibilityAtPoints.exists_rep_vertex_baseChange hK σ (c.SubgroupSchemeAtPlace a 1) R1 ne
    have A := ((c.SubgroupSchemeAtPlace a 0).typ R₁).1
    have hq := isLinearQuasiInvertible_of_atW hK.basicHypotheses A.toAtW
    have d0 : c.L.HasKernelDegreeAtPlace (c.w a) (X := toAbelianSchemeWithAction v) ψ₁ 0 := by simpa using A.dg
    have D0 := ((hK.basicHypotheses.dg _ _ c.L c.D.g _ (c.w a) (toAbelianSchemeWithAction v) (toAbelianSchemeWithAction v₁) (toAbelianSchemeWithAction v₁) ψ₁ hq).2.2.2.2.1).1 d0
    have D : c.L.DividesAtPlace (c.w a) (X := toAbelianSchemeWithAction v) (Y₁ := toAbelianSchemeWithAction v₁) (Y₂ := toAbelianSchemeWithAction v₂) ψ₁ ψ₂ :=
      KernelDivisibilityAtPoints.dvdAt_trans₂ hK _ D0 (KernelDivisibilityAtPoints.id_dvdAt hK _ _)
    obtain ⟨q₁', g', hg'⟩ := KernelDivisibilityAtPoints.quasiInvertible_of_rep (c.SubgroupSchemeAtPlace a 0) R₁
    have K1 := KernelDivisibilityAtPoints.kills_cutSq_of_dvdAt c.L hK.basicHypotheses.dv (c.w a) q₁' (KernelDivisibilityAtPoints.quasiInvertible_of_rep (c.SubgroupSchemeAtPlace a 1) R₂).1.1 hg' D
    have c₃ : Hom.m (KernelDivisibilityAtPoints.cutSq c.L (c.w a) (X := toAbelianSchemeWithAction v) ψ₂) ≫ e₂ =
        e ≫ Hom.m (KernelDivisibilityAtPoints.cutSq c.L (c.w a) (X := toAbelianSchemeWithAction u) φ1) := by
      change (Hom.m (End.h (v.ι _)) ≫ Hom.m ψ₂) ≫ e₂ = e ≫ Hom.m (End.h (u.ι _)) ≫ Hom.m φ1
      rw [Category.assoc, c₂, ← Category.assoc, ne.2.1, Category.assoc]
    exact (hJ _ σ v.X v₁.X v₂.X e e₁ e₂ ψ₁ _ ne.1 n₁.1 n₂.1 c₁ c₃).1 K1 hx
  refine (hJ _ (RingHom.id _) _ _ _ (𝟙 _) (𝟙 _) (𝟙 _) _ _ (_root_.UnitaryShimuraModels.Hf.isBaseChange_refl _) (_root_.UnitaryShimuraModels.Hf.isBaseChange_refl _)
    (_root_.UnitaryShimuraModels.Hf.isBaseChange_refl _) (by simp) (by simp)).2 ?_
  rw [hJ0]
  exact bot_le

theorem bot_chart (hK : ModuliProblemHypotheses) (hD : DK) (hXE : LevelChartExists) (X : FlagLevelScheme c (sJ Jf)) (a : c.ι) (h1 : (a, 1) ∈ sJ Jf)
    (p : X.C) : ∃ (V : X.C.Opens) (hV : IsAffineOpen V) (K : UniversalIsogenyChart X V hV) (z0 : Sp Γ(X.C, V) ⟶ (c.SubgroupSchemeAtPlace a 0).C)
      (u0 : NaiveModuliObject c.i Γ(X.C, V)) (φ0 : Hom K.u.X u0.X), p ∈ V ∧ z0 ≫ (c.SubgroupSchemeAtPlace a 0).c₂ = hV.fromSpec ≫ X.π ∧
      (c.SubgroupSchemeAtPlace a 0).Rep K.s z0 K.u u0 φ0 ∧ Nonempty (Frm (K.E.map K.s) (toAbelianSchemeWithAction u0)) ∧
      c.L.DividesAtPlace (c.w a) (X := toAbelianSchemeWithAction K.u) (Y₁ := toAbelianSchemeWithAction u0) (Y₂ := toAbelianSchemeWithAction (K.v _ h1)) φ0 (K.φ _ h1) := by
  have oa := hK.objAt c.cx
  have := KernelDivisibilityAtPoints.iso_two hK a (c.SubgroupSchemeAtPlace a 0) (Nat.sub_zero _)
  have v0 : ∀ (V : X.C.Opens) (hV : IsAffineOpen V) (K : UniversalIsogenyChart X V hV), ∃ u0 : NaiveModuliObject c.i Γ(X.C, V),
      c.cx.IsObjectAtPoint K.s ((hV.fromSpec ≫ X.π ≫ inv (c.SubgroupSchemeAtPlace a 0).c₂) ≫ (c.SubgroupSchemeAtPlace a 0).c₁) u0 := fun V hV K => by
    refine (oa.1 _ K.s _ ?_)
    rw [Category.assoc, (c.SubgroupSchemeAtPlace a 0).ov, Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc]
    have := oa.2.1 _ K.s _ K.u K.hu
    rwa [Category.assoc] at this
  obtain ⟨V₁, hV₁, hp₁, -, ⟨K₁⟩⟩ := hXE c Jf X p ⊤ (show p ∈ (⊤ : X.C.Opens) from trivial)
  have := K₁.noe
  obtain ⟨u₁, hu₁⟩ := v0 V₁ hV₁ K₁
  obtain ⟨E, hE, hF⟩ := hD.frEx c.k c.D c.L c.O₀ c.s₀ c.ov c.ok.2.2
  obtain ⟨f, hf, H⟩ := hF _ K₁.s (toAbelianSchemeWithAction u₁) (hV₁.primeIdealOf ⟨p, hp₁⟩) (oa.2.2.2.1 _ K₁.s _ u₁ hu₁).1
  have hpf : p ∈ X.C.basicOpen f := by
    have e := hV₁.fromSpec_primeIdealOf ⟨p, hp₁⟩
    have h1' : hV₁.primeIdealOf ⟨p, hp₁⟩ ∈ hV₁.fromSpec ⁻¹ᵁ X.C.basicOpen f := by
      rw [hV₁.fromSpec_preimage_basicOpen]; exact hf
    change hV₁.fromSpec (hV₁.primeIdealOf ⟨p, hp₁⟩) ∈ X.C.basicOpen f at h1'
    rwa [e] at h1'
  obtain ⟨V, hV, hp, hle, ⟨K⟩⟩ := hXE c Jf X p _ hpf
  have := K.noe
  obtain ⟨u0, hu0⟩ := v0 V hV K
  have hz0 : (hV.fromSpec ≫ X.π ≫ inv (c.SubgroupSchemeAtPlace a 0).c₂) ≫ (c.SubgroupSchemeAtPlace a 0).c₂ = hV.fromSpec ≫ X.π := by simp
  obtain ⟨φ0, R0⟩ := (c.SubgroupSchemeAtPlace a 0).ex K.s _ K.u u0 (by rw [hz0]; exact K.hu) hu0
  have hVV : V ≤ V₁ := hle.trans (X.C.basicOpen_le f)
  let τ := (X.C.presheaf.map (homOfLE hVV).op).hom
  have hτ : spm τ ≫ hV₁.fromSpec = hV.fromSpec := IsAffineOpen.map_fromSpec hV₁ hV (homOfLE hVV).op
  have hs : τ.comp K₁.s = K.s := by
    apply specMap_injective_ringHom
    rw [AbS.specMap_comp₂₈, ← K.ov, ← K₁.ov, ← Category.assoc, hτ]
  obtain ⟨g, ng⟩ := (oa.2.2.1 _ _ K₁.s τ _ u₁ u0 hu₁).1 (by
    rw [hs]; simpa only [← Category.assoc, hτ] using hu0)
  have hu : IsUnit (τ f) := by
    have h2 : IsUnit ((X.C.presheaf.map (homOfLE (X.C.basicOpen_le f)).op).hom f) :=
      X.C.toRingedSpace.isUnit_res_basicOpen f
    have h3 := h2.map (X.C.presheaf.map (homOfLE hle).op).hom
    rwa [← CommRingCat.comp_apply, ← Functor.map_comp] at h3
  have hfr := H _ τ (toAbelianSchemeWithAction u0) g hu ⟨ng.1, ng.2.1⟩
  rw [hs] at hfr
  have eE : E = K.E := by
    cases E; cases K; congr; funext j; exact (hE j).trans (by simp_all)
  subst eE
  exact ⟨V, hV, K, _, u0, φ0, hp, hz0, R0, hfr,
    dvdAt_vertex_zero_one hK hD X K.s hV.fromSpec K.ov K.u K.hu a h1 _ hz0 u0 (K.v _ h1) φ0 (K.φ _ h1) R0 (K.rep _ h1)⟩

theorem bottomVertex_baseChange (hK : ModuliProblemHypotheses) (hD : DK) {X : FlagLevelScheme c (sJ Jf)} {V : X.C.Opens} {hV : IsAffineOpen V} (K : UniversalIsogenyChart X V hV)
    (σ : Γ(X.C, V) →+* c.κ) (hx : (spm σ ≫ hV.fromSpec) ≫ X.toXL₀.f = spm c.sκ)
    (K' : IsogenyChainsAtPoint X c.sκ (spm σ ≫ hV.fromSpec)) {g : K'.u.X.A ⟶ K.u.X.A} (ng : IsBaseChangeUpToLocallyTrivial σ K.u K'.u g) (a : c.ι)
    {z0 : Sp Γ(X.C, V) ⟶ (c.SubgroupSchemeAtPlace a 0).C} {u0 : NaiveModuliObject c.i Γ(X.C, V)} {φ0 : Hom K.u.X u0.X}
    (R0 : (c.SubgroupSchemeAtPlace a 0).Rep K.s z0 K.u u0 φ0) : ∃ (t : Tgt (toAbelianSchemeWithAction K'.u) c.i.t) (ht : _) (hF : _) (g₀ : _),
      IsActionBaseChange σ (toAbelianSchemeWithAction u0) ((setBot hK K' a t ht hF).C a |>.y 0).Y g₀ ∧
      Hom.m (((setBot hK K' a t ht hF).C a).y 0).f ≫ g₀ = g ≫ Hom.m φ0 := by
  have := K.noe
  obtain ⟨u0', φ0', ea, R', nea, sq⟩ := KernelDivisibilityAtPoints.exists_rep_vertex_baseChange hK σ (c.SubgroupSchemeAtPlace a 0) R0 ng
  rw [sk_eq K σ hx] at R'
  have ht := ((c.SubgroupSchemeAtPlace a 0).typ R').1
  have pu0 := ((hK.objAt c.cx).2.2.2.1 _ c.sκ _ u0' ((c.SubgroupSchemeAtPlace a 0).at₁ R')).2.2
  refine ⟨⟨toAbelianSchemeWithAction u0', pcl u0', pu0, φ0'⟩, ht, fun E hE => KernelDivisibilityAtPoints.frm_of hK hD E hE c.sκ ((c.SubgroupSchemeAtPlace a 0).at₁ R'), ?_⟩
  rw [setBot_bot]
  exact ⟨ea, ⟨nea.1, nea.2.1⟩, sq⟩

theorem algebraicChart_etale_bot (hK : ModuliProblemHypotheses) (hD : DK) (hXE : LevelChartExists) (hC : IsogenyChainsExist) (X : FlagLevelScheme c (sJ Jf)) (hJ : OkJ Jf) (a : c.ι)
    (h1 : (a, 1) ∈ sJ Jf) : AlgebraicChart X a 0 1 (c.w a) := by
  intro p
  obtain ⟨V, hV, K, z0, u0, φ0, hp, -, R0, ⟨F0⟩, hdv⟩ := bot_chart hK hD hXE X a h1 p
  have := K.noe
  obtain ⟨β, ρ, hβ, hρ⟩ := hdv
  refine ⟨V, hV, (F0.mat (K.G _ h1) (c.w a) ρ).det, hp, fun σ hx => ?_⟩
  obtain ⟨K'⟩ := (hC c Jf X c.κ c.sκ hJ).1 _ hx
  obtain ⟨g, ng⟩ := chain_source_baseChange hK K σ hx K'
  obtain ⟨t, ht, hF, g₀, o0, s0⟩ := bottomVertex_baseChange hK hD K σ hx K' ng a R0
  obtain ⟨g₁, o1, s1⟩ := vertex_baseChange_of_chart hK K σ hx (setBot hK K' a t ht hF) ng _ h1
  exact ⟨_, _, σ, toAbelianSchemeWithAction K.u, toAbelianSchemeWithAction u0, _, φ0, K.φ _ h1, ρ, β, K.E.map K.s, F0, K.G _ h1, hβ, hρ, Iff.rfl,
    setBot hK K' a t ht hF, g, g₀, g₁, ⟨ng.1, ng.2.1⟩, o0, o1, s0, s1⟩

theorem algebraicChart_multiplicative_bot (hK : ModuliProblemHypotheses) (hD : DK) (hXE : LevelChartExists) (hC : IsogenyChainsExist) (X : FlagLevelScheme c (sJ Jf)) (hJ : OkJ Jf) (a : c.ι)
    (h1 : (a, 1) ∈ sJ Jf) : AlgebraicChart X a 1 0 (c.L.c (c.w a)) := by
  intro p
  obtain ⟨V, hV, K, z0, u0, φ0, hp, -, R0, ⟨F0⟩, hdv⟩ := bot_chart hK hD hXE X a h1 p
  have := K.noe
  obtain ⟨p1, A1, -⟩ := vertex_polarised_isogenyAtPlace hK K h1
  have p0 := ((hK.objAt c.cx).2.2.2.1 _ K.s _ u0 ((c.SubgroupSchemeAtPlace a 0).at₁ R0)).2.2
  have D := (hD.conjugatePlaceDvdReversal₂ _ _ c.L c.D.g _ (c.w a) c.i.t (toAbelianSchemeWithAction K.u) (pcl K.u) ⟨_, _, p0, φ0⟩ ⟨_, _, p1, K.φ _ h1⟩
    c.ht (pol_u hK K) ((c.SubgroupSchemeAtPlace a 0).atPlace₃ R0).1 A1).1.1 hdv
  obtain ⟨β, ρ, hβ, hρ⟩ := D
  refine ⟨V, hV, ((K.G _ h1).mat F0 (c.L.c (c.w a)) ρ).det, hp, fun σ hx => ?_⟩
  obtain ⟨K'⟩ := (hC c Jf X c.κ c.sκ hJ).1 _ hx
  obtain ⟨g, ng⟩ := chain_source_baseChange hK K σ hx K'
  obtain ⟨t, ht, hF, g₀, o0, s0⟩ := bottomVertex_baseChange hK hD K σ hx K' ng a R0
  obtain ⟨g₁, o1, s1⟩ := vertex_baseChange_of_chart hK K σ hx (setBot hK K' a t ht hF) ng _ h1
  exact ⟨_, _, σ, toAbelianSchemeWithAction K.u, _, toAbelianSchemeWithAction u0, K.φ _ h1, φ0, ρ, β, K.E.map K.s, K.G _ h1, F0, hβ, hρ, Iff.rfl,
    setBot hK K' a t ht hF, g, g₁, g₀, ⟨ng.1, ng.2.1⟩, o1, o0, s1, s0⟩

end InvertibleLocusCharts
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
namespace InvertibleLocusCharts
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ}

theorem algebraicChart_etale_mid (hK : ModuliProblemHypotheses) (hXE : LevelChartExists) (hXD : LevelChartKernelsNested) (hC : IsogenyChainsExist) (X : FlagLevelScheme c (sJ Jf)) (hJ : OkJ Jf) (a : c.ι)
    (b : ℕ) (h0 : (a, b) ∈ sJ Jf) (h1 : (a, b + 1) ∈ sJ Jf) : AlgebraicChart X a b (b + 1) (c.w a) := by
  intro p
  obtain ⟨V, hV, hp, -, ⟨K⟩⟩ := hXE c Jf X p ⊤ (show p ∈ (⊤ : X.C.Opens) from trivial)
  have := K.noe
  obtain ⟨β, ρ, hβ, hρ⟩ := hXD c Jf X V hV K a b (b + 1) h0 h1 (Nat.le_succ b)
  refine ⟨V, hV, ((K.G _ h0).mat (K.G _ h1) (c.w a) ρ).det, hp, fun σ hx => ?_⟩
  obtain ⟨K'⟩ := (hC c Jf X c.κ c.sκ hJ).1 _ hx
  obtain ⟨g, ng⟩ := chain_source_baseChange hK K σ hx K'
  obtain ⟨g₀, o0, s0⟩ := vertex_baseChange_of_chart hK K σ hx K' ng _ h0
  obtain ⟨g₁, o1, s1⟩ := vertex_baseChange_of_chart hK K σ hx K' ng _ h1
  exact ⟨_, _, σ, toAbelianSchemeWithAction K.u, _, _, K.φ _ h0, K.φ _ h1, ρ, β, K.E.map K.s, K.G _ h0, K.G _ h1, hβ, hρ, Iff.rfl, K',
    g, g₀, g₁, ⟨ng.1, ng.2.1⟩, o0, o1, s0, s1⟩

theorem algebraicChart_multiplicative_mid (hK : ModuliProblemHypotheses) (hD : DK) (hXE : LevelChartExists) (hXD : LevelChartKernelsNested) (hC : IsogenyChainsExist) (X : FlagLevelScheme c (sJ Jf)) (hJ : OkJ Jf)
    (a : c.ι) (b : ℕ) (h0 : (a, b) ∈ sJ Jf) (h1 : (a, b + 1) ∈ sJ Jf) :
    AlgebraicChart X a (b + 1) b (c.L.c (c.w a)) := by
  intro p
  obtain ⟨V, hV, hp, -, ⟨K⟩⟩ := hXE c Jf X p ⊤ (show p ∈ (⊤ : X.C.Opens) from trivial)
  have := K.noe
  obtain ⟨p0, A0, -⟩ := vertex_polarised_isogenyAtPlace hK K h0
  obtain ⟨p1, A1, -⟩ := vertex_polarised_isogenyAtPlace hK K h1
  have D := (hD.conjugatePlaceDvdReversal₂ _ _ c.L c.D.g _ (c.w a) c.i.t (toAbelianSchemeWithAction K.u) (pcl K.u) ⟨_, _, p0, K.φ _ h0⟩ ⟨_, _, p1, K.φ _ h1⟩
    c.ht (pol_u hK K) A0 A1).1.1 (hXD c Jf X V hV K a b (b + 1) h0 h1 (Nat.le_succ b))
  obtain ⟨β, ρ, hβ, hρ⟩ := D
  refine ⟨V, hV, ((K.G _ h1).mat (K.G _ h0) (c.L.c (c.w a)) ρ).det, hp, fun σ hx => ?_⟩
  obtain ⟨K'⟩ := (hC c Jf X c.κ c.sκ hJ).1 _ hx
  obtain ⟨g, ng⟩ := chain_source_baseChange hK K σ hx K'
  obtain ⟨g₀, o0, s0⟩ := vertex_baseChange_of_chart hK K σ hx K' ng _ h0
  obtain ⟨g₁, o1, s1⟩ := vertex_baseChange_of_chart hK K σ hx K' ng _ h1
  exact ⟨_, _, σ, toAbelianSchemeWithAction K.u, _, _, K.φ _ h1, K.φ _ h0, ρ, β, K.E.map K.s, K.G _ h1, K.G _ h0, hβ, hρ, Iff.rfl, K',
    g, g₁, g₀, ⟨ng.1, ng.2.1⟩, o1, o0, s1, s0⟩

theorem topVertex_baseChange (hK : ModuliProblemHypotheses) {X : FlagLevelScheme c (sJ Jf)} {V : X.C.Opens} {hV : IsAffineOpen V} (K : UniversalIsogenyChart X V hV)
    (σ : Γ(X.C, V) →+* c.κ) (K' : IsogenyChainsAtPoint X c.sκ (spm σ ≫ hV.fromSpec)) (a : c.ι) {g : K'.u.X.A ⟶ K.u.X.A}
    (ng : IsBaseChangeUpToLocallyTrivial σ K.u K'.u g) : ∃ g₁, IsActionBaseChange σ (toAbelianSchemeWithAction K.u) (((setTop hK K' a).C a).y (2 * Rank.r)).Y g₁ ∧
      Hom.m (((setTop hK K' a).C a).y (2 * Rank.r)).f ≫ g₁ = g ≫ Hom.m (c.L.mul (toAbelianSchemeWithAction K.u) 1) := by
  rw [setTop_top]
  exact ⟨g, ⟨ng.1, ng.2.1⟩, DivisibilityAtPlaceDescent.baseChange_hom_nsmul ng.1 ng.1 _ DivisibilityAtPlaceDescent.baseChange_hom_id⟩

theorem algebraicChart_etale_top (hK : ModuliProblemHypotheses) (hD : DK) (hXE : LevelChartExists) (hC : IsogenyChainsExist) (X : FlagLevelScheme c (sJ Jf)) (hJ : OkJ Jf) (a : c.ι)
    (b : ℕ) (h0 : (a, b) ∈ sJ Jf) : AlgebraicChart X a b (2 * Rank.r) (c.w a) := by
  intro p
  obtain ⟨V, hV, hp, -, ⟨K⟩⟩ := hXE c Jf X p ⊤ (show p ∈ (⊤ : X.C.Opens) from trivial)
  have := K.noe
  obtain ⟨p0, A0, C0⟩ := vertex_polarised_isogenyAtPlace hK K h0
  have M := (hK.basicHypotheses.atPlace₃ _ _ c.L c.D.g _ (c.w a) (toAbelianSchemeWithAction K.u) (toAbelianSchemeWithAction K.u) (toAbelianSchemeWithAction K.u) (pcl K.u) (pcl K.u) (pcl K.u)).1 1
  have D := (hD.conjugatePlaceDvdReversal₂ _ _ c.L c.D.g _ (c.w a) c.i.t (toAbelianSchemeWithAction K.u) (pcl K.u) ⟨_, _, p0, K.φ _ h0⟩
    ⟨toAbelianSchemeWithAction K.u, pcl K.u, pol_u hK K, c.L.mul (toAbelianSchemeWithAction K.u) 1⟩ c.ht (pol_u hK K) A0 M).1.2 C0
  obtain ⟨β, ρ, hβ, hρ⟩ := D
  refine ⟨V, hV, ((K.G _ h0).mat K.F (c.w a) ρ).det, hp, fun σ hx => ?_⟩
  obtain ⟨K'⟩ := (hC c Jf X c.κ c.sκ hJ).1 _ hx
  obtain ⟨g, ng⟩ := chain_source_baseChange hK K σ hx K'
  obtain ⟨g₀, o0, s0⟩ := vertex_baseChange_of_chart hK K σ hx (setTop hK K' a) ng _ h0
  obtain ⟨g₁, o1, s1⟩ := topVertex_baseChange hK K σ K' a ng
  exact ⟨_, _, σ, toAbelianSchemeWithAction K.u, _, _, K.φ _ h0, c.L.mul (toAbelianSchemeWithAction K.u) 1, ρ, β, K.E.map K.s, K.G _ h0, K.F, hβ, hρ, Iff.rfl,
    setTop hK K' a, g, g₀, g₁, ⟨ng.1, ng.2.1⟩, o0, o1, s0, s1⟩

theorem algebraicChart_multiplicative_top (hK : ModuliProblemHypotheses) (hXE : LevelChartExists) (hC : IsogenyChainsExist) (X : FlagLevelScheme c (sJ Jf)) (hJ : OkJ Jf) (a : c.ι)
    (b : ℕ) (h0 : (a, b) ∈ sJ Jf) : AlgebraicChart X a (2 * Rank.r) b (c.L.c (c.w a)) := by
  intro p
  obtain ⟨V, hV, hp, -, ⟨K⟩⟩ := hXE c Jf X p ⊤ (show p ∈ (⊤ : X.C.Opens) from trivial)
  have := K.noe
  obtain ⟨-, -, C0⟩ := vertex_polarised_isogenyAtPlace hK K h0
  obtain ⟨β, ρ, hβ, hρ⟩ := C0
  refine ⟨V, hV, (K.F.mat (K.G _ h0) (c.L.c (c.w a)) ρ).det, hp, fun σ hx => ?_⟩
  obtain ⟨K'⟩ := (hC c Jf X c.κ c.sκ hJ).1 _ hx
  obtain ⟨g, ng⟩ := chain_source_baseChange hK K σ hx K'
  obtain ⟨g₀, o0, s0⟩ := vertex_baseChange_of_chart hK K σ hx (setTop hK K' a) ng _ h0
  obtain ⟨g₁, o1, s1⟩ := topVertex_baseChange hK K σ K' a ng
  exact ⟨_, _, σ, toAbelianSchemeWithAction K.u, _, _, c.L.mul (toAbelianSchemeWithAction K.u) 1, K.φ _ h0, ρ, β, K.E.map K.s, K.F, K.G _ h0, hβ, hρ, Iff.rfl,
    setTop hK K' a, g, g₁, g₀, ⟨ng.1, ng.2.1⟩, o1, o0, s1, s0⟩

theorem le_top (hJ : OkJ Jf) {a : c.ι} {b : ℕ} (hb : b ∈ Jf a) : b ≤ 2 * Rank.r := by
  have h := (hJ a).2.2 hb
  rw [Finset.mem_range] at h
  omega

theorem algebraicChart_etale_step (hK : ModuliProblemHypotheses) (hD : DK) (hXE : LevelChartExists) (hXD : LevelChartKernelsNested) (hC : IsogenyChainsExist) (X : FlagLevelScheme c (sJ Jf)) (hJ : OkJ Jf)
    (a : c.ι) (b : ℕ) (hb : b ∈ Jf a) (hb' : b + 1 ∈ Jf a) : AlgebraicChart X a b (b + 1) (c.w a) := by
  have hle := le_top hJ hb'
  rcases Nat.eq_zero_or_pos b with rfl | hpos
  · exact algebraicChart_etale_bot hK hD hXE hC X hJ a ⟨le_rfl, by have := IwahoriModel.Rank.pos; omega, hb'⟩
  · have h0 : (a, b) ∈ sJ Jf := ⟨hpos, by omega, hb⟩
    by_cases ht : b + 1 = 2 * Rank.r
    · rw [ht]; exact algebraicChart_etale_top hK hD hXE hC X hJ a b h0
    · exact algebraicChart_etale_mid hK hXE hXD hC X hJ a b h0 ⟨by omega, by omega, hb'⟩
theorem algebraicChart_multiplicative_step (hK : ModuliProblemHypotheses) (hD : DK) (hXE : LevelChartExists) (hXD : LevelChartKernelsNested) (hC : IsogenyChainsExist) (X : FlagLevelScheme c (sJ Jf)) (hJ : OkJ Jf)
    (a : c.ι) (b : ℕ) (hb : b ∈ Jf a) (hb' : b + 1 ∈ Jf a) : AlgebraicChart X a (b + 1) b (c.L.c (c.w a)) := by
  have hle := le_top hJ hb'
  rcases Nat.eq_zero_or_pos b with rfl | hpos
  · exact algebraicChart_multiplicative_bot hK hD hXE hC X hJ a ⟨le_rfl, by have := IwahoriModel.Rank.pos; omega, hb'⟩
  · have h0 : (a, b) ∈ sJ Jf := ⟨hpos, by omega, hb⟩
    by_cases ht : b + 1 = 2 * Rank.r
    · rw [ht]; exact algebraicChart_multiplicative_top hK hXE hC X hJ a b h0
    · exact algebraicChart_multiplicative_mid hK hD hXE hXD hC X hJ a b h0 ⟨by omega, by omega, hb'⟩
theorem chartE (hK : ModuliProblemHypotheses) (hD : DK) (hXE : LevelChartExists) (hXD : LevelChartKernelsNested) (hC : IsogenyChainsExist) (X : FlagLevelScheme c (sJ Jf)) (hJ : OkJ Jf) (a : c.ι) (b : ℕ)
    (hb : b ∈ Jf a) (hb' : b + 1 ∈ Jf a) (x : Sp c.κ ⟶ X.C) (hx : x ≫ X.toXL₀.f = spm c.sκ) :
    ∃ (U : X.C.Opens) (s : Γ(X.C, U)), x (closedPoint c.κ) ∈ U ∧ ∀ x' : Sp c.κ ⟶ X.C, x' ≫ X.toXL₀.f = spm c.sκ →
      x' (closedPoint c.κ) ∈ U → ∃ K : IsogenyChainsAtPoint X c.sκ x',
        ((K.C a).StE c.κ b (b + 1) ↔ x' (closedPoint c.κ) ∈ X.C.basicOpen s) := by
  obtain ⟨U, s, hU, H⟩ := chart_of X (algebraicChart_etale_step hK hD hXE hXD hC X hJ a b hb hb') x
  refine ⟨U, s, hU, fun x' hx' hU' => ?_⟩
  obtain ⟨K, β, ρ', E', δ, hβ, hr, hdw, hp⟩ := exists_step_map_det_of_chart hD (H x' hx' hU')
  have hRk := (hK.objAt c.cx).2.2.2.2.2.2 c.κ c.sκ (x' ≫ X.π) K.u K.hu
  have ht := (hD.degreeStepTypeClassification _ _ c.L _ c.κ (l_zero c) E' (c.w a) c.i.t (toAbelianSchemeWithAction K.u) (pcl K.u) (Jf a) (K.C a) c.ht hRk).1 b hb hb'
  exact ⟨K, (ht.2.1 β ρ' δ hβ hr hdw).symm.trans hp⟩
theorem chartM (hK : ModuliProblemHypotheses) (hD : DK) (hXE : LevelChartExists) (hXD : LevelChartKernelsNested) (hC : IsogenyChainsExist) (X : FlagLevelScheme c (sJ Jf)) (hJ : OkJ Jf) (a : c.ι) (b : ℕ)
    (hb : b ∈ Jf a) (hb' : b + 1 ∈ Jf a) (x : Sp c.κ ⟶ X.C) (hx : x ≫ X.toXL₀.f = spm c.sκ) :
    ∃ (U : X.C.Opens) (s : Γ(X.C, U)), x (closedPoint c.κ) ∈ U ∧ ∀ x' : Sp c.κ ⟶ X.C, x' ≫ X.toXL₀.f = spm c.sκ →
      x' (closedPoint c.κ) ∈ U → ∃ K : IsogenyChainsAtPoint X c.sκ x',
        ((K.C a).StM c.κ b (b + 1) ↔ x' (closedPoint c.κ) ∈ X.C.basicOpen s) := by
  obtain ⟨U, s, hU, H⟩ := chart_of X (algebraicChart_multiplicative_step hK hD hXE hXD hC X hJ a b hb hb') x
  refine ⟨U, s, hU, fun x' hx' hU' => ?_⟩
  obtain ⟨K, β, ρ', E', δ, hβ, hr, hdw, hp⟩ := exists_step_map_det_of_chart hD (H x' hx' hU')
  have hRk := (hK.objAt c.cx).2.2.2.2.2.2 c.κ c.sκ (x' ≫ X.π) K.u K.hu
  have ht := (hD.degreeStepTypeClassification _ _ c.L _ c.κ (l_zero c) E' (c.w a) c.i.t (toAbelianSchemeWithAction K.u) (pcl K.u) (Jf a) (K.C a) c.ht hRk).1 b hb hb'
  exact ⟨K, (ht.2.2 β ρ' δ hβ hr hdw).symm.trans hp⟩
end InvertibleLocusCharts
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
namespace InvertibleLocusCharts
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel IwahoriModel.SG IwahoriModel.IsogenyCorrespondence IwahoriModel.IsogenyCorrespondence.HeckeCorrLegLiftUnique
variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ} {a' : c.ι}

theorem id_app' {R : Type} [CommRing R] {g : ℕ} {Y : AbS R g} {S : SmallScheme₄} (t : S ⟶ Sp R) (z : Y.Pt t) :
    Hom.app (Hom.id Y) t z = z := by
  simpa using Hom.app_nsmul_id 1 t z

theorem specMap_id_eq₂ (T : Type) [CommRing T] : spm (RingHom.id T) = 𝟙 _ := by simp [spm]

theorem iso_of (hK : ModuliProblemHypotheses) {T : Type} [CommRing T] [IsNoetherianRing T] {s : c.O₀ →+* T} {x : Sp T ⟶ c.S.X}
    {u v : NaiveModuliObject c.i T} (hu : c.cx.IsObjectAtPoint s x u) {g : v.X.A ⟶ u.X.A} (hg : IsBaseChangeUpToLocallyTrivial (RingHom.id T) u v g) :
    ∃ (θ : Hom v.X u.X) (θi : Hom u.X v.X), Hom.m θ = g ∧ Hom.comp θ θi = Hom.id u.X ∧
      Hom.comp θi θ = Hom.id v.X ∧ IsOrderLinearHom v.ι u.ι θ ∧ IsOrderLinearHom u.ι v.ι θi := by
  obtain ⟨θ, hθ, hi, hl, -, -⟩ := (hK.objAt c.cx).2.2.2.2.2.1 T u v s g hg
  obtain ⟨θi, e⟩ := DivisibilityAtPlaceDescent.exists_baseChange_hom (objectBaseChange_refl hK.objAt hu).1 hg.1 (Hom.id u.X)
  rw [Category.id_comp] at e
  have c1 : Hom.comp θ θi = Hom.id u.X := Hom.ext' (by rw [Hom.comp_m, hθ, e])
  have c2 : Hom.comp θi θ = Hom.id v.X := by
    have h : Hom.m (Hom.comp θi θ) ≫ Hom.m θ = Hom.m (Hom.id v.X) ≫ Hom.m θ := by
      rw [← Hom.comp_m, ← Hom.comp_m, ← Hom.comp_assoc, c1, Hom.id_comp, Hom.comp_id]
    haveI : Mono (Hom.m θ) := by rw [hθ]; infer_instance
    exact Hom.ext' ((cancel_mono _).1 h)
  refine ⟨θ, θi, hθ, c1, c2, hl, fun b => ?_⟩
  calc Hom.comp θi (u.ι b).h = Hom.comp θi (Hom.comp (u.ι b).h (Hom.comp θ θi)) := by rw [c1, Hom.comp_id]
    _ = Hom.comp θi (Hom.comp (Hom.comp θ (v.ι b).h) θi) := by rw [hl b, Hom.comp_assoc]
    _ = Hom.comp (Hom.comp θi θ) (Hom.comp (v.ι b).h θi) := by simp only [Hom.comp_assoc]
    _ = Hom.comp (v.ι b).h θi := by rw [c2, Hom.id_comp]

theorem primary_app_of_oLinear {R : Type} [CommRing R] {X Y : AbelianSchemeWithAction c.D.O R c.D.g} {θ : Hom X.X Y.X} (hl : IsOrderLinearHom X.i Y.i θ)
    {w' : c.D.I} {A : Type} [CommRing A] [Algebra R A] {y : X.X.P A} (h : c.L.IsPrimaryPoint X w' y) :
    c.L.IsPrimaryPoint Y w' (Hom.app θ _ y) := by
  obtain ⟨n, h1, h2⟩ := h
  refine ⟨n, by rw [← map_nsmul, h1, map_zero], ?_⟩
  have e := congrArg (fun q => Hom.app q _ y) (hl ((1 - c.L.e w') ^ n))
  simp only [Hom.comp_app] at e
  show Hom.app (Y.i _).h _ (Hom.app θ _ y) = 0
  rw [← e]
  have h2' : Hom.app (X.i ((1 - c.L.e w') ^ n)).h _ y = 0 := h2
  rw [h2', map_zero]

def KernelsAgreeOnPrimary (X : FlagLevelScheme c (sJ Jf)) {x : Sp c.κ ⟶ X.C} (K K' : IsogenyChainsAtPoint X c.sκ x) (θ : Hom K'.u.X K.u.X) (a : c.ι) (n : ℕ)
    (w' : c.D.I) : Prop :=
  ∀ y : K'.u.X.P c.κ, c.L.IsPrimaryPoint (toAbelianSchemeWithAction K'.u) w' y →
    (Hom.app ((K'.C a).y n).f _ y = 0 ↔ Hom.app ((K.C a).y n).f _ (Hom.app θ _ y) = 0)

theorem kernelsAgreeOnPrimary_of_mem_level (hK : ModuliProblemHypotheses) (X : FlagLevelScheme c (sJ Jf)) {x : Sp c.κ ⟶ X.C} (K K' : IsogenyChainsAtPoint X c.sκ x) {θ : Hom K'.u.X K.u.X}
    (hθ : IsBaseChangeUpToLocallyTrivial (RingHom.id c.κ) K.u K'.u (Hom.m θ)) (a : c.ι) (n : ℕ) (hn : (a, n) ∈ sJ Jf) (w' : c.D.I) :
    KernelsAgreeOnPrimary X K K' θ a n w' := by
  obtain ⟨u₁, φ₁, h₁, R₁, hy₁⟩ := K.rep (a, n) hn
  obtain ⟨u₂, φ₂, h₂, R₂, hy₂⟩ := K'.rep (a, n) hn
  have oa := hK.objAt
  have A₁ := (c.SubgroupSchemeAtPlace a n).at₁ R₁
  have A₂ := (c.SubgroupSchemeAtPlace a n).at₁ R₂
  obtain ⟨g₁, hg₁⟩ := ((oa c.cx).2.2.1 c.κ c.κ c.sκ (RingHom.id _) _ u₁ u₂ A₁).1
    (by rw [RingHom.id_comp, specMap_id_eq₂, Category.id_comp]; exact A₂)
  obtain ⟨φ', e⟩ := DivisibilityAtPlaceDescent.exists_baseChange_hom hθ.1 hg₁.1 φ₁
  have R₃ := rep_tr R₁ hθ hg₁ e
  have hφ : φ' = φ₂ := ((c.SubgroupSchemeAtPlace a n).eq_iff R₃ R₂).1 rfl
  subst hφ
  obtain ⟨θ₁, θ₁i, m₁, -, c₂, -, -⟩ := iso_of hK A₁ hg₁
  have hc : Hom.comp θ₁ φ' = Hom.comp φ₁ θ := Hom.ext' (by rw [Hom.comp_m, Hom.comp_m, m₁, e])
  intro y _
  rw [hy₁, hy₂]
  constructor
  · intro h
    show Hom.app φ₁ _ (Hom.app θ _ y) = 0
    rw [← Hom.comp_app, ← hc, Hom.comp_app]
    show Hom.app θ₁ _ (Hom.app φ' _ y) = 0
    rw [h, map_zero]
  · intro h
    have h' : Hom.app θ₁ _ (Hom.app φ' _ y) = 0 := by
      rw [← Hom.comp_app, hc, Hom.comp_app]; exact h
    have h'' := congrArg (Hom.app θ₁i _) h'
    rw [← Hom.comp_app, c₂, id_app', map_zero] at h''
    exact h''

section edge
variable {X₀ : AbelianSchemeWithAction c.D.O c.κ c.D.g} {c₀ : _root_.UnitaryShimuraModels.Cl.Pic X₀.X.A} {J : Finset ℕ}

theorem oLin_mul_base (k : ℕ) : IsOrderLinearHom X₀.i X₀.i (c.L.mul X₀ k) := fun b => by
  simp only [SplitPlaceIdempotents.mul, Hom.comp_nsmul, Hom.nsmul_comp, Hom.comp_id, Hom.id_comp]

theorem quasiInvertible_mul (hK : ModuliProblemHypotheses) (c₁ : _root_.UnitaryShimuraModels.Cl.Pic X₀.X.A) (w' : c.D.I) (k : ℕ) : IsLinearQuasiInvertible (c.L.mul X₀ k) :=
  ((hK.basicHypotheses.atPlace₃ _ _ c.L c.D.g c.κ w' X₀ X₀ X₀ c₁ c₁ c₁).2 k _ ((hK.basicHypotheses.atPlace₃ _ _ c.L c.D.g c.κ w' X₀ X₀ X₀ c₁ c₁ c₁).1 k)).1

theorem mul_mul (j k : ℕ) : Hom.comp (c.L.mul X₀ j) (c.L.mul X₀ k) = c.L.mul X₀ (j + k) := by
  simp only [SplitPlaceIdempotents.mul, Hom.comp_nsmul, Hom.comp_id, smul_smul, pow_add, mul_comm]

theorem kill_of (hK : ModuliProblemHypotheses) {Y : AbelianSchemeWithAction c.D.O c.κ c.D.g} {f : Hom X₀.X Y.X} (hq : IsLinearQuasiInvertible f) (w' : c.D.I) (k : ℕ)
    (hqm : IsLinearQuasiInvertible (c.L.mul X₀ k)) (h1 : c.L.DividesAtPlace w' f (c.L.mul X₀ k)) (h2 : c.L.DividesAtPlace w' (c.L.mul X₀ k) f) :
    ∀ y : X₀.X.P c.κ, c.L.IsPrimaryPoint X₀ w' y → (Hom.app f _ y = 0 ↔ c.L.l ^ k • y = 0) := by
  have D := (hK.basicHypotheses.dv _ _ c.L c.D.g c.κ).2.2.2.2.2
  have l1 := (D w' X₀ Y X₀ f (c.L.mul X₀ k) hq (oLin_mul_base k)).1.1 h1
  have l2 := (D w' X₀ X₀ Y (c.L.mul X₀ k) f hqm hq.1).1.1 h2
  intro y hy
  constructor
  · intro h
    have := (l1 c.κ y ⟨h, hy⟩).1
    rwa [SplitPlaceIdempotents.mul, Hom.app_nsmul_id] at this
  · intro h
    refine (l2 c.κ y ⟨?_, hy⟩).1
    rw [SplitPlaceIdempotents.mul, Hom.app_nsmul_id]; exact h

theorem isUnitAtPlace_one_of_rank (hK : ModuliProblemHypotheses) (w' : c.D.I) : c.L.IsUnitAtPlace w' 1 := ((hK.basicHypotheses.dv _ _ c.L c.D.g c.κ).1 w').1

theorem dvdAt_of_comp (hK : ModuliProblemHypotheses) {Y Y' : AbelianSchemeWithAction c.D.O c.κ c.D.g} {w' : c.D.I} {f : Hom X₀.X Y.X} {f' : Hom X₀.X Y'.X}
    (ρ : Hom Y.X Y'.X) (h : Hom.comp ρ f = f') : c.L.DividesAtPlace w' f f' :=
  ⟨1, ρ, isUnitAtPlace_one_of_rank hK w', by rw [map_one, ← h]; exact Hom.comp_id _⟩

variable (C : IsogenyChainAtPlace c.L (c.w a') c.i.t X₀ c₀ J)

theorem kill_0w (hK : ModuliProblemHypotheses) (h0 : 0 ∈ J) :
    ∀ y : X₀.X.P c.κ, c.L.IsPrimaryPoint X₀ (c.w a') y → (Hom.app (C.y 0).f _ y = 0 ↔ c.L.l ^ 0 • y = 0) := by
  obtain ⟨-, hT⟩ := C.typ 0 h0
  have hq := ((hK.basicHypotheses.atPlace₃ _ _ c.L c.D.g c.κ (c.w a') X₀ _ X₀ c₀ (C.y 0).c c₀).2 1 _ hT.toAtW).1
  have hd : c.L.HasKernelDegreeAtPlace (c.w a') (C.y 0).f 0 := by simpa using hT.dg
  have hv := ((hK.basicHypotheses.dg _ _ c.L c.D.g c.κ (c.w a') X₀ _ X₀ (C.y 0).f hq).2.2.2.2.1).1 hd
  have e0 : c.L.mul X₀ 0 = Hom.id X₀.X := by simp [SplitPlaceIdempotents.mul]
  refine kill_of hK hq _ 0 (quasiInvertible_mul hK c₀ (c.w a') 0) (by rw [e0]; exact hv) (dvdAt_of_comp hK (C.y 0).f ?_)
  rw [e0, Hom.comp_id]

theorem kill_rw (hK : ModuliProblemHypotheses) (h0 : 2 * Rank.r ∈ J) :
    ∀ y : X₀.X.P c.κ, c.L.IsPrimaryPoint X₀ (c.w a') y → (Hom.app (C.y (2 * Rank.r)).f _ y = 0 ↔ c.L.l ^ 1 • y = 0) := by
  obtain ⟨-, hT⟩ := C.typ _ h0
  have hq := ((hK.basicHypotheses.atPlace₃ _ _ c.L c.D.g c.κ (c.w a') X₀ _ X₀ c₀ (C.y (2 * Rank.r)).c c₀).2 1 _ hT.toAtW).1
  have hd : c.L.HasKernelDegreeAtPlace (c.w a') (C.y (2 * Rank.r)).f (2 * Rank.r) := by simpa using hT.dg
  have hv := ((hK.basicHypotheses.dg _ _ c.L c.D.g c.κ (c.w a') X₀ _ X₀ (C.y (2 * Rank.r)).f hq).2.2.2.1 (c.L.mul X₀ 1) _ _
    (quasiInvertible_mul hK c₀ (c.w a') 1) hd C.hgt hT.dv).2 rfl
  exact kill_of hK hq _ 1 (quasiInvertible_mul hK c₀ (c.w a') 1) hT.dv hv

theorem kill_0c (hK : ModuliProblemHypotheses) (h0 : 0 ∈ J) :
    ∀ y : X₀.X.P c.κ, c.L.IsPrimaryPoint X₀ (c.L.c (c.w a')) y → (Hom.app (C.y 0).f _ y = 0 ↔ c.L.l ^ 2 • y = 0) := by
  obtain ⟨-, hT⟩ := C.typ 0 h0
  have hq := ((hK.basicHypotheses.atPlace₃ _ _ c.L c.D.g c.κ (c.w a') X₀ _ X₀ c₀ (C.y 0).c c₀).2 1 _ hT.toAtW).1
  obtain ⟨g', hg'⟩ := hT.toAtW.qi
  have hv1 : c.L.DividesAtPlace (c.L.c (c.w a')) (C.y 0).f (c.L.mul X₀ 2) := dvdAt_of_comp hK g' hg'
  have hd : c.L.HasKernelDegreeAtPlace (c.L.c (c.w a')) (C.y 0).f (2 * Rank.r + 2 * Rank.r) := by simpa using hT.dgc
  have hm1 : c.L.HasKernelDegreeAtPlace (c.L.c (c.w a')) (c.L.mul X₀ 1) (2 * Rank.r) :=
    hK.height _ _ c.L c.D.g c.κ _ X₀ c.D.g_pos c.D.rk
  have hm2 : c.L.HasKernelDegreeAtPlace (c.L.c (c.w a')) (c.L.mul X₀ 2) (2 * Rank.r + 2 * Rank.r) := by
    have := (hK.basicHypotheses.dg _ _ c.L c.D.g c.κ (c.L.c (c.w a')) X₀ X₀ X₀ (c.L.mul X₀ 1)
      (quasiInvertible_mul hK c₀ (c.w a') 1)).2.2.1 (c.L.mul X₀ 1) _ _ (quasiInvertible_mul hK c₀ (c.w a') 1) hm1 hm1
    rwa [mul_mul] at this
  have hv2 := ((hK.basicHypotheses.dg _ _ c.L c.D.g c.κ (c.L.c (c.w a')) X₀ _ X₀ (C.y 0).f hq).2.2.2.1 (c.L.mul X₀ 2) _ _
    (quasiInvertible_mul hK c₀ (c.w a') 2) hd hm2 hv1).2 rfl
  exact kill_of hK hq _ 2 (quasiInvertible_mul hK c₀ (c.w a') 2) hv1 hv2

theorem kill_rc (hK : ModuliProblemHypotheses) (h0 : 2 * Rank.r ∈ J) :
    ∀ y : X₀.X.P c.κ, c.L.IsPrimaryPoint X₀ (c.L.c (c.w a')) y →
      (Hom.app (C.y (2 * Rank.r)).f _ y = 0 ↔ c.L.l ^ 1 • y = 0) := by
  obtain ⟨-, hT⟩ := C.typ _ h0
  have hq := ((hK.basicHypotheses.atPlace₃ _ _ c.L c.D.g c.κ (c.w a') X₀ _ X₀ c₀ (C.y (2 * Rank.r)).c c₀).2 1 _ hT.toAtW).1
  have hq1 := quasiInvertible_mul hK c₀ (c.w a') 1
  have hd : c.L.HasKernelDegreeAtPlace (c.w a') (C.y (2 * Rank.r)).f (2 * Rank.r) := by simpa using hT.dg
  have hv := ((hK.basicHypotheses.dg _ _ c.L c.D.g c.κ (c.w a') X₀ _ X₀ (C.y (2 * Rank.r)).f hq).2.2.2.1 (c.L.mul X₀ 1) _ _
    hq1 hd C.hgt hT.dv).2 rfl
  obtain ⟨g', hg'⟩ := hT.toAtW.qi
  have hA := (hK.basicHypotheses.atPlace₃ _ _ c.L c.D.g c.κ (c.w a') X₀ X₀ X₀ c₀ c₀ c₀).1 1
  have hmm : Hom.comp (c.L.mul X₀ 1) (c.L.mul X₀ 1) = c.L.mul X₀ 2 := mul_mul 1 1
  have F1 := (hK.basicHypotheses.fw _ _ c.L c.D.g c.κ (c.w a') 2 c.i.t X₀ _ X₀ c₀ (C.y (2 * Rank.r)).c c₀ (C.y (2 * Rank.r)).f
    (c.L.mul X₀ 1) c.ht (C.y (2 * Rank.r)).pol C.pol).1 g' (c.L.mul X₀ 1) hT.toAtW.lin (oLin_mul_base 1) hg' hmm
    hT.toAtW.mult hA.mult
  have F2 := (hK.basicHypotheses.fw _ _ c.L c.D.g c.κ (c.w a') 2 c.i.t X₀ X₀ _ c₀ c₀ (C.y (2 * Rank.r)).c (c.L.mul X₀ 1)
    (C.y (2 * Rank.r)).f c.ht C.pol (C.y (2 * Rank.r)).pol).1 (c.L.mul X₀ 1) g' (oLin_mul_base 1) hT.toAtW.lin hmm hg'
    hA.mult hT.toAtW.mult
  exact kill_of hK hq _ 1 hq1 (F2.1.1 hv) (F1.1.1 hT.dv)
end edge

theorem kernels_agree_of_torsion_kernel {X₁ X₂ Y₁ Y₂ : AbelianSchemeWithAction c.D.O c.κ c.D.g} {θ : Hom X₁.X X₂.X} {θi : Hom X₂.X X₁.X}
    (c2 : Hom.comp θi θ = Hom.id X₁.X) (hl : IsOrderLinearHom X₁.i X₂.i θ) {f₁ : Hom X₁.X Y₁.X} {f₂ : Hom X₂.X Y₂.X}
    {w' : c.D.I} (k : ℕ) (h₁ : ∀ y : X₁.X.P c.κ, c.L.IsPrimaryPoint X₁ w' y → (Hom.app f₁ _ y = 0 ↔ c.L.l ^ k • y = 0))
    (h₂ : ∀ y : X₂.X.P c.κ, c.L.IsPrimaryPoint X₂ w' y → (Hom.app f₂ _ y = 0 ↔ c.L.l ^ k • y = 0)) :
    ∀ y : X₁.X.P c.κ, c.L.IsPrimaryPoint X₁ w' y → (Hom.app f₁ _ y = 0 ↔ Hom.app f₂ _ (Hom.app θ _ y) = 0) := by
  intro y hy
  rw [h₁ y hy, h₂ _ (primary_app_of_oLinear hl hy), ← map_nsmul]
  constructor
  · intro e; rw [e, map_zero]
  · intro e
    have := congrArg (Hom.app θi _) e
    rwa [← Hom.comp_app, c2, id_app', map_zero] at this

theorem kernelsAgreeOnPrimary_edge (hK : ModuliProblemHypotheses) (X : FlagLevelScheme c (sJ Jf)) {x : Sp c.κ ⟶ X.C} (K K' : IsogenyChainsAtPoint X c.sκ x)
    {θ : Hom K'.u.X K.u.X} {θi : Hom K.u.X K'.u.X} (c2 : Hom.comp θi θ = Hom.id K'.u.X) (hl : IsOrderLinearHom K'.u.ι K.u.ι θ)
    (a : c.ι) (n : ℕ) (hn : n ∈ Jf a) (h0 : n = 0 ∨ n = 2 * Rank.r) (w' : c.D.I)
    (hw : w' = c.w a ∨ w' = c.L.c (c.w a)) : KernelsAgreeOnPrimary X K K' θ a n w' := by
  rcases h0 with rfl | rfl <;> rcases hw with rfl | rfl
  · exact kernels_agree_of_torsion_kernel (X₁ := toAbelianSchemeWithAction K'.u) (X₂ := toAbelianSchemeWithAction K.u) c2 hl 0 (kill_0w (K'.C a) hK hn) (kill_0w (K.C a) hK hn)
  · exact kernels_agree_of_torsion_kernel (X₁ := toAbelianSchemeWithAction K'.u) (X₂ := toAbelianSchemeWithAction K.u) c2 hl 2 (kill_0c (K'.C a) hK hn) (kill_0c (K.C a) hK hn)
  · exact kernels_agree_of_torsion_kernel (X₁ := toAbelianSchemeWithAction K'.u) (X₂ := toAbelianSchemeWithAction K.u) c2 hl 1 (kill_rw (K'.C a) hK hn) (kill_rw (K.C a) hK hn)
  · exact kernels_agree_of_torsion_kernel (X₁ := toAbelianSchemeWithAction K'.u) (X₂ := toAbelianSchemeWithAction K.u) c2 hl 1 (kill_rc (K'.C a) hK hn) (kill_rc (K.C a) hK hn)

theorem kernelsAgreeOnPrimary_of_mem (hK : ModuliProblemHypotheses) (X : FlagLevelScheme c (sJ Jf)) (hJ : OkJ Jf) {x : Sp c.κ ⟶ X.C} (K K' : IsogenyChainsAtPoint X c.sκ x)
    {θ : Hom K'.u.X K.u.X} {θi : Hom K.u.X K'.u.X} (hθ : IsBaseChangeUpToLocallyTrivial (RingHom.id c.κ) K.u K'.u (Hom.m θ))
    (c2 : Hom.comp θi θ = Hom.id K'.u.X) (hl : IsOrderLinearHom K'.u.ι K.u.ι θ) (a : c.ι) (n : ℕ) (hn : n ∈ Jf a)
    (w' : c.D.I) (hw : w' = c.w a ∨ w' = c.L.c (c.w a)) : KernelsAgreeOnPrimary X K K' θ a n w' := by
  by_cases hs : (a, n) ∈ sJ Jf
  · exact kernelsAgreeOnPrimary_of_mem_level hK X K K' hθ a n hs w'
  · refine kernelsAgreeOnPrimary_edge hK X K K' c2 hl a n hn ?_ w' hw
    have hle : n ≤ 2 * Rank.r := Nat.lt_succ_iff.1 (Finset.mem_range.1 ((hJ a).2.2 hn))
    by_contra h
    push Not at h
    exact hs ⟨Nat.one_le_iff_ne_zero.2 h.1, lt_of_le_of_ne hle h.2, hn⟩

theorem iso_K (hK : ModuliProblemHypotheses) (X : FlagLevelScheme c (sJ Jf)) {x : Sp c.κ ⟶ X.C} (K K' : IsogenyChainsAtPoint X c.sκ x) :
    ∃ (θ : Hom K'.u.X K.u.X) (θi : Hom K.u.X K'.u.X), IsBaseChangeUpToLocallyTrivial (RingHom.id c.κ) K.u K'.u (Hom.m θ) ∧
      Hom.comp θ θi = Hom.id K.u.X ∧ Hom.comp θi θ = Hom.id K'.u.X ∧ IsOrderLinearHom K'.u.ι K.u.ι θ ∧ IsOrderLinearHom K.u.ι K'.u.ι θi := by
  obtain ⟨g, hg⟩ := ((hK.objAt c.cx).2.2.1 c.κ c.κ c.sκ (RingHom.id _) _ K.u K'.u K.hu).1
    (by rw [RingHom.id_comp, specMap_id_eq₂, Category.id_comp]; exact K'.hu)
  obtain ⟨θ, θi, m, c1, c2, l1, l2⟩ := iso_of hK K.hu hg
  exact ⟨θ, θi, m ▸ hg, c1, c2, l1, l2⟩

theorem etaleStep_chain_independent (hK : ModuliProblemHypotheses) (hD : DK) (hC : IsogenyChainsExist) (X : FlagLevelScheme c (sJ Jf)) (hJ : OkJ Jf) (a : c.ι) (b : ℕ)
    (hb : b ∈ Jf a) (hb' : b + 1 ∈ Jf a) (x : Sp c.κ ⟶ X.C) (hx : x ≫ X.toXL₀.f = spm c.sκ)
    (K K' : IsogenyChainsAtPoint X c.sκ x) : (K.C a).StE c.κ b (b + 1) ↔ (K'.C a).StE c.κ b (b + 1) := by
  obtain ⟨θ, θi, hθ, c1, c2, l1, l2⟩ := iso_K hK X K K'
  have k0 := kernelsAgreeOnPrimary_of_mem hK X hJ K K' hθ c2 l1 a b hb (c.w a) (Or.inl rfl)
  have k1 := kernelsAgreeOnPrimary_of_mem hK X hJ K K' hθ c2 l1 a (b + 1) hb' (c.w a) (Or.inl rfl)
  have ey : ∀ y : K.u.X.P c.κ, Hom.app θ _ (Hom.app θi _ y) = y := fun y => by
    rw [← Hom.comp_app, c1, id_app']
  constructor
  · rintro ⟨y, hy, h1, h0⟩
    have hy' := primary_app_of_oLinear (X := toAbelianSchemeWithAction K.u) (Y := toAbelianSchemeWithAction K'.u) l2 hy
    refine ⟨_, hy', (k1 _ hy').2 (by rw [ey]; exact h1), fun h => h0 ?_⟩
    rw [← ey y]; exact (k0 _ hy').1 h
  · rintro ⟨y, hy, h1, h0⟩
    exact ⟨_, primary_app_of_oLinear (X := toAbelianSchemeWithAction K'.u) (Y := toAbelianSchemeWithAction K.u) l1 hy, (k1 y hy).1 h1, fun h => h0 ((k0 y hy).2 h)⟩

theorem stM_indep (hK : ModuliProblemHypotheses) (hD : DK) (hC : IsogenyChainsExist) (X : FlagLevelScheme c (sJ Jf)) (hJ : OkJ Jf) (a : c.ι) (b : ℕ)
    (hb : b ∈ Jf a) (hb' : b + 1 ∈ Jf a) (x : Sp c.κ ⟶ X.C) (hx : x ≫ X.toXL₀.f = spm c.sκ)
    (K K' : IsogenyChainsAtPoint X c.sκ x) : (K.C a).StM c.κ b (b + 1) ↔ (K'.C a).StM c.κ b (b + 1) := by
  obtain ⟨θ, θi, hθ, c1, c2, l1, l2⟩ := iso_K hK X K K'
  have k0 := kernelsAgreeOnPrimary_of_mem hK X hJ K K' hθ c2 l1 a b hb _ (Or.inr rfl)
  have k1 := kernelsAgreeOnPrimary_of_mem hK X hJ K K' hθ c2 l1 a (b + 1) hb' _ (Or.inr rfl)
  have ey : ∀ y : K.u.X.P c.κ, Hom.app θ _ (Hom.app θi _ y) = y := fun y => by
    rw [← Hom.comp_app, c1, id_app']
  constructor
  · rintro ⟨y, hy, h0, h1⟩
    have hy' := primary_app_of_oLinear (X := toAbelianSchemeWithAction K.u) (Y := toAbelianSchemeWithAction K'.u) l2 hy
    refine ⟨_, hy', (k0 _ hy').2 (by rw [ey]; exact h0), fun h => h1 ?_⟩
    rw [← ey y]; exact (k1 _ hy').1 h
  · rintro ⟨y, hy, h0, h1⟩
    exact ⟨_, primary_app_of_oLinear (X := toAbelianSchemeWithAction K'.u) (Y := toAbelianSchemeWithAction K.u) l1 hy, (k0 y hy).1 h0, fun h => h1 ((k1 y hy).2 h)⟩

end InvertibleLocusCharts
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
namespace InvertibleLocusCharts
variable {c : AllPlacesAboveLSetting} {S : Set (c.ι × ℕ)}
def LocEq (X : FlagLevelScheme c S) (P : (Sp c.κ ⟶ X.C) → Prop) : Prop :=
  ∀ x : Sp c.κ ⟶ X.C, x ≫ X.toXL₀.f = spm c.sκ → ∃ (U : X.C.Opens) (s : Γ(X.C, U)), x (closedPoint c.κ) ∈ U ∧
    ∀ x' : Sp c.κ ⟶ X.C, x' ≫ X.toXL₀.f = spm c.sκ → x' (closedPoint c.κ) ∈ U →
      (P x' ↔ x' (closedPoint c.κ) ∈ X.C.basicOpen s)
theorem LocEq.kOpen {X : FlagLevelScheme c S} {P : (Sp c.κ ⟶ X.C) → Prop} (h : LocEq X P) : IsOpenOnResiduePoints X P := by
  intro x hx hP
  obtain ⟨U, s, hU, hs⟩ := h x hx
  have hb : x (closedPoint c.κ) ∈ X.C.basicOpen s := (hs x hx hU).1 hP
  refine ⟨X.C.basicOpen s, hb, fun x' hx' hm => (hs x' hx' ?_).2 hm⟩
  exact X.C.basicOpen_le s hm
variable {Jf : c.ι → Finset ℕ}
theorem etaleStep_isOpenOnResiduePoints (hK : ModuliProblemHypotheses) (hD : DK) (hXE : LevelChartExists) (hXD : LevelChartKernelsNested) (hC : IsogenyChainsExist) (X : FlagLevelScheme c (sJ Jf)) (hJ : OkJ Jf) (a : c.ι) (b : ℕ)
    (hb : b ∈ Jf a) (hb' : b + 1 ∈ Jf a) :
    LocEq X fun x => ∀ K : IsogenyChainsAtPoint X c.sκ x, (K.C a).StE c.κ b (b + 1) := by
  intro x hx
  obtain ⟨U, s, hU, H⟩ := chartE hK hD hXE hXD hC X hJ a b hb hb' x hx
  refine ⟨U, s, hU, fun x' hx' hU' => ?_⟩
  obtain ⟨K, hK'⟩ := H x' hx' hU'
  rw [← hK']
  exact ⟨fun h => h K, fun h K' => (etaleStep_chain_independent hK hD hC X hJ a b hb hb' x' hx' K K').1 h⟩
theorem stepM_loc (hK : ModuliProblemHypotheses) (hD : DK) (hXE : LevelChartExists) (hXD : LevelChartKernelsNested) (hC : IsogenyChainsExist) (X : FlagLevelScheme c (sJ Jf)) (hJ : OkJ Jf) (a : c.ι) (b : ℕ)
    (hb : b ∈ Jf a) (hb' : b + 1 ∈ Jf a) :
    LocEq X fun x => ∀ K : IsogenyChainsAtPoint X c.sκ x, (K.C a).StM c.κ b (b + 1) := by
  intro x hx
  obtain ⟨U, s, hU, H⟩ := chartM hK hD hXE hXD hC X hJ a b hb hb' x hx
  refine ⟨U, s, hU, fun x' hx' hU' => ?_⟩
  obtain ⟨K, hK'⟩ := H x' hx' hU'
  rw [← hK']
  exact ⟨fun h => h K, fun h K' => (stM_indep hK hD hC X hJ a b hb hb' x' hx' K K').1 h⟩
end InvertibleLocusCharts
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace UnitaryVanishing
theorem cellEx_of (hK : ModuliProblemHypotheses) (hD : DK) (hC : IsogenyChainsExist) (hXE : LevelChartExists) (hXD : LevelChartKernelsNested) : CellEx := by
  intro c Jf X A hJ hA
  exact InvertibleLocusCharts.isCell_of X A
    (fun a b hb => (InvertibleLocusCharts.stepM_loc hK hD hXE hXD hC X hJ a b (hA a b (Finset.mem_union_left _ hb)).1
      (hA a b (Finset.mem_union_left _ hb)).2).kOpen)
    (fun a b hb => (InvertibleLocusCharts.etaleStep_isOpenOnResiduePoints hK hD hXE hXD hC X hJ a b (hA a b (Finset.mem_union_right _ hb)).1
      (hA a b (Finset.mem_union_right _ hb)).2).kOpen)
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace IwahoriModel
namespace CellChainIso
open UnitaryVanishing (AllPlacesAboveLSetting FlagLevelScheme sJ IsogenyChainsAtPoint)
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS (Hom)
open IwahoriModel.SG IwahoriModel.IsogenyCorrespondence UnitaryVanishing.InvertibleLocusCharts
variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ}

section Eq
variable {X : AbelianSchemeWithAction c.D.O c.κ c.D.g}

theorem eqv_tr (hK : UnitaryVanishing.ModuliProblemHypotheses) {w : c.D.I} {Y₁ Y₂ Y₃ : AbelianSchemeWithAction c.D.O c.κ c.D.g} (f₁ : Hom X.X Y₁.X) (f₂ : Hom X.X Y₂.X)
    (f₃ : Hom X.X Y₃.X) (q₁ : IsLinearQuasiInvertible f₁) (q₂ : IsLinearQuasiInvertible f₂) (q₃ : IsLinearQuasiInvertible f₃) (h₁ : c.L.Eqv w f₁ f₂) (h₂ : c.L.Eqv w f₂ f₃) :
    c.L.Eqv w f₁ f₃ := by
  have D := fun (Y Y' : AbelianSchemeWithAction c.D.O c.κ c.D.g) (a : Hom X.X Y.X) (b : Hom X.X Y'.X) (qa : IsLinearQuasiInvertible a) (qb : IsLinearQuasiInvertible b) =>
    ((hK.basicHypotheses.dv _ _ c.L c.D.g c.κ).2.2.2.2.2 w X Y Y' a b qa qb.1).1
  refine ⟨(D _ _ f₁ f₃ q₁ q₃).2 ?_, (D _ _ f₃ f₁ q₃ q₁).2 ?_⟩
  · exact fun T _ _ x hx => ((D _ _ f₂ f₃ q₂ q₃).1 h₂.1) T x (((D _ _ f₁ f₂ q₁ q₂).1 h₁.1) T x hx)
  · exact fun T _ _ x hx => ((D _ _ f₂ f₁ q₂ q₁).1 h₁.2) T x (((D _ _ f₃ f₂ q₃ q₂).1 h₂.2) T x hx)

theorem eqv_comp_of_quasiInvertible (hK : UnitaryVanishing.ModuliProblemHypotheses) {w : c.D.I} {Z Y₁ Y₂ : AbelianSchemeWithAction c.D.O c.κ c.D.g} (f₁ : Hom X.X Y₁.X) (f₂ : Hom X.X Y₂.X)
    (h : Hom Z.X X.X) (qh : IsLinearQuasiInvertible h) (q₁ : IsLinearQuasiInvertible f₁) (q₂ : IsLinearQuasiInvertible f₂) (e : c.L.Eqv w f₁ f₂) :
    c.L.Eqv w (Hom.comp f₁ h) (Hom.comp f₂ h) :=
  ⟨(((hK.basicHypotheses.dv _ _ c.L c.D.g c.κ).2.2.2.2.2 w X Y₁ Y₂ f₁ f₂ q₁ q₂.1).2.1 Z h qh).2 e.1,
    (((hK.basicHypotheses.dv _ _ c.L c.D.g c.κ).2.2.2.2.2 w X Y₂ Y₁ f₂ f₁ q₂ q₁.1).2.1 Z h qh).2 e.2⟩

theorem isQ_comp_over_kappa (hK : UnitaryVanishing.ModuliProblemHypotheses) {Y Z : AbelianSchemeWithAction c.D.O c.κ c.D.g} {f : Hom X.X Y.X} {f' : Hom Y.X Z.X} (q : IsLinearQuasiInvertible f)
    (q' : IsLinearQuasiInvertible f') : IsLinearQuasiInvertible (Hom.comp f' f) := (hK.basicHypotheses.dv _ _ c.L c.D.g c.κ).2.2.1 X Y Z f f' q q'

theorem isQ_of_leftInverse {Y : AbelianSchemeWithAction c.D.O c.κ c.D.g} {f : Hom X.X Y.X} {f' : Hom Y.X X.X} (hl : IsOrderLinearHom X.i Y.i f)
    (h : Hom.comp f' f = Hom.id _) : IsLinearQuasiInvertible f := ⟨hl, f', 1, one_pos, by rw [h, one_smul]⟩
end Eq

variable {a' : c.ι} {X₀ : AbelianSchemeWithAction c.D.O c.κ c.D.g} {c₀ : _root_.UnitaryShimuraModels.Cl.Pic X₀.X.A} {J : Finset ℕ}
  (C : UnitaryVanishing.IsogenyChainAtPlace c.L (c.w a') c.i.t X₀ c₀ J)

theorem eq_0w (hK : UnitaryVanishing.ModuliProblemHypotheses) (h0 : 0 ∈ J) : c.L.Eqv (c.w a') (C.y 0).f (c.L.mul X₀ 0) := by
  obtain ⟨-, hT⟩ := C.typ 0 h0
  have hq := ((hK.basicHypotheses.atPlace₃ _ _ c.L c.D.g c.κ (c.w a') X₀ _ X₀ c₀ (C.y 0).c c₀).2 1 _ hT.toAtW).1
  have hd : c.L.HasKernelDegreeAtPlace (c.w a') (C.y 0).f 0 := by simpa using hT.dg
  have hv := ((hK.basicHypotheses.dg _ _ c.L c.D.g c.κ (c.w a') X₀ _ X₀ (C.y 0).f hq).2.2.2.2.1).1 hd
  have e0 : c.L.mul X₀ 0 = Hom.id X₀.X := by simp [SplitPlaceIdempotents.mul]
  refine ⟨by rw [e0]; exact hv, dvdAt_of_comp hK (C.y 0).f ?_⟩
  rw [e0, Hom.comp_id]

theorem eq_rw (hK : UnitaryVanishing.ModuliProblemHypotheses) (h0 : 2 * Rank.r ∈ J) :
    c.L.Eqv (c.w a') (C.y (2 * Rank.r)).f (c.L.mul X₀ 1) := by
  obtain ⟨-, hT⟩ := C.typ _ h0
  have hq := ((hK.basicHypotheses.atPlace₃ _ _ c.L c.D.g c.κ (c.w a') X₀ _ X₀ c₀ (C.y (2 * Rank.r)).c c₀).2 1 _ hT.toAtW).1
  have hd : c.L.HasKernelDegreeAtPlace (c.w a') (C.y (2 * Rank.r)).f (2 * Rank.r) := by simpa using hT.dg
  have hv := ((hK.basicHypotheses.dg _ _ c.L c.D.g c.κ (c.w a') X₀ _ X₀ (C.y (2 * Rank.r)).f hq).2.2.2.1 (c.L.mul X₀ 1) _ _
    (quasiInvertible_mul hK c₀ (c.w a') 1) hd C.hgt hT.dv).2 rfl
  exact ⟨hT.dv, hv⟩

theorem eq_0c (hK : UnitaryVanishing.ModuliProblemHypotheses) (h0 : 0 ∈ J) : c.L.Eqv (c.L.c (c.w a')) (C.y 0).f (c.L.mul X₀ 2) := by
  obtain ⟨-, hT⟩ := C.typ 0 h0
  have hq := ((hK.basicHypotheses.atPlace₃ _ _ c.L c.D.g c.κ (c.w a') X₀ _ X₀ c₀ (C.y 0).c c₀).2 1 _ hT.toAtW).1
  obtain ⟨g', hg'⟩ := hT.toAtW.qi
  have hv1 : c.L.DividesAtPlace (c.L.c (c.w a')) (C.y 0).f (c.L.mul X₀ 2) := dvdAt_of_comp hK g' hg'
  have hd : c.L.HasKernelDegreeAtPlace (c.L.c (c.w a')) (C.y 0).f (2 * Rank.r + 2 * Rank.r) := by simpa using hT.dgc
  have hm1 : c.L.HasKernelDegreeAtPlace (c.L.c (c.w a')) (c.L.mul X₀ 1) (2 * Rank.r) :=
    hK.height _ _ c.L c.D.g c.κ _ X₀ c.D.g_pos c.D.rk
  have hm2 : c.L.HasKernelDegreeAtPlace (c.L.c (c.w a')) (c.L.mul X₀ 2) (2 * Rank.r + 2 * Rank.r) := by
    have := (hK.basicHypotheses.dg _ _ c.L c.D.g c.κ (c.L.c (c.w a')) X₀ X₀ X₀ (c.L.mul X₀ 1)
      (quasiInvertible_mul hK c₀ (c.w a') 1)).2.2.1 (c.L.mul X₀ 1) _ _ (quasiInvertible_mul hK c₀ (c.w a') 1) hm1 hm1
    rwa [mul_mul] at this
  have hv2 := ((hK.basicHypotheses.dg _ _ c.L c.D.g c.κ (c.L.c (c.w a')) X₀ _ X₀ (C.y 0).f hq).2.2.2.1 (c.L.mul X₀ 2) _ _
    (quasiInvertible_mul hK c₀ (c.w a') 2) hd hm2 hv1).2 rfl
  exact ⟨hv1, hv2⟩

theorem eq_rc (hK : UnitaryVanishing.ModuliProblemHypotheses) (h0 : 2 * Rank.r ∈ J) :
    c.L.Eqv (c.L.c (c.w a')) (C.y (2 * Rank.r)).f (c.L.mul X₀ 1) := by
  obtain ⟨-, hT⟩ := C.typ _ h0
  have hq := ((hK.basicHypotheses.atPlace₃ _ _ c.L c.D.g c.κ (c.w a') X₀ _ X₀ c₀ (C.y (2 * Rank.r)).c c₀).2 1 _ hT.toAtW).1
  have hq1 := quasiInvertible_mul hK c₀ (c.w a') 1
  have hd : c.L.HasKernelDegreeAtPlace (c.w a') (C.y (2 * Rank.r)).f (2 * Rank.r) := by simpa using hT.dg
  have hv := ((hK.basicHypotheses.dg _ _ c.L c.D.g c.κ (c.w a') X₀ _ X₀ (C.y (2 * Rank.r)).f hq).2.2.2.1 (c.L.mul X₀ 1) _ _
    hq1 hd C.hgt hT.dv).2 rfl
  obtain ⟨g', hg'⟩ := hT.toAtW.qi
  have hA := (hK.basicHypotheses.atPlace₃ _ _ c.L c.D.g c.κ (c.w a') X₀ X₀ X₀ c₀ c₀ c₀).1 1
  have hmm : Hom.comp (c.L.mul X₀ 1) (c.L.mul X₀ 1) = c.L.mul X₀ 2 := mul_mul 1 1
  have F1 := (hK.basicHypotheses.fw _ _ c.L c.D.g c.κ (c.w a') 2 c.i.t X₀ _ X₀ c₀ (C.y (2 * Rank.r)).c c₀ (C.y (2 * Rank.r)).f
    (c.L.mul X₀ 1) c.ht (C.y (2 * Rank.r)).pol C.pol).1 g' (c.L.mul X₀ 1) hT.toAtW.lin (oLin_mul_base 1) hg' hmm
    hT.toAtW.mult hA.mult
  have F2 := (hK.basicHypotheses.fw _ _ c.L c.D.g c.κ (c.w a') 2 c.i.t X₀ X₀ _ c₀ c₀ (C.y (2 * Rank.r)).c (c.L.mul X₀ 1)
    (C.y (2 * Rank.r)).f c.ht C.pol (C.y (2 * Rank.r)).pol).1 (c.L.mul X₀ 1) g' (oLin_mul_base 1) hT.toAtW.lin hmm hg'
    hA.mult hT.toAtW.mult
  exact ⟨F2.1.1 hv, F1.1.1 hT.dv⟩

end CellChainIso
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace IwahoriModel
namespace CellChainIso
open UnitaryVanishing (AllPlacesAboveLSetting FlagLevelScheme sJ IsogenyChainsAtPoint)
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS (Hom)
open IwahoriModel.SG IwahoriModel.IsogenyCorrespondence UnitaryVanishing.InvertibleLocusCharts
variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ}

theorem chain_vertex_isLinearQuasiInvertible {Y : FlagLevelScheme c (sJ Jf)} {T : Type} [CommRing T] {s : c.O₀ →+* T} {z : Sp T ⟶ Y.C} (K₀ : IsogenyChainsAtPoint Y s z)
    (e : c.ι) (n : ℕ) (hn : n ∈ Jf e) : IsLinearQuasiInvertible ((K₀.C e).y n).f := by
  have hf := ((K₀.C e).typ n hn).2.toAtW
  exact ⟨hf.lin, by obtain ⟨f₀, h0⟩ := hf.qi; exact ⟨f₀, _, pow_pos c.L.prime.pos _, h0⟩⟩

theorem mid_eqv (hK : UnitaryVanishing.ModuliProblemHypotheses) (X : FlagLevelScheme c (sJ Jf)) {x : Sp c.κ ⟶ X.C} (K K' : IsogenyChainsAtPoint X c.sκ x) {θ : Hom K'.u.X K.u.X}
    (hθ : IsBaseChangeUpToLocallyTrivial (RingHom.id c.κ) K.u K'.u (Hom.m θ)) (a : c.ι) (n : ℕ) (hn : (a, n) ∈ sJ Jf) (w' : c.D.I) :
    c.L.Eqv w' ((K'.C a).y n).f (Hom.comp ((K.C a).y n).f θ) := by
  obtain ⟨u₁, φ₁, h₁, R₁, hy₁⟩ := K.rep (a, n) hn
  obtain ⟨u₂, φ₂, h₂, R₂, hy₂⟩ := K'.rep (a, n) hn
  have oa := hK.objAt
  have A₁ := (c.SubgroupSchemeAtPlace a n).at₁ R₁
  have A₂ := (c.SubgroupSchemeAtPlace a n).at₁ R₂
  obtain ⟨g₁, hg₁⟩ := ((oa c.cx).2.2.1 c.κ c.κ c.sκ (RingHom.id _) _ u₁ u₂ A₁).1
    (by rw [RingHom.id_comp, specMap_id_eq₂, Category.id_comp]; exact A₂)
  obtain ⟨φ', e⟩ := DivisibilityAtPlaceDescent.exists_baseChange_hom hθ.1 hg₁.1 φ₁
  have R₃ := HeckeCorrLegLiftUnique.rep_tr R₁ hθ hg₁ e
  have hφ : φ' = φ₂ := ((c.SubgroupSchemeAtPlace a n).eq_iff R₃ R₂).1 rfl
  subst hφ
  obtain ⟨θ₁, θ₁i, m₁, -, c₂, -, -⟩ := iso_of hK A₁ hg₁
  have hc : Hom.comp θ₁ φ' = Hom.comp φ₁ θ := Hom.ext' (by rw [Hom.comp_m, Hom.comp_m, m₁, e])
  have hc' : Hom.comp θ₁i (Hom.comp φ₁ θ) = φ' := by rw [← hc, ← Hom.comp_assoc, c₂, Hom.id_comp]
  rw [hy₁, hy₂]
  exact ⟨dvdAt_of_comp hK θ₁ hc, dvdAt_of_comp hK θ₁i hc'⟩

theorem edge_eqv (hK : UnitaryVanishing.ModuliProblemHypotheses) {X₁ X₂ Y₁ Y₂ : AbelianSchemeWithAction c.D.O c.κ c.D.g} {θ : Hom X₁.X X₂.X} {θi : Hom X₂.X X₁.X}
    (c2 : Hom.comp θi θ = Hom.id X₁.X) (hl : IsOrderLinearHom X₁.i X₂.i θ) {f₁ : Hom X₁.X Y₁.X} {f₂ : Hom X₂.X Y₂.X}
    (q₁ : IsLinearQuasiInvertible f₁) (q₂ : IsLinearQuasiInvertible f₂) {w' : c.D.I} (k : ℕ) (qm₁ : IsLinearQuasiInvertible (c.L.mul X₁ k)) (qm₂ : IsLinearQuasiInvertible (c.L.mul X₂ k))
    (E1 : c.L.Eqv w' f₁ (c.L.mul X₁ k)) (E2 : c.L.Eqv w' f₂ (c.L.mul X₂ k)) :
    c.L.Eqv w' f₁ (Hom.comp f₂ θ) := by
  have qθ := isQ_of_leftInverse hl c2
  have S2 : c.L.Eqv w' (c.L.mul X₁ k) (Hom.comp θ (c.L.mul X₁ k)) :=
    ⟨dvdAt_of_comp hK θ rfl, dvdAt_of_comp hK θi (by rw [← Hom.comp_assoc, c2, Hom.id_comp])⟩
  have S3 : Hom.comp θ (c.L.mul X₁ k) = Hom.comp (c.L.mul X₂ k) θ := by
    simp only [SplitPlaceIdempotents.mul, Hom.comp_nsmul, Hom.nsmul_comp, Hom.comp_id, Hom.id_comp]
  have S4 := eqv_comp_of_quasiInvertible hK (c.L.mul X₂ k) f₂ θ qθ qm₂ q₂ ⟨E2.2, E2.1⟩
  have t1 := eqv_tr hK _ _ _ q₁ qm₁ (isQ_comp_over_kappa hK qm₁ qθ) E1 S2
  rw [S3] at t1
  exact eqv_tr hK _ _ _ q₁ (isQ_comp_over_kappa hK qθ qm₂) (isQ_comp_over_kappa hK qθ q₂) t1 S4

theorem chain_iso_of (hRK : UnitaryVanishing.ModuliProblemHypotheses) (hJ : UnitaryVanishing.OkJ Jf) (Y : FlagLevelScheme c (sJ Jf)) (x : Sp c.κ ⟶ Y.C) (K₁ K₂ : IsogenyChainsAtPoint Y c.sκ x) :
    ∃ (θ : Hom K₁.u.X K₂.u.X) (θ' : Hom K₂.u.X K₁.u.X), IsOrderLinearHom K₁.u.ι K₂.u.ι θ ∧ IsOrderLinearHom K₂.u.ι K₁.u.ι θ' ∧
      Hom.comp θ' θ = Hom.id _ ∧ Hom.comp θ θ' = Hom.id _ ∧ ∀ a, ∀ n ∈ Jf a,
        c.L.Eqv (c.w a) ((K₁.C a).y n).f (Hom.comp ((K₂.C a).y n).f θ) ∧
        c.L.Eqv (c.L.c (c.w a)) ((K₁.C a).y n).f (Hom.comp ((K₂.C a).y n).f θ) := by
  obtain ⟨θ, θi, hθ, c1, c2, l1, l2⟩ := iso_K hRK Y K₂ K₁
  refine ⟨θ, θi, l1, l2, c2, c1, fun a n hn => ?_⟩
  by_cases hs : (a, n) ∈ sJ Jf
  · exact ⟨mid_eqv hRK Y K₂ K₁ hθ a n hs _, mid_eqv hRK Y K₂ K₁ hθ a n hs _⟩
  have hle : n ≤ 2 * Rank.r := Nat.lt_succ_iff.1 (Finset.mem_range.1 ((hJ a).2.2 hn))
  have h0 : n = 0 ∨ n = 2 * Rank.r := by
    by_contra h
    push Not at h
    exact hs ⟨Nat.one_le_iff_ne_zero.2 h.1, lt_of_le_of_ne hle h.2, hn⟩
  have q₁ := chain_vertex_isLinearQuasiInvertible K₁ a n hn
  have q₂ := chain_vertex_isLinearQuasiInvertible K₂ a n hn
  have M := fun (K : IsogenyChainsAtPoint Y c.sκ x) (k : ℕ) => quasiInvertible_mul (X₀ := toAbelianSchemeWithAction K.u) hRK (pcl K.u) (c.w a) k
  rcases h0 with rfl | rfl
  · exact ⟨edge_eqv hRK c2 l1 q₁ q₂ 0 (M K₁ 0) (M K₂ 0) (eq_0w (K₁.C a) hRK hn) (eq_0w (K₂.C a) hRK hn),
      edge_eqv hRK c2 l1 q₁ q₂ 2 (M K₁ 2) (M K₂ 2) (eq_0c (K₁.C a) hRK hn) (eq_0c (K₂.C a) hRK hn)⟩
  · exact ⟨edge_eqv hRK c2 l1 q₁ q₂ 1 (M K₁ 1) (M K₂ 1) (eq_rw (K₁.C a) hRK hn) (eq_rw (K₂.C a) hRK hn),
      edge_eqv hRK c2 l1 q₁ q₂ 1 (M K₁ 1) (M K₂ 1) (eq_rc (K₁.C a) hRK hn) (eq_rc (K₂.C a) hRK hn)⟩

end CellChainIso
end IwahoriModel
end
end
