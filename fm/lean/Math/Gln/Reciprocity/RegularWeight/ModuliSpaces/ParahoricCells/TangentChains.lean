import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.StandardFlag
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.DiscreteValuationCompletion
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.OrdersAndHeight
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ModuliScheme
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HomomorphismBaseChange
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace UnitaryVanishing
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace CellSmoothEtale
open IwahoriModel (AbelianSchemeWithAction IsActionBaseChange)
instance isAlgClosed_residueField_cell (c : AllPlacesAboveLSetting) : IsAlgClosed c.κ := EtaleCohomologyTheory.Trait.cl' (O := c.𝒪) (K := c.Ω)
instance isLocalHom_residueMap_cell (c : AllPlacesAboveLSetting) : IsLocalHom c.sκ := inferInstanceAs (IsLocalHom ((residue c.𝒪).comp c.r))
theorem lZero (c : AllPlacesAboveLSetting) : (c.L.l : c.κ) = 0 := by
  have h1 : (c.L.l : c.O₀) ∈ maximalIdeal c.O₀ := c.ov.1
  have h2 : c.r (c.L.l : c.O₀) ∈ maximalIdeal c.𝒪 := (map_mem_nonunits_iff c.r _).2 h1
  have h3 := (residue_eq_zero_iff _).2 h2
  rwa [map_natCast, map_natCast] at h3
section ring
variable {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
instance noethT [Module.Finite κ M] : IsNoetherianRing (TrivSqZeroExt κ M) := by
  have : Module.Finite κ (TrivSqZeroExt κ M) := Module.Finite.prod
  exact isNoetherian_of_tower κ inferInstance
instance localT : IsLocalRing (TrivSqZeroExt κ M) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  rcases eq_or_ne x.fst 0 with h | h
  · right
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    simp [h]
  · left
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    exact h.isUnit
end ring
variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ}
def chainTransport {T : Type} [CommRing T] {X : FlagLevelScheme c (sJ Jf)} {s s' : c.O₀ →+* T} {z : Sp T ⟶ X.C} (h : s = s')
    (K : IsogenyChainsAtPoint X s z) : IsogenyChainsAtPoint X s' z where
  u := K.u
  hu := h ▸ K.hu
  C := K.C
  rep := h ▸ K.rep
  fr := h ▸ K.fr
theorem admissible_pattern_step_mem {A : c.ι → Finset ℕ × Finset ℕ} (hT : OkT Jf A) (a : c.ι) :
    ∀ b ∈ (A a).1 ∪ (A a).2, b ∈ Jf a ∧ b + 1 ∈ Jf a := by
  intro b hb
  rcases (hT a).2 with ⟨hJ, hu, -⟩ | ⟨i, hi, hJ, hu, -⟩
  · rw [hu, Finset.mem_range] at hb
    rw [hJ]; simp only [jA, Finset.mem_range]; omega
  · rw [hu] at hb
    simp only [Finset.mem_erase, Finset.mem_range] at hb
    rw [hJ]; simp only [jP, jA, Finset.mem_erase, Finset.mem_range]; omega
theorem stepType_at_tangentVector (hD : DK) (hCh : IsogenyChainsExist) (X : FlagLevelScheme c (sJ Jf)) (A : c.ι → Finset ℕ × Finset ℕ) (V : X.C.Opens)
    (hJ : OkJ Jf) (hT : OkT Jf A) (hV : IsCell X A V) (M : Type) [AddCommGroup M] [Module c.κ M] [Module c.κᵐᵒᵖ M]
    [IsCentralScalar c.κ M] [Module.Finite c.κ M] (x : Sp (TrivSqZeroExt c.κ M) ⟶ X.C)
    (hx : x ≫ X.toXL₀.f = spm ((algebraMap c.κ _).comp c.sκ)) (hU : ⊤ ≤ x ⁻¹ᵁ V)
    (K : IsogenyChainsAtPoint X (c.sT (TrivSqZeroExt c.κ M)) x) (a : c.ι) :
    letI := (fsT c.κ M).toAlgebra
    (∀ b ∈ (A a).1, (K.C a).StM c.κ b (b + 1)) ∧ ∀ b ∈ (A a).2, (K.C a).StE c.κ b (b + 1) := by
  let _ := (fsT c.κ M).toAlgebra
  obtain ⟨K', e, -, hC⟩ := (hCh c Jf X (TrivSqZeroExt c.κ M) (c.sT _) hJ).2.1 x K c.κ (fsT c.κ M)
  have hs : (fsT c.κ M).comp (c.sT (TrivSqZeroExt c.κ M)) = c.sκ := RingHom.ext fun y => by simp
  have hx₀ : (spm (fsT c.κ M) ≫ x) ≫ X.toXL₀.f = spm c.sκ := by
    rw [Category.assoc, hx]
    conv_rhs => rw [← hs]
    simp only [UnitaryShimuraModels.spm, Cy.sT, CommRingCat.ofHom_comp, Spec.map_comp]
  have hin : (spm (fsT c.κ M) ≫ x) (closedPoint c.κ) ∈ V := hU (show _ ∈ (⊤ : (Sp _).Opens) from trivial)
  have hH := (hV.2 _ hx₀).1 hin (chainTransport hs K') a
  obtain ⟨ea, hBC⟩ := hC a
  have hTB := hD.stepTypeBaseChange₂ c.D.O c.D.I c.L c.D.g (TrivSqZeroExt c.κ M) c.κ c.κ (fsT c.κ M) (c.w a) c.i.t (Jf a)
    (toAbelianSchemeWithAction K.u) (pcl K.u) (K.C a) (toAbelianSchemeWithAction K'.u) (pcl K'.u) (K'.C a) e ea rfl hBC
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨h1, h2⟩ := admissible_pattern_step_mem hT a b (Finset.mem_union_left _ hb)
    exact ((hTB.2 b h1 (b + 1) h2).2).2 (hH.1 b hb)
  · obtain ⟨h1, h2⟩ := admissible_pattern_step_mem hT a b (Finset.mem_union_right _ hb)
    exact ((hTB.2 b h1 (b + 1) h2).1).2 (hH.2 b hb)
theorem rank_special_fibre_tangent (hK : ModuliProblemHypotheses) (hCh : IsogenyChainsExist) (hJ : OkJ Jf) (X : FlagLevelScheme c (sJ Jf)) (M : Type) [AddCommGroup M] [Module c.κ M] [Module c.κᵐᵒᵖ M]
    [IsCentralScalar c.κ M] [Module.Finite c.κ M] (x : Sp (TrivSqZeroExt c.κ M) ⟶ X.C)
    (hx : x ≫ X.toXL₀.f = spm ((algebraMap c.κ _).comp c.sκ)) (K : IsogenyChainsAtPoint X (c.sT (TrivSqZeroExt c.κ M)) x)
    (X₀ : AbelianSchemeWithAction c.D.O c.κ c.D.g) (e : X₀.X.A ⟶ (toAbelianSchemeWithAction K.u).X.A) (h : IsActionBaseChange (fsT c.κ M) (toAbelianSchemeWithAction K.u) X₀ e) : c.L.HasHeightAndDimension X₀ := by
  obtain ⟨K', e', hN, -⟩ := (hCh c Jf X (TrivSqZeroExt c.κ M) (c.sT _) hJ).2.1 x K c.κ (fsT c.κ M)
  have hs : (fsT c.κ M).comp (c.sT (TrivSqZeroExt c.κ M)) = c.sκ := RingHom.ext fun y => by simp
  have hRk := (hK.objAt c.cx).2.2.2.2.2.2 c.κ c.sκ _ K'.u (chainTransport hs K').hu
  have hB : IsActionBaseChange (fsT c.κ M) (toAbelianSchemeWithAction K.u) (toAbelianSchemeWithAction K'.u) e' := ⟨hN.1, hN.2.1⟩
  obtain ⟨u', hu'⟩ := IwahoriModel.OrderAtPlaceMultiplicativity.exists_hom_of_isActionBaseChange (fsT c.κ M) h hB (Hom.id _)
  have hq0 : IwahoriModel.IsLinearQuasiInvertible (Hom.id (toAbelianSchemeWithAction K.u).X) :=
    ⟨fun b => by rw [Hom.comp_id, Hom.id_comp], Hom.id _, 1, one_pos, by rw [Hom.comp_id, one_smul]⟩
  have hq := IwahoriModel.OrderAtPlaceMultiplicativity.isLinearQuasiInvertible_of_isActionBaseChange (fsT c.κ M) h hB hu' hq0
  exact ((hK.rkCalc c.D.O c.D.I c.L c.D.g c.κ (lZero c) (toAbelianSchemeWithAction K'.u)).2 hRk).2.1 X₀ u' hq
section eqFam
variable {M : Type} [AddCommGroup M] [Module c.κ M] [Module c.κᵐᵒᵖ M] [IsCentralScalar c.κ M] [Module.Finite c.κ M]
theorem pairing_polarisationClass_baseChange {T T' : Type} [CommRing T] [CommRing T'] [IsNoetherianRing T'] {σ : T →+* T'} {u : NaiveModuliObject c.i T} {v : NaiveModuliObject c.i T'}
    {e : v.X.A ⟶ u.X.A} (h : IsBaseChangeUpToLocallyTrivial σ u v e) {S : SmallScheme₄} {t : S ⟶ Sp T'} (x y : v.X.Pt t) :
    _root_.UnitaryShimuraModels.Cl.bil (pcl v) x y = _root_.UnitaryShimuraModels.Cl.bil (_root_.UnitaryShimuraModels.Cl.pbc e (pcl u)) x y := by
  have sc := (_root_.UnitaryShimuraModels.Done.clCalc T' c.D.g c.D.g v.X v.X).2.1 _ _
    (_root_.UnitaryShimuraModels.Cl.invertible_pullback _ u.u.pol_isInvertible) v.u.pol_isInvertible h.2.2.1
  have := (_root_.UnitaryShimuraModels.Cl.sameCl_iff (_root_.UnitaryShimuraModels.Cl.invertible_pullback _ u.u.pol_isInvertible) v.u.pol_isInvertible).1 sc S t x y
  exact this.symm
theorem constant_baseChange_multiplier_one {u : NaiveModuliObject c.i (TrivSqZeroExt c.κ M)} {v v' : NaiveModuliObject c.i (DualNumber c.κ)} {l : M →ₗ[c.κ] c.κ}
    {e : v.X.A ⟶ u.X.A} {e' : v'.X.A ⟶ u.X.A} (h : IsBaseChangeUpToLocallyTrivial (alT l) u v e) (h' : IsBaseChangeUpToLocallyTrivial (alT (0 : M →ₗ[c.κ] c.κ)) u v' e')
    {θ : Hom v.X v'.X} (hθ : CstBy (X := toAbelianSchemeWithAction u) (X₁ := toAbelianSchemeWithAction v) (X₂ := toAbelianSchemeWithAction v') (pcl u) e e' θ) : IwahoriModel.Mult (pcl v) (pcl v') θ 1 := by
  intro S t x y
  rw [pairing_polarisationClass_baseChange h' (Hom.app θ t x) (Hom.app θ t y), pairing_polarisationClass_baseChange h x y]
  exact hθ.2.2.1 S t x y
theorem ptEq {T T' : Type} [CommRing T] [CommRing T'] {g : ℕ} {A : AbS T g} {B : AbS T' g} {e : B.A ⟶ A.A}
    {σ : T →+* T'} (x : A.Pt (𝟙 _)) (y : B.Pt (𝟙 _)) (h : y.1 ≫ e = spm σ ≫ x.1) : y.1 ≫ e = (y.1 ≫ e ≫ A.f) ≫ x.1 := by
  rw [reassoc_of% h, h, x.2, Category.comp_id]
theorem constant_baseChange_level_compat (hK : ModuliProblemHypotheses) {u : NaiveModuliObject c.i (TrivSqZeroExt c.κ M)} {v v' : NaiveModuliObject c.i (DualNumber c.κ)} {l : M →ₗ[c.κ] c.κ}
    {e : v.X.A ⟶ u.X.A} {e' : v'.X.A ⟶ u.X.A} (h : IsBaseChangeUpToLocallyTrivial (alT l) u v e) (h' : IsBaseChangeUpToLocallyTrivial (alT (0 : M →ₗ[c.κ] c.κ)) u v' e')
    {θ : Hom v.X v'.X} (hθ : CstBy (X := toAbelianSchemeWithAction u) (X₁ := toAbelianSchemeWithAction v) (X₂ := toAbelianSchemeWithAction v') (pcl u) e e' θ) : Lvl (c.L.l ^ 0) v v' (c.L.l ^ 0 • θ) := by
  have hch : CharP c.κ c.L.l := (CharP.charP_iff_prime_eq_zero c.L.prime).2 (lZero c)
  have hn0 : (c.i.n : c.κ) ≠ 0 := fun h0 => c.hn ((CharP.cast_eq_zero_iff c.κ c.L.l _).1 h0)
  have hm0 : (c.i.m : c.κ) ≠ 0 := fun h0 => c.hm ((CharP.cast_eq_zero_iff c.κ c.L.l _).1 h0)
  rw [pow_zero, one_smul]
  refine ⟨fun j => ?_, fun s => ?_⟩
  · rw [one_smul]
    have e1 := h.2.2.2.1 j
    have e2 := h'.2.2.2.1 j
    refine hθ.2.2.2.2 c.i.n (show u.X.Pt (𝟙 _) from u.u.P j) _ _ hn0 (u.u.P_torsion j) ?_ ?_
    · exact ptEq _ _ e1
    · exact ptEq _ _ e2
  · rw [one_smul]
    have e1 := h.2.2.2.2 s
    have e2 := h'.2.2.2.2 s
    refine hθ.2.2.2.2 c.i.m (u.Q s) _ _ hm0 (u.Q_tors s) ?_ ?_
    · exact ptEq _ _ e1
    · exact ptEq _ _ e2
theorem constant_baseChange_chains_equiv (hK : ModuliProblemHypotheses) (hD : DK) {X : FlagLevelScheme c (sJ Jf)} {x : Sp (TrivSqZeroExt c.κ M) ⟶ X.C}
    {s₁ s₂ : c.O₀ →+* DualNumber c.κ} {z₁ z₂ : Sp (DualNumber c.κ) ⟶ X.C} (K : IsogenyChainsAtPoint X (c.sT (TrivSqZeroExt c.κ M)) x)
    (K₁ : IsogenyChainsAtPoint X s₁ z₁) (K₂ : IsogenyChainsAtPoint X s₂ z₂) (l : M →ₗ[c.κ] c.κ) (e₁ : K₁.u.X.A ⟶ K.u.X.A) (e₂ : K₂.u.X.A ⟶ K.u.X.A)
    (hN₁ : IsBaseChangeUpToLocallyTrivial (alT l) K.u K₁.u e₁) (hN₂ : IsBaseChangeUpToLocallyTrivial (alT (0 : M →ₗ[c.κ] c.κ)) K.u K₂.u e₂)
    (hC₁ : ∀ a, ∃ ea, (K.C a).IsChainBaseChange (alT l) (K₁.C a) e₁ ea) (hC₂ : ∀ a, ∃ ea, (K.C a).IsChainBaseChange (alT 0) (K₂.C a) e₂ ea)
    (θ : Hom K₁.u.X K₂.u.X)
    (hθ : CstBy (X := toAbelianSchemeWithAction K.u) (X₁ := toAbelianSchemeWithAction K₁.u) (X₂ := toAbelianSchemeWithAction K₂.u) (pcl K.u) e₁ e₂ θ)
    (h₂ : ∀ a, ∀ b ∈ Jf a, UnitaryVanishing.Cst ((K.C a).y b).Y ((K.C a).y b).c l) :
    ∀ y ∈ sJ Jf, c.L.Eqv (c.w y.1) (X := toAbelianSchemeWithAction K₁.u) (Y₁ := ((K₁.C y.1).y y.2).Y) (Y₂ := ((K₂.C y.1).y y.2).Y)
      ((K₁.C y.1).y y.2).f (Hom.comp ((K₂.C y.1).y y.2).f θ) := by
  intro y hy
  obtain ⟨ea₁, hB₁⟩ := hC₁ y.1
  obtain ⟨ea₂, hB₂⟩ := hC₂ y.1
  have hb : y.2 ∈ Jf y.1 := hy.2.2
  obtain ⟨o₁, -, h₁f⟩ := hB₁.2.2 y.2 hb
  obtain ⟨o₂, -, h₂f⟩ := hB₂.2.2 y.2 hb
  obtain ⟨θ', hθ'⟩ := h₂ y.1 y.2 hb _ _ _ _ o₁ o₂
  have hcomm := (hD.smC c.D.O c.D.I c.L c.D.g c.κ M (lZero c) l (toAbelianSchemeWithAction K.u) (pcl K.u)).2.2 _ _
    ((K.C y.1).y y.2).f _ _ _ _ _ _ _ _ θ θ' _ _ ⟨hN₁.1, hN₁.2.1⟩ ⟨hN₂.1, hN₂.2.1⟩ o₁ o₂ hθ hθ' h₁f h₂f
  rw [← hcomm]
  haveI := hθ'.1
  obtain ⟨ψ, hψ⟩ := UnitaryShimuraModels.Lvc.exists_inv θ'
  refine ⟨⟨1, θ', IwahoriModel.PlacesAboveResidueChar.unitAt_one₂ c.L _, ?_⟩, ⟨1, ψ, IwahoriModel.PlacesAboveResidueChar.unitAt_one₂ c.L _, ?_⟩⟩
  · rw [IwahoriModel.OrderActionQuasiInverse.act_one, Hom.comp_id]
  · rw [IwahoriModel.OrderActionQuasiInverse.act_one, Hom.comp_id]
    apply Hom.ext'
    show _ = (Hom.m ((K₁.C y.1).y y.2).f ≫ Hom.m θ') ≫ Hom.m ψ
    rw [hψ, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
end eqFam
theorem eqFam (hK : ModuliProblemHypotheses) (hD : DK) (hCh : IsogenyChainsExist) (X : FlagLevelScheme c (sJ Jf)) (hJ : OkJ Jf) (M : Type) [AddCommGroup M]
    [Module c.κ M] [Module c.κᵐᵒᵖ M] [IsCentralScalar c.κ M] [Module.Finite c.κ M] (x : Sp (TrivSqZeroExt c.κ M) ⟶ X.C)
    (K : IsogenyChainsAtPoint X (c.sT (TrivSqZeroExt c.κ M)) x) (l : M →ₗ[c.κ] c.κ) (h₁ : UnitaryVanishing.Cst (toAbelianSchemeWithAction K.u) (pcl K.u) l)
    (h₂ : ∀ a, ∀ b ∈ Jf a, UnitaryVanishing.Cst ((K.C a).y b).Y ((K.C a).y b).c l) :
    spm (alT l) ≫ x = spm (alT (0 : M →ₗ[c.κ] c.κ)) ≫ x := by
  obtain ⟨K₁, e₁, hN₁, hC₁⟩ := (hCh c Jf X (TrivSqZeroExt c.κ M) (c.sT _) hJ).2.1 x K (DualNumber c.κ) (alT l)
  obtain ⟨K₂, e₂, hN₂, hC₂⟩ := (hCh c Jf X (TrivSqZeroExt c.κ M) (c.sT _) hJ).2.1 x K (DualNumber c.κ)
    (alT (0 : M →ₗ[c.κ] c.κ))
  have hs₁ : (alT l).comp (c.sT (TrivSqZeroExt c.κ M)) = c.sT (DualNumber c.κ) := RingHom.ext fun y => by simp
  have hs₂ : (alT (0 : M →ₗ[c.κ] c.κ)).comp (c.sT (TrivSqZeroExt c.κ M)) = c.sT (DualNumber c.κ) :=
    RingHom.ext fun y => by simp
  obtain ⟨θ, hθ⟩ := h₁ (toAbelianSchemeWithAction K₁.u) (toAbelianSchemeWithAction K₂.u) e₁ e₂ ⟨hN₁.1, hN₁.2.1⟩ ⟨hN₂.1, hN₂.2.1⟩
  exact (hCh c Jf X (DualNumber c.κ) (c.sT _) hJ).2.2 _ _ (chainTransport hs₁ K₁) (chainTransport hs₂ K₂) θ 0 hθ.1 hθ.2.1
    (constant_baseChange_multiplier_one hN₁ hN₂ hθ) (constant_baseChange_level_compat hK hN₁ hN₂ hθ) (constant_baseChange_chains_equiv hK hD K K₁ K₂ l e₁ e₂ hN₁ hN₂ hC₁ hC₂ θ hθ h₂)
theorem famEq (hK : ModuliProblemHypotheses) (hD : DK) (hCh : IsogenyChainsExist) (X : FlagLevelScheme c (sJ Jf)) (A : c.ι → Finset ℕ × Finset ℕ) (V : X.C.Opens)
    (hJ : OkJ Jf) (hT : OkT Jf A) (hV : IsCell X A V) (M : Type) [AddCommGroup M] [Module c.κ M] [Module c.κᵐᵒᵖ M]
    [IsCentralScalar c.κ M] [Module.Finite c.κ M] (x : Sp (TrivSqZeroExt c.κ M) ⟶ X.C)
    (hx : x ≫ X.toXL₀.f = spm ((algebraMap c.κ _).comp c.sκ)) (hU : ⊤ ≤ x ⁻¹ᵁ V)
    (K : IsogenyChainsAtPoint X (c.sT (TrivSqZeroExt c.κ M)) x) :
    ∃ Φ : Fam c.L c.i.t (toAbelianSchemeWithAction K.u) (pcl K.u) c.ι,
      (∀ l : M →ₗ[c.κ] c.κ, Φ.Cst l → spm (alT l) ≫ x = spm (alT (0 : M →ₗ[c.κ] c.κ)) ≫ x) ∧
      ((∀ a, Jf a = jA ∧ (A a).1 = Finset.range Rank.r) →
        ∀ v, letI := (fsT c.κ M).toAlgebra; (Φ.C v).HasMultiplicativeSteps c.κ (Finset.range Rank.r)) := by
  let _ := (fsT c.κ M).toAlgebra
  obtain ⟨E₀, hE₀, -⟩ := hD.frEx c.k c.D c.L c.O₀ c.s₀ c.ov c.ok.2.2
  have hty := stepType_at_tangentVector hD hCh X A V hJ hT hV M x hx hU K
  have hgood : ∀ a, (K.C a).Good c.κ := by
    intro a
    obtain ⟨hm, he⟩ := hty a
    rcases (hT a).2 with ⟨hJa, hu, hc⟩ | ⟨i, hi, hJa, hu, hc⟩
    · refine Or.inl ⟨(A a).1, hJa, hu ▸ Finset.subset_union_left, hc, fun b hb => ⟨hm b, fun h => he b ?_⟩⟩
      have : b ∈ (A a).1 ∪ (A a).2 := by rw [hu]; simpa using hb
      exact (Finset.mem_union.1 this).resolve_left h
    · have hsub : (A a).1 ⊆ ((Finset.range (2 * Rank.r)).erase i).erase (i + 1) := hu ▸ Finset.subset_union_left
      refine Or.inr ⟨i, (A a).1, hJa, hi, fun b hb => ?_, fun h => ?_, fun h => ?_, hc,
        fun b hb hbi hbi1 => ⟨hm b, fun h => he b ?_⟩⟩
      · have := hsub hb; simp only [Finset.mem_erase, Finset.mem_range] at this; simp only [Finset.mem_range]; omega
      · have := hsub h; simp at this
      · have := hsub h; simp at this
      · have : b ∈ (A a).1 ∪ (A a).2 := by rw [hu]; simp only [Finset.mem_erase, Finset.mem_range]; omega
        exact (Finset.mem_union.1 this).resolve_left h
  let Φ : Fam c.L c.i.t (toAbelianSchemeWithAction K.u) (pcl K.u) c.ι :=
    { w := c.w
      all := c.rep
      J := Jf
      C := K.C
      E := E₀.map (c.sT _)
      fr := K.fr E₀ hE₀
      rk := fun X₀ e h => rank_special_fibre_tangent hK hCh hJ X M x hx K X₀ e h
      good := hgood }
  refine ⟨Φ, fun l hl => eqFam hK hD hCh X hJ M x K l hl.1 hl.2, fun hw v => ?_⟩
  obtain ⟨hm, he⟩ := hty v
  obtain ⟨hJv, hAv⟩ := hw v
  rcases (hT v).2 with ⟨-, hu, -⟩ | ⟨i, -, -, -, hc⟩
  · refine ⟨hJv, Finset.range_subset_range.2 (by omega), by simp, fun b hb => ⟨fun h => hm b (hAv ▸ h), fun h => he b ?_⟩⟩
    have : b ∈ (A v).1 ∪ (A v).2 := by rw [hu]; simpa using hb
    exact (Finset.mem_union.1 this).resolve_left (hAv ▸ h)
  · rw [hAv, Finset.card_range] at hc; omega
end CellSmoothEtale
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace UnitaryVanishing
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace CellSmoothEtale
open IwahoriModel (AbelianSchemeWithAction IsActionBaseChange)
section tors
variable {κ : Type} [Field κ]
abbrev dualNumberRetraction₂ (κ : Type) [Field κ] : TrivSqZeroExt κ κ →+* TrivSqZeroExt κ κ :=
  (TrivSqZeroExt.map (0 : κ →ₗ[κ] κ)).toRingHom
theorem dualNumberRetraction_comp_inl : (dualNumberRetraction₂ κ).comp (inT κ κ) = inT κ κ := RingHom.ext fun y => by
  ext <;> simp
theorem field_point_comp_dualNumberRetraction (k : Type) [Field k] (w : Sp k ⟶ Sp (TrivSqZeroExt κ κ)) : w ≫ spm (dualNumberRetraction₂ κ) = w := by
  rw [← Spec.map_preimage w]
  simp only [UnitaryShimuraModels.spm]
  rw [← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun y => ?_)
  have e : y = TrivSqZeroExt.inl y.fst + TrivSqZeroExt.inr y.snd := (TrivSqZeroExt.inl_fst_add_inr_snd_eq y).symm
  have hn : (Spec.preimage w).hom (TrivSqZeroExt.inr y.snd) = 0 := by
    apply pow_eq_zero_iff (two_ne_zero) |>.1
    rw [← map_pow, pow_two, TrivSqZeroExt.inr_mul_inr, map_zero]
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_ofHom]
  conv_rhs => rw [e]
  rw [map_add, hn, add_zero]
  congr 1
  ext <;> simp
theorem torsCst {g : ℕ} (Y : AbS κ g) (N : ℕ) (hN : (N : κ) ≠ 0) (z : Y.Pt (spm (inT κ κ))) (hz : N • z = 0) :
    spm (dualNumberRetraction₂ κ) ≫ z.1 = z.1 := by
  have h : spm (dualNumberRetraction₂ κ) ≫ spm (inT κ κ) = spm (inT κ κ) := by
    simp only [UnitaryShimuraModels.spm, ← Spec.map_comp, ← CommRingCat.ofHom_comp, dualNumberRetraction_comp_inl]
  set z' : Y.Pt (spm (inT κ κ)) := Pt.res Y (spm (dualNumberRetraction₂ κ)) h z
  have hd : N • (z - z' : Y.Pt (spm (inT κ κ))) = 0 := by rw [smul_sub, hz, ← map_nsmul, hz, map_zero, sub_zero]
  have hNp : 0 < N := Nat.pos_of_ne_zero fun h0 => hN (by rw [h0, Nat.cast_zero])
  have h0 := UnitaryShimuraModels.Hf.tors_zero Y N hNp (Ne.isUnit hN) (z - z') hd fun k _ _ w => by
    rw [map_sub]
    refine (sub_eq_zero (a := Pt.res Y w rfl z) (b := Pt.res Y w rfl z')).2 (Subtype.ext ?_)
    simp only [z', Pt.res_val]
    rw [← Category.assoc, field_point_comp_dualNumberRetraction]
  have := congrArg Subtype.val ((sub_eq_zero (a := z) (b := z')).1 h0)
  simp only [z', Pt.res_val] at this
  exact this.symm
end tors
theorem specMap_comp_specMap₁₅ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    spm g ≫ spm f = spm (g.comp f) := by
  simp only [UnitaryShimuraModels.spm, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ}
theorem cstId (hK : ModuliProblemHypotheses) (X : FlagLevelScheme c (sJ Jf)) (x : Sp (TrivSqZeroExt c.κ c.κ) ⟶ X.C)
    (K : IsogenyChainsAtPoint X (c.sT (TrivSqZeroExt c.κ c.κ)) x)
    (hc : spm (TrivSqZeroExt.map (0 : c.κ →ₗ[c.κ] c.κ)).toRingHom ≫ x ≫ X.π = x ≫ X.π) :
    UnitaryVanishing.Cst (toAbelianSchemeWithAction K.u) (pcl K.u) (LinearMap.id : c.κ →ₗ[c.κ] c.κ) := by
  have hob := hK.objAt c.cx
  have hpf : (x ≫ X.π) ≫ c.S.f = spm (c.sT (TrivSqZeroExt c.κ c.κ)) := hob.2.1 _ _ _ K.u K.hu
  have hs0 : (fsT c.κ c.κ).comp (c.sT (TrivSqZeroExt c.κ c.κ)) = c.sκ := RingHom.ext fun y => by simp
  obtain ⟨u₀, hu₀⟩ := hob.1 c.κ c.sκ (spm (fsT c.κ c.κ) ≫ x ≫ X.π) (by rw [Category.assoc, hpf, specMap_comp_specMap₁₅, hs0])
  have hsg : (inT c.κ c.κ).comp (fsT c.κ c.κ) = dualNumberRetraction₂ c.κ := RingHom.ext fun y => by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
  have hpt : spm (inT c.κ c.κ) ≫ spm (fsT c.κ c.κ) ≫ x ≫ X.π = x ≫ X.π := by
    rw [← Category.assoc, specMap_comp_specMap₁₅, hsg]; exact hc
  obtain ⟨g₁, hg₁⟩ := (hob.2.2.1 c.κ (TrivSqZeroExt c.κ c.κ) c.sκ (inT c.κ c.κ) _ u₀ K.u hu₀).1 (by rw [hpt]; exact K.hu)
  intro X₁ X₂ e₁ e₂ h₁ h₂
  have q₁ : (alT (LinearMap.id : c.κ →ₗ[c.κ] c.κ)).comp (inT c.κ c.κ) = algebraMap c.κ (DualNumber c.κ) :=
    RingHom.ext fun y => by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
  have q₂ : (alT (0 : c.κ →ₗ[c.κ] c.κ)).comp (inT c.κ c.κ) = algebraMap c.κ (DualNumber c.κ) :=
    RingHom.ext fun y => by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
  have o₁ : IsActionBaseChange (algebraMap c.κ (DualNumber c.κ)) (toAbelianSchemeWithAction u₀) X₁ (e₁ ≫ g₁) := by
    rw [← q₁]
    exact ⟨UnitaryShimuraModels.AbS.IsBC.comp hg₁.1 h₁.bc, fun b => by
      rw [← Category.assoc, h₁.lin b, Category.assoc, hg₁.2.1 b, Category.assoc]⟩
  have o₂ : IsActionBaseChange (algebraMap c.κ (DualNumber c.κ)) (toAbelianSchemeWithAction u₀) X₂ (e₂ ≫ g₁) := by
    rw [← q₂]
    exact ⟨UnitaryShimuraModels.AbS.IsBC.comp hg₁.1 h₂.bc, fun b => by
      rw [← Category.assoc, h₂.lin b, Category.assoc, hg₁.2.1 b, Category.assoc]⟩
  obtain ⟨θ, hθ⟩ := IwahoriModel.OrderAtPlaceMultiplicativity.exists_hom_of_isActionBaseChange _ o₁ o₂ (Hom.id _)
  obtain ⟨θ', hθ'⟩ := IwahoriModel.OrderAtPlaceMultiplicativity.exists_hom_of_isActionBaseChange _ o₂ o₁ (Hom.id _)
  have hθn : Hom.m θ ≫ e₂ ≫ g₁ = e₁ ≫ g₁ := by rw [hθ]; exact Category.comp_id _
  have hidm : ∀ {Z : AbelianSchemeWithAction c.D.O (DualNumber c.κ) c.D.g} {b : Z.X.A ⟶ u₀.X.A},
      Hom.m (Hom.id Z.X) ≫ b = b ≫ Hom.m (Hom.id (toAbelianSchemeWithAction u₀).X) := fun {Z b} =>
    (Category.id_comp b).trans (Category.comp_id b).symm
  have c₁ : Hom.comp θ' θ = Hom.id _ := by
    have := IwahoriModel.OrderAtPlaceMultiplicativity.hom_comp_commute_baseChange hθ hθ'
    rw [Hom.comp_id] at this
    exact IwahoriModel.OrderAtPlaceMultiplicativity.hom_ext_of_isActionBaseChange _ o₁ o₁ this hidm
  have c₂ : Hom.comp θ θ' = Hom.id _ := by
    have := IwahoriModel.OrderAtPlaceMultiplicativity.hom_comp_commute_baseChange hθ' hθ
    rw [Hom.comp_id] at this
    exact IwahoriModel.OrderAtPlaceMultiplicativity.hom_ext_of_isActionBaseChange _ o₂ o₂ this hidm
  refine ⟨θ, ⟨Hom.m θ', congrArg Hom.m c₁, congrArg Hom.m c₂⟩,
    IwahoriModel.DivisibilityAtPlaceDescent.orderLinear_baseChange o₁ o₂ hθ (fun b => by rw [Hom.comp_id, Hom.id_comp]), ?_, ?_, ?_⟩
  ·
    have hbu : ∀ (S : SmallScheme₄) (t : S ⟶ Sp (TrivSqZeroExt c.κ c.κ)) (a b : K.u.X.Pt t),
        _root_.UnitaryShimuraModels.Cl.bil (pcl K.u) a b = _root_.UnitaryShimuraModels.Cl.bil (_root_.UnitaryShimuraModels.Cl.pbc g₁ (pcl u₀)) a b :=
      fun S t a b => pairing_polarisationClass_baseChange hg₁ a b
    have hbe : ∀ {Z : AbelianSchemeWithAction c.D.O (DualNumber c.κ) c.D.g} {l : c.κ →ₗ[c.κ] c.κ} {e : Z.X.A ⟶ K.u.X.A},
        IsActionBaseChange (alT l) (toAbelianSchemeWithAction K.u) Z e → ∀ (S : SmallScheme₄) (t : S ⟶ Sp (DualNumber c.κ)) (a b : Z.X.Pt t),
        _root_.UnitaryShimuraModels.Cl.bil (_root_.UnitaryShimuraModels.Cl.pbc e (pcl K.u)) a b = _root_.UnitaryShimuraModels.Cl.bil (_root_.UnitaryShimuraModels.Cl.pbc (e ≫ g₁) (pcl u₀)) a b := by
      intro Z l e he S t a b
      rw [← _root_.UnitaryShimuraModels.Cl.picPullback_comp, UnitaryShimuraModels.Obj.pairing_pushforwardPoint he.bc _ t _ rfl, UnitaryShimuraModels.Obj.pairing_pushforwardPoint he.bc _ t _ rfl, hbu]
    have hm := IwahoriModel.DivisibilityAtPlaceDescent.multiplier_baseChange o₁.bc o₂.bc hθ (c := pcl u₀) (c' := pcl u₀) (m := 1) (fun S s a b => by
      rw [one_smul]; rfl)
    intro S s a b
    rw [hbe h₂, hbe h₁]
    exact hm S s a b
  ·
    intro X₀ a ha
    have key : spm (fsT c.κ c.κ) ≫ spm (alT (0 : c.κ →ₗ[c.κ] c.κ)) =
        spm (fsT c.κ c.κ) ≫ spm (alT (LinearMap.id : c.κ →ₗ[c.κ] c.κ)) := by
      rw [specMap_comp_specMap₁₅, specMap_comp_specMap₁₅]; congr 1
    apply hg₁.1.pb.hom_ext
    · simp only [Category.assoc]; rw [hθn]
    · simp only [Category.assoc]
      rw [h₂.bc.pb.w, h₁.bc.pb.w, ← Category.assoc (Hom.m θ), Hom.over θ, ← Category.assoc a, ha.bc.pb.w,
        ← Category.assoc a, ha.bc.pb.w, Category.assoc, Category.assoc, key]
  ·
    intro N y y₁ y₂ hN hy hy₁ hy₂
    have eq1 : y₁.1 ≫ e₁ = spm (alT (LinearMap.id : c.κ →ₗ[c.κ] c.κ)) ≫ y.1 := by
      rw [hy₁, h₁.bc.pb.w, ← Category.assoc, y₁.2, Category.id_comp]
    have eq2 : y₂.1 ≫ e₂ = spm (alT (0 : c.κ →ₗ[c.κ] c.κ)) ≫ y.1 := by
      rw [hy₂, h₂.bc.pb.w, ← Category.assoc, y₂.2, Category.id_comp]
    set z := UnitaryShimuraModels.Obj.pu hg₁.1 (𝟙 _) (spm (inT c.κ c.κ)) (Category.id_comp _) y
    have hz : N • z = 0 := by rw [← map_nsmul, hy, map_zero]
    have hcst : spm (dualNumberRetraction₂ c.κ) ≫ y.1 ≫ g₁ = y.1 ≫ g₁ := torsCst u₀.X N hN z hz
    have key2 : spm (alT (LinearMap.id : c.κ →ₗ[c.κ] c.κ)) ≫ spm (dualNumberRetraction₂ c.κ) =
        spm (alT (0 : c.κ →ₗ[c.κ] c.κ)) ≫ spm (dualNumberRetraction₂ c.κ) := by
      rw [specMap_comp_specMap₁₅, specMap_comp_specMap₁₅]; congr 1; exact RingHom.ext fun y => by ext <;> simp
    apply Subtype.ext
    rw [Hom.app_val]
    apply h₂.bc.pb.hom_ext
    · rw [eq2]
      apply hg₁.1.pb.hom_ext
      · simp only [Category.assoc]
        rw [hθn, ← Category.assoc y₁.1, eq1, Category.assoc, ← hcst, ← Category.assoc, ← Category.assoc, key2]
        simp only [Category.assoc]
      · simp only [Category.assoc]
        rw [h₂.bc.pb.w, ← Category.assoc (Hom.m θ), Hom.over θ, ← Category.assoc y₁.1, y₁.2, y.2,
          Category.id_comp, Category.comp_id]
    · rw [Category.assoc, Hom.over θ, y₁.2, y₂.2]
end CellSmoothEtale
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace UnitaryVanishing
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace CellSmoothEtale
variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ}
theorem exists_tangent_functional_cell (hK : ModuliProblemHypotheses) (hD : DK) (hCh : IsogenyChainsExist) (X : FlagLevelScheme c (sJ Jf)) (A : c.ι → Finset ℕ × Finset ℕ) (V : X.C.Opens)
    (hJ : OkJ Jf) (hT : OkT Jf A) (hV : IsCell X A V) (M : Type) [AddCommGroup M] [Module c.κ M] [Module c.κᵐᵒᵖ M]
    [IsCentralScalar c.κ M] [Module.Finite c.κ M] (x : Sp (TrivSqZeroExt c.κ M) ⟶ X.C)
    (hx : x ≫ X.toXL₀.f = spm ((algebraMap c.κ _).comp c.sκ)) (hU : ⊤ ≤ x ⁻¹ᵁ V) (hM : c.dm < Module.finrank c.κ M) :
    ∃ l : M →ₗ[c.κ] c.κ, l ≠ 0 ∧ spm (TrivSqZeroExt.map l).toRingHom ≫ x =
      spm (TrivSqZeroExt.map (0 : M →ₗ[c.κ] c.κ)).toRingHom ≫ x := by
  obtain ⟨K⟩ := (hCh c Jf X (TrivSqZeroExt c.κ M) (c.sT _) hJ).1 x hx
  obtain ⟨Φ, hΦ, -⟩ := famEq hK hD hCh X A V hJ hT hV M x hx hU K
  obtain ⟨l, hl0, hl⟩ := hD.smP c.D.O c.D.I c.L c.D.g c.κ M (lZero c) c.i.t (toAbelianSchemeWithAction K.u) (pcl K.u) c.ι Φ c.ht
    (by rw [← c.hdm]; exact hM)
  exact ⟨l, hl0, hΦ l hl⟩
theorem etPt (hK : ModuliProblemHypotheses) (hD : DK) (hCh : IsogenyChainsExist) (X : FlagLevelScheme c (sJ Jf)) (A : c.ι → Finset ℕ × Finset ℕ) (V : X.C.Opens)
    (hJ : OkJ Jf) (hT : OkT Jf A) (hV : IsCell X A V) (hw : ∀ a, Jf a = jA ∧ (A a).1 = Finset.range Rank.r)
    (z : Sp (TrivSqZeroExt c.κ c.κ) ⟶ X.C) (hz : z ≫ X.toXL₀.f = spm ((algebraMap c.κ _).comp c.sκ))
    (hU : ⊤ ≤ z ⁻¹ᵁ V)
    (hc : spm (TrivSqZeroExt.map (0 : c.κ →ₗ[c.κ] c.κ)).toRingHom ≫ z ≫ X.π = z ≫ X.π) :
    spm (TrivSqZeroExt.map (0 : c.κ →ₗ[c.κ] c.κ)).toRingHom ≫ z = z := by
  obtain ⟨K⟩ := (hCh c Jf X (TrivSqZeroExt c.κ c.κ) (c.sT _) hJ).1 z hz
  obtain ⟨Φ, hΦ, hW⟩ := famEq hK hD hCh X A V hJ hT hV c.κ z hz hU K
  have h := hD.smE c.D.O c.D.I c.L c.D.g c.κ c.κ (lZero c) c.i.t (toAbelianSchemeWithAction K.u) (pcl K.u) c.ι Φ LinearMap.id c.ht
    (hW hw) (cstId hK X z K hc)
  have e := hΦ _ h
  have hid : (TrivSqZeroExt.map (LinearMap.id : c.κ →ₗ[c.κ] c.κ)).toRingHom = RingHom.id _ := by
    ext y <;> simp
  rw [← e]
  show spm (TrivSqZeroExt.map (LinearMap.id : c.κ →ₗ[c.κ] c.κ)).toRingHom ≫ z = z
  rw [hid]
  simp [UnitaryShimuraModels.spm]
end CellSmoothEtale
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace UnitaryVanishing
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace CellSmoothEtale
variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ}
theorem genFib (X : FlagLevelScheme c (sJ Jf)) : ∃ (S : SmallScheme₄) (fS : S ⟶ Sp (FractionRing c.O₀)) (j : S ⟶ X.C),
    SmoothOfRelativeDimension c.dm fS ∧ IsPullback j fS X.toXL₀.f (spm (algebraMap c.O₀ (FractionRing c.O₀))) := by
  have hse := IsPullback.of_hasPullback c.S.f (spm (algebraMap c.O₀ (FractionRing c.O₀)))
  have hC := IsPullback.of_hasPullback X.π (pullback.fst c.S.f (spm (algebraMap c.O₀ (FractionRing c.O₀))))
  have het := X.et (FractionRing c.O₀) (algebraMap c.O₀ (FractionRing c.O₀)) _ _ _ _ _ _
    (IsFractionRing.injective c.O₀ (FractionRing c.O₀)) hse hC
  have h0 : SmoothOfRelativeDimension 0 (pullback.snd X.π (pullback.fst c.S.f
      (spm (algebraMap c.O₀ (FractionRing c.O₀))))) :=
    (Etale.iff_smoothOfRelativeDimension_zero _).1 het.2
  have h1 : SmoothOfRelativeDimension c.dm (pullback.snd c.S.f (spm (algebraMap c.O₀ (FractionRing c.O₀)))) :=
    haveI := smoothOfRelativeDimension_isStableUnderBaseChange c.dm
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension c.dm) hse c.sm
  refine ⟨_, _, _, ?_, hC.paste_vert hse⟩
  simpa using smoothOfRelativeDimension_comp 0 c.dm _ _
theorem locallyOfFiniteType_cellModel (X : FlagLevelScheme c (sJ Jf)) : LocallyOfFiniteType X.toXL₀.f := by
  have := X.isProperProj
  have : LocallyOfFiniteType X.π := inferInstance
  have : Smooth c.S.f := SmoothOfRelativeDimension.smooth c.dm c.S.f
  have : LocallyOfFiniteType c.S.f := inferInstance
  exact inferInstanceAs (LocallyOfFiniteType (X.π ≫ c.S.f))
theorem cell_smoothOfRelativeDimension (hK : ModuliProblemHypotheses) (hD : DK) (hCh : IsogenyChainsExist) (X : FlagLevelScheme c (sJ Jf)) (A : c.ι → Finset ℕ × Finset ℕ) (V : X.C.Opens)
    (hJ : OkJ Jf) (hT : OkT Jf A) (hV : IsCell X A V) : SmoothOfRelativeDimension c.dm (V.ι ≫ X.toXL₀.f) := by
  obtain ⟨S, fS, j, hS, hsq⟩ := genFib X
  have := X.flat
  have := locallyOfFiniteType_cellModel X
  exact hD.degreeSmoothOfTangentBound c.O₀ (FractionRing c.O₀) c.κ c.sκ c.dm X.C S X.toXL₀.f fS j V hsq
    (fun M _ _ _ _ _ x hx hU hM => exists_tangent_functional_cell hK hD hCh X A V hJ hT hV M x hx hU hM)
theorem etCell (hK : ModuliProblemHypotheses) (hD : DK) (hCh : IsogenyChainsExist) (X : FlagLevelScheme c (sJ Jf)) (A : c.ι → Finset ℕ × Finset ℕ) (V : X.C.Opens)
    (hJ : OkJ Jf) (hT : OkT Jf A) (hV : IsCell X A V) (hw : ∀ a, Jf a = jA ∧ (A a).1 = Finset.range Rank.r)
    (Ys : SmallScheme₄) (e : Ys ⟶ V) (π' : Ys ⟶ c.A.Xs) (hsq : IsPullback e π' (V.ι ≫ X.π) c.toCy.ia) : Etale π' := by
  have h1 := cell_smoothOfRelativeDimension hK hD hCh X A V hJ hT hV
  have := smoothOfRelativeDimension_isStableUnderBaseChange c.dm
  have hfs : SmoothOfRelativeDimension c.dm c.A.fs := MorphismProperty.of_isPullback c.A.sqs c.A.sm
  have hb := hsq.paste_vert (c.A.sqs.paste_horiz c.sq)
  have h1' : SmoothOfRelativeDimension c.dm ((V.ι ≫ X.π) ≫ c.S.f) := by rw [Category.assoc]; exact h1
  have hπ : SmoothOfRelativeDimension c.dm (π' ≫ c.A.fs) := MorphismProperty.of_isPullback hb h1'
  refine hD.etCrit c.κ c.dm Ys c.A.Xs c.A.fs π' ?_
  intro zz hzz hc
  have hw' : e ≫ V.ι ≫ X.π = π' ≫ c.A.i ≫ c.a := by simpa [Category.assoc] using hsq.w
  have hz : (zz ≫ e ≫ V.ι) ≫ X.toXL₀.f = spm ((algebraMap c.κ _).comp c.sκ) := by
    have := c.sq.w
    have h2 := c.A.sqs.w
    calc (zz ≫ e ≫ V.ι) ≫ X.π ≫ c.S.f = zz ≫ π' ≫ c.A.i ≫ c.a ≫ c.S.f := by
          simp only [Category.assoc, reassoc_of% hw']
      _ = zz ≫ π' ≫ c.A.fs ≫ spm (residue c.𝒪) ≫ spm c.r := by rw [this, reassoc_of% h2]
      _ = _ := by
          rw [reassoc_of% hzz]
          simp only [UnitaryShimuraModels.spm, Cy.sκ, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  have hU : ⊤ ≤ (zz ≫ e ≫ V.ι) ⁻¹ᵁ V := by simp
  have hc' : spm (TrivSqZeroExt.map (0 : c.κ →ₗ[c.κ] c.κ)).toRingHom ≫ (zz ≫ e ≫ V.ι) ≫ X.π = (zz ≫ e ≫ V.ι) ≫ X.π := by
    simp only [Category.assoc, hw']
    rw [reassoc_of% hc]
  have := etPt hK hD hCh X A V hJ hT hV hw _ hz hU hc'
  apply hsq.hom_ext
  · rw [← cancel_mono V.ι]
    simpa [Category.assoc] using this
  · simpa [Category.assoc] using hc
end CellSmoothEtale
theorem cellSmooth_of (hK : ModuliProblemHypotheses) (hD : DK) (hCh : IsogenyChainsExist) : CellSmoothness := by
  intro c Jf X A V hJ hT hV
  exact ⟨CellSmoothEtale.cell_smoothOfRelativeDimension hK hD hCh X A V hJ hT hV,
    fun hw Ys e π' hsq => CellSmoothEtale.etCell hK hD hCh X A V hJ hT hV hw Ys e π' hsq⟩
end UnitaryVanishing
end
end
