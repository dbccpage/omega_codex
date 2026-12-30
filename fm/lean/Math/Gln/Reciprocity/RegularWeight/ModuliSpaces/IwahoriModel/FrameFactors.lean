import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.LieFrames
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.Charts
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.FamilyValuations
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.FrobeniusCosetAdjustment
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.FrameDeterminantsIsogenyFactors
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Om NumberField CategoryTheory AlgebraicGeometry
open CharactersWithLocalConditions (Qb)

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}
  {S : Sh i s₀} {ω : Coc S.X}

theorem algebraic_eval_eq_evalAt {Y : SmallScheme₄} (x : Sp Qb ⟶ Y) {U : Y.Opens} (h : ⊤ ≤ x ⁻¹ᵁ U) (c : Γ(Y, U)) :
    evQ x h c = evalAt x U h c := rfl

theorem frFam_frAt {X : SmallScheme₄} (e : X ≅ S.X) (ob : ModuliObjectBaseChange) (hs : IsUnit (s₀ D.dis)) (om : HodgeBundleData S ω)
    (a0 : (Sp Qb ⟶ X) → ω.I) (ha0 : ∀ x, ⊤ ≤ x ⁻¹ᵁ trU e ω (a0 x)) (x : Sp Qb ⟶ X) (a : ω.I)
    (h : ⊤ ≤ x ⁻¹ᵁ trU e ω a) (h₁ : ⊤ ≤ (x ≫ e.hom) ⁻¹ᵁ ω.U a) (h₀ : ⊤ ≤ (x ≫ e.hom) ⁻¹ᵁ ω.U (a0 x))
    (s : R →+* Qb) (v : NaiveModuliObject₂ i Qb) (hv : (x ≫ e.hom) ≫ S.c = S.pt s v) (d : v.X.Lie) :
    frFam (trG e ω) a0 ha0 x a =
      frR (frAt ob hs om a (x ≫ e.hom) h₁ s v hv d) (frAt ob hs om (a0 x) (x ≫ e.hom) h₀ s v hv d) := by
  rw [frFam, dif_pos h, frameRatio_chartFrame_eq_cocycle ob hs om a (a0 x) (x ≫ e.hom) h₁ h₀ (top_le_preimage_of_transportedChart e ω (top_le_inf x h (ha0 x))),
    evalAtPoint_transportedCocycle]
  rfl
end FrameDeterminantsIsogenyFactors
end IwahoriLevelModel₂
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura UnitaryShimuraModels
namespace FrameDeterminantsIsogenyFactors

variable {c : UnitaryAlgebraSetting} {T : UnitarySimilitudeShimura.Tower c.C c.I} (L : ShimuraTowerIdentification₂ c T) {w : Pl c.k} {ψ : Spl c.B c.D.N w} {i : Lev c.D}
  {S : Sh i (sW w)} {M : UnitarySimilitudeShimura.Model T c.E₀ (c.b.K i) ψ} (e : M.X ≅ S.X) (ω : UnitaryShimuraModels.Coc S.X)
  (en : ∀ q : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k), ∃ u, UnitaryShimuraModels.IsImageAtLevel₂ i q u)
  (hLv : ∀ (p : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k)) (u : UnitaryShimuraModels.NaiveModuliObject₂ i Qb), UnitaryShimuraModels.IsImageAtLevel₂ i p u →
      (T.pt (c.b.K i) (L.cls p)).1 ≫ M.j ≫ e.hom ≫ S.c = S.pt (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) u)
  (l : Loc c.D w) (ob : UnitaryShimuraModels.ModuliObjectBaseChange) (om : UnitaryShimuraModels.HodgeBundleData S ω)

def frameAt (a : ω.I) (p : T.Pt) (h : ⊤ ≤ ptOf e p ⁻¹ᵁ ω.U a) : LieFr c.D (UnitaryShimuraModels.sQ c.k) (liftOf L p).X (liftOf L p).i :=
  (frLift ob (UnitaryShimuraModels.IntegralPointsContraction.isUnit_dis_of_ov l (localizationMap_liesOver l)) om a (ptOf e p) h (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (objOf L en p) (ptOf_pt hLv p)
    (lieEx_holds Qb _ (objOf L en p).X).1.some (levelIsoOfLift L en p) (levelIsoOfLift_lin L en p) (lieEx_holds Qb _ (liftOf L p).X).1.some).castFrame
    (toQbar_comp_localizationMap w)

theorem ptOf_eq (p : T.Pt) : ptOf e p = ((T.pt (c.b.K i) p).1 ≫ M.j) ≫ e.hom := by simp [ptOf]

theorem frame_ratio_eq_frameFactor (a0 : (UnitarySimilitudeShimura.Sp Qb ⟶ M.X) → ω.I) (ha0 : ∀ x, ⊤ ≤ x ⁻¹ᵁ trU e ω (a0 x)) (a : ω.I) (p : T.Pt)
    (h : ⊤ ≤ ptOf e p ⁻¹ᵁ ω.U a) :
    frR (frameAt L e ω en hLv l ob om a p h) (frameOf L e ω en hLv l ob om a0 ha0 p) =
      frFam (trG e ω) a0 ha0 ((T.pt (c.b.K i) p).1 ≫ M.j) a := by
  have hM : ⊤ ≤ ((T.pt (c.b.K i) p).1 ≫ M.j) ⁻¹ᵁ trU e ω a := by
    rw [ptOf_eq, Scheme.Hom.comp_preimage] at h; exact h
  have h₂ : ⊤ ≤ ptOf e p ⁻¹ᵁ (ω.U a ⊓ ω.U (a0 ((T.pt (c.b.K i) p).1 ≫ M.j))) :=
    top_le_inf _ h (ptOf_top ω a0 ha0 p)
  unfold frameAt frameOf
  rw [frameRatio_castFrame, frameRatio_liftedFrame_eq_cocycle _ _ _ _ _ _ _ _ h₂, frFam, dif_pos hM, evalAtPoint_transportedCocycle]
  exact evalAt_congr (ptOf_eq e p) _ _ _

theorem isogenyWeight_eq_frameFactor_div (a0 : (UnitarySimilitudeShimura.Sp Qb ⟶ M.X) → ω.I) (ha0 : ∀ x, ⊤ ≤ x ⁻¹ᵁ trU e ω (a0 x)) (a a' : ω.I) (p : T.Pt)
    (δ : UnitarySimilitudeShimura.UnitarySimilitudeGroupType c.B c.C) (h : ⊤ ≤ ptOf e p ⁻¹ᵁ ω.U a) (h' : ⊤ ≤ ptOf e (T.act p δ) ⁻¹ᵁ ω.U a') :
    isogenyFactor (frameAt L e ω en hLv l ob om a p h) (frameAt L e ω en hLv l ob om a' (T.act p δ) h') (c.b.eG.symm δ) =
      isogFam L e ω en hLv l ob om a0 ha0 p δ * frFam (trG e ω) a0 ha0 ((T.pt (c.b.K i) p).1 ≫ M.j) a /
        frFam (trG e ω) a0 ha0 ((T.pt (c.b.K i) (T.act p δ)).1 ≫ M.j) a' := by
  have hM' : ⊤ ≤ ((T.pt (c.b.K i) (T.act p δ)).1 ≫ M.j) ⁻¹ᵁ trU e ω a' := by
    have h'' := h'
    rw [ptOf_eq, Scheme.Hom.comp_preimage] at h''; exact h''
  have hY := frFam_ne (trG e ω) a0 ha0 _ a' hM'
  have e1 := frameRatio_mul (frameAt L e ω en hLv l ob om a' (T.act p δ) h') (frameOf L e ω en hLv l ob om a0 ha0 (T.act p δ))
    (frameAt L e ω en hLv l ob om a' (T.act p δ) h')
  rw [frameRatio_self, frame_ratio_eq_frameFactor] at e1
  rw [isogenyFactor_eq_frameRatio_mul_mul (frameOf L e ω en hLv l ob om a0 ha0 p) (frameAt L e ω en hLv l ob om a p h)
    (frameOf L e ω en hLv l ob om a0 ha0 (T.act p δ)) (frameAt L e ω en hLv l ob om a' (T.act p δ) h')
    (relBy_of (relBy_lift L (liftOf L) (liftOf_cls L) p δ)), frame_ratio_eq_frameFactor, eq_div_iff hY]
  unfold isogFam isogOf
  linear_combination (isogenyFactor (frameOf L e ω en hLv l ob om a0 ha0 p) (frameOf L e ω en hLv l ob om a0 ha0 (T.act p δ))
    (c.b.eG.symm δ) * frFam (trG e ω) a0 ha0 ((T.pt (c.b.K i) p).1 ≫ M.j) a) * e1
end FrameDeterminantsIsogenyFactors
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura

theorem famMat_of (lj : IgusaReductionAtPrincipalLevel) (fj : FrobeniusAtPrincipalLevel) : FamMat := by
  intro c T L w l ψ i hi S hp X H hN M hloc hspl hpj hff Z m a J v p p' d e σ hJ hIp hIp' hσ hrd hAt hd1 hd2 hd3 hcz
  obtain ⟨b₀, hK₀, hP₀, hL₀, hr₀⟩ :=
    fj c T L w l ψ i hi S hp X H hN M hloc hspl hpj hff Z m a J v p d e σ hJ hIp hσ hAt hd1 hd2 hd3 hcz
  have hI₀ : M.Ig v (T.act (T.act p (d * e)) b₀) (T.act (T.act p (d * e)) b₀) := by
    rw [← T.act_mul]; exact M.ig_act v p p _ hIp (IwahoriLevelReduction.parabolic_diagonal_mul_central_mul hd1 hcz hP₀)
  obtain ⟨b₁, hK₁, hP₁, hL₁, hI₁⟩ :=
    lj c T L w l ψ i hi S hp X H hN M hloc hspl hpj hff Z m J v _ p' hJ hI₀ hIp' (hr₀.trans hrd.symm)
  refine ⟨b₀ * b₁, mul_mem hK₀ hK₁, IwahoriLevelReduction.parabolic_mul₂ hP₀ hP₁, IwahoriLevelReduction.isOneModOnQuotient_mul hP₀ hL₀ hL₁, ?_⟩
  rw [T.act_mul]
  exact hI₁

theorem famMat_of' (lw : IgusaReductionCongruence) (fj : FrobeniusAtPrincipalLevel) : FamMat := famMat_of (igusaReductionAtPrincipalLevel_of_congruence lw) fj
theorem famMat_of_tor (ts : TorSec) (hi : UnitaryShimuraModels.IsogenyReduction) (rc : UnitaryShimuraModels.RelCalc) (f0 : UnitaryShimuraModels.IsogenyDeterminedByVisibleKernel) (fj : FrobeniusAtPrincipalLevel) : FamMat :=
  famMat_of (levJ_of_tor ts hi rc f0) fj
theorem famMat_of_tor_adj (ts : TorSec) (hi : UnitaryShimuraModels.IsogenyReduction) (rc : UnitaryShimuraModels.RelCalc) (f0 : UnitaryShimuraModels.IsogenyDeterminedByVisibleKernel) (fa : FrobAdj) : FamMat :=
  famMat_of_tor ts hi rc f0 (frobeniusAtPrincipalLevel_of_cosetAdjustment fa)
end IwahoriModel.IwahoriLevelModel₂
end
end
