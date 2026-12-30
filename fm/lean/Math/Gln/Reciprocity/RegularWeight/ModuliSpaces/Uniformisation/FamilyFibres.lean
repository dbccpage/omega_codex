import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.Presentation
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.OrdinaryCount
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.AnalyticData
import Gln.Reciprocity.RegularWeight.ModuliSpaces.AutomorphyFactor.CocycleData
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.RestrictionTheorem
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.Main
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.TorusHomomorphismLift
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.MarkingRealMap
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.ComplexTorusLattice
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.MatrixInvolution
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.TraceDual
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.GenericSmoothness
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.HasseMatrixIsogeny
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.IsogenyOnPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.ComplexFibre
import Gln.Reciprocity.RegularWeight.Schemes.OrdinaryLocusCover.Defs
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.UnramifiedCMField
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.MultiplierClosed
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.GaloisAction
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.OrdinaryCMPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.WeakLefschetz
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.Main
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.GeometricData
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.AmbientScheme
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HeckeMaps
import Gln.Reciprocity.RegularWeight.ModuliSpaces.AutomorphyFactor.ChartData
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.DedekindStatement
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HodgeBundleHasseInvariant
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalPoints.MorphismExtGeometricPoints
import Gln.Reciprocity.RegularWeight.ModuliSpaces.ExtremeCell.OpenSetsByPoints
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.ClosedSubschemeCriterion
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.TowerProductStructure
import Gln.Reciprocity.RegularWeight.ModuliSpaces.ExtremeCell.LevelHeckeMaps
import Gln.Reciprocity.RegularWeight.ModuliSpaces.ExtremeCell.FiniteEtale
import Gln.Reciprocity.RegularWeight.ModuliSpaces.ParahoricCells.AmbientModelCovering
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.Reciprocity.RegularWeight.Schemes.OrdinaryLocusCover.Main
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory AlgebraicGeometry NumberField Matrix Complex
open NeronModelInfra (SchemeHomOver)
open scoped ComplexOrder TensorProduct
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace IwahoriModel
namespace PeriodFamilyFibres
open _root_.UnitaryShimuraModels (AbS Sp spm Chart UniformisationInFamilies)
open _root_.UnitaryShimuraModels.AbS
open «un-hol»
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitaryPELSetting F} {i : IwahoriModel.SG.Lev c.D}
def SignedFibrePresentation (s : ℚ) : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F)
  (i : IwahoriModel.SG.Lev c.D) (p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC) (o : IwahoriModel.SG.NaiveModuliObject i ℂ) (t : UnitaryShimuraModels.AbS.Hom p.X o.X) (Z : UnitaryCusps.InfiniteFrame F) (x : GUa F)
  (Γ : Submodule ℤ (Fin c.D.g → ℂ)) (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) p.X.f ≃ ((Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup))
  (jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ)) (dp : p.X.Lie) (ℓ : dp.V ≃ₗ[ℂ] (Fin c.D.g → ℂ))
  (d : o.X.Lie) (Dt : dp.V →ₗ[ℂ] d.V) (ex : d.V →+ o.X.P ℂ),
  UnitaryCusps.IsNeg Z → IwahoriModel.SG.IsLevelImageBy i p o t → UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e →
  (∀ v, jR (fun w => FrameComplexStructure₂ Z w *ᵥ v w) = -(I • jR v)) →
  (∀ y, jR (archimedeanEmbeddingVector y) ∈ Γ ↔ c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector y) ∈ c.D.Λ) → (∀ z ∈ Γ, ∃ y, jR (archimedeanEmbeddingVector y) = z) →
  (∀ y, (p.μ.η (c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector y))).1 = (e.symm (jR (archimedeanEmbeddingVector y) : (Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)).1) →
  UnitaryShimuraModels.IsLieDifferentialOfUniformization dp Γ e ℓ → UnitaryShimuraModels.AbS.Lie.IsDifferentialOf dp d t Dt → UnitaryShimuraModels.PeriodMap₃.IsExp o.X d ex →
  ∃ K q, 0 < q * s ∧ Pres c o d ex x K q ∧ ∀ u, K u = Dt (ℓ.symm (jR u))
theorem exists_signedFibrePresentation (h : UniformisedPointPresentation) : ∃ s : ℚ, s ≠ 0 ∧ SignedFibrePresentation s := h
theorem baseChange_comp₃ {T T' T'' : Type} [CommRing T] [CommRing T'] [CommRing T''] {ψ : T →+* T'} {φ : T' →+* T''}
    {u : IwahoriModel.SG.NaiveModuliObject i T} {v : IwahoriModel.SG.NaiveModuliObject i T'} {w : IwahoriModel.SG.NaiveModuliObject i T''} {gv : v.X.A ⟶ u.X.A} {g : w.X.A ⟶ v.X.A}
    (h1 : u.IsNaiveObjectBaseChange ψ v gv) (h2 : v.IsNaiveObjectBaseChange φ w g) : u.IsNaiveObjectBaseChange (φ.comp ψ) w (g ≫ gv) := by
  obtain ⟨e1⟩ := h1.2.2.1
  obtain ⟨e2⟩ := h2.2.2.1
  refine ⟨h1.1.comp h2.1, fun b => ?_, ⟨((Scheme.Modules.pullbackComp g gv).app _).symm ≪≫
    (Scheme.Modules.pullback g).mapIso e1 ≪≫ e2⟩, fun j => ?_, fun r => ?_⟩
  · rw [reassoc_of% h2.2.1 b, h1.2.1 b, Category.assoc]
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ gv) (h2.2.2.2.1 j)).trans ((Category.assoc _ _ _).trans
      ((congrArg (spm φ ≫ ·) (h1.2.2.2.1 j)).trans (by rw [specMap_comp₂, Category.assoc]; rfl))))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ gv) (h2.2.2.2.2 r)).trans ((Category.assoc _ _ _).trans
      ((congrArg (spm φ ≫ ·) (h1.2.2.2.2 r)).trans (by rw [specMap_comp₂, Category.assoc]))))
theorem level_of_iso {p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC} {u v : IwahoriModel.SG.NaiveModuliObject i ℂ} (e : u.Iso v) (h : IwahoriModel.SG.IsImageAtLevel i p v) : IwahoriModel.SG.IsImageAtLevel i p u := by
  obtain ⟨θ, hθ⟩ := e
  have := hθ.1
  obtain ⟨ι, hι⟩ := _root_.UnitaryShimuraModels.Lvc.exists_inv θ
  obtain ⟨ϑ, hϑ⟩ := h
  exact ⟨_, IwahoriModel.SG.GenericFibrePointData.isLevelImageBy_comp_inv hθ hι hϑ⟩
structure FramedPeriodFibre {T : Type} [CommRing T] (o : IwahoriModel.SG.NaiveModuliObject i T) (d : o.X.Lie) (b : Fin c.D.g → d.V) (σ : T →+* ℂ)
    (lam : Fin (2 * c.D.g) → Fin c.D.g → ℂ) (exz : (Fin c.D.g → ℂ) → (Sp ℂ ⟶ o.X.A)) : Type 1 extends Fib o σ lam exz where
  fr : Fin c.D.g → d'.V
  tan : UnitaryShimuraModels.IsTangentBaseChange σ d d' g b fr
  ℓfr : ∀ j, ℓ (fr j) = Pi.single j 1
theorem exists_framedPeriodFibres (per : UniformisationInFamilies) (hob : IwahoriModel.SG.ObjectBaseChange₂) {T : Type} [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T] (o : IwahoriModel.SG.NaiveModuliObject i T) (d : o.X.Lie)
    (b : Module.Basis (Fin c.D.g) T d.V) (σ₀ : T →ₐ[ℂ] ℂ) :
    ∃ (ch : Chart T n σ₀) (exz : (Fin n → ℂ) → (Fin c.D.g → ℂ) → (Sp ℂ ⟶ o.X.A))
      (lam : Fin (2 * c.D.g) → (Fin n → ℂ) → Fin c.D.g → ℂ),
      (∀ r, DifferentiableOn ℂ (lam r) (Metric.ball 0 ch.r)) ∧
      (∀ w : Metric.ball (0 : Fin n → ℂ) ch.r → Fin c.D.g → ℂ, Continuous w → _root_.UnitaryShimuraModels.PeriodMap₃.CF fun z => exz z.1 (w z)) ∧
      ∀ z ∈ Metric.ball 0 ch.r, Nonempty (FramedPeriodFibre o d b (ch.σ z).toRingHom (fun r => lam r z) (exz z)) := by
  obtain ⟨ch, exz, lam, h1, h2, h3⟩ := per T n _ o.X d b σ₀
  refine ⟨ch, exz, lam, h1, fun w hw z₀ U h0 => ?_, fun z hz => ?_⟩
  · have hc : Continuous fun z : Metric.ball (0 : Fin n → ℂ) ch.r => (z.1, w z) := continuous_subtype_val.prodMk hw
    have ho := (h2 U 0).1
    have he : ∀ᶠ z in nhds z₀, ⊤ ≤ exz z.1 (w z) ⁻¹ᵁ U :=
      (hc.continuousAt.eventually_mem (ho.mem_nhds ⟨z₀.2, h0⟩)).mono fun z h => h.2
    refine ⟨he, fun φ => ?_⟩
    obtain ⟨G, hG, hv⟩ := (h2 U φ).2
    have := ContinuousAt.comp (f := fun z : Metric.ball (0 : Fin n → ℂ) ch.r => (z.1, w z))
      (hG.continuousOn.continuousAt (ho.mem_nhds ⟨z₀.2, h0⟩)) hc.continuousAt
    refine this.congr (he.mono fun z h => ?_)
    show G (z.1, w z) = _root_.UnitaryShimuraModels.PeriodMap₃.val _ U φ
    rw [_root_.UnitaryShimuraModels.PeriodMap₃.val, dif_pos h, hv z.1 _ h z.2]
  · obtain ⟨o', g, bc⟩ := (hob c.k c.D T ℂ (ch.σ z).toRingHom).1 i o
    obtain ⟨⟨d'⟩, -⟩ := _root_.UnitaryShimuraModels.lieEx_holds ℂ _ o'.X
    obtain ⟨b', tan⟩ := _root_.UnitaryShimuraModels.Om.tan_ex bc.1 d d' b
    obtain ⟨e, ℓ, hU, hL, h4, h5, h6⟩ := h3 z hz o'.X g d' b' bc.1 fun j => tan _ _ _ _ j
    obtain ⟨ex, e1, e2, e3⟩ := _root_.UnitaryShimuraModels.PeriodMap₃.mkExp hU hL
    exact ⟨⟨⟨o', g, bc, d', ℓ, ex, e1, e3, h5, fun v => by rw [e2, h6]⟩, b', tan, h4⟩⟩
theorem fibre_presentation_of_uniformised (un0 : UnitaryShimuraModels.DifferentialInducesHom) {s : ℚ} (pj : SignedFibrePresentation s) {p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC} {o : IwahoriModel.SG.NaiveModuliObject i ℂ} {Z : UnitaryCusps.InfiniteFrame F} {x : GUa F}
    (hZ : UnitaryCusps.IsNeg Z) (hl : IwahoriModel.SG.IsImageAtLevel i p o) (hU : IsUniformisedBy c p Z x) (d : o.X.Lie) (ex : d.V →+ o.X.P ℂ)
    (hex : UnitaryShimuraModels.PeriodMap₃.IsExp o.X d ex) :
    ∃ (t : UnitaryShimuraModels.AbS.Hom p.X o.X) (Γ : Submodule ℤ (Fin c.D.g → ℂ)) (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) p.X.f ≃ ((Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup))
      (jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ)) (dp : p.X.Lie) (ℓ : dp.V ≃ₗ[ℂ] (Fin c.D.g → ℂ))
      (Dt : dp.V ≃ₗ[ℂ] d.V) (K : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] d.V) (q : ℚ), 0 < q * s ∧ Pres c o d ex x K q ∧
      (∀ u, K u = Dt (ℓ.symm (jR u))) ∧ (∀ u, K (fun w => FrameComplexStructure₂ Z w *ᵥ u w) = -(I • K u)) ∧ IwahoriModel.SG.IsLevelImageBy i p o t ∧
      UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e ∧ (∀ v, jR (fun w => FrameComplexStructure₂ Z w *ᵥ v w) = -(I • jR v)) ∧
      (∀ y, (p.μ.η (c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector y))).1 = (e.symm (jR (archimedeanEmbeddingVector y) : (Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)).1) ∧
      UnitaryShimuraModels.IsLieDifferentialOfUniformization dp Γ e ℓ ∧ UnitaryShimuraModels.AbS.Lie.IsDifferentialOf dp d t (Dt : dp.V →ₗ[ℂ] d.V) := by
  obtain ⟨t, ht⟩ := hl
  obtain ⟨Γ, e, jR, h1, h2, h3, h4, h5⟩ := hU
  obtain ⟨⟨dp⟩, -⟩ := _root_.UnitaryShimuraModels.lieEx_holds ℂ _ p.X
  obtain ⟨ℓ, hℓ⟩ := un0.1 _ p.X dp Γ e h1
  have := ht.1
  obtain ⟨Dt, hD⟩ := IwahoriModel.UnitaryUniformisation.TangentBasisChart.lie_equiv t dp d
  obtain ⟨K, q, hq, hP, hK⟩ := pj F c i p o t Z x Γ e jR dp ℓ d Dt ex hZ ht h1 h2 h3 h4 h5 hℓ hD hex
  refine ⟨t, Γ, e, jR, dp, ℓ, Dt, K, q, hq, hP, hK, fun u => ?_, ht, h1, h2, h5, hℓ, hD⟩
  rw [hK, hK, h2, map_neg, map_neg]
  simp only [map_smul]
end PeriodFamilyFibres
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory AlgebraicGeometry NumberField Matrix Complex
open NeronModelInfra (SchemeHomOver)
open scoped ComplexOrder TensorProduct
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace IwahoriModel
namespace PeriodFibreUniformization
open _root_.UnitaryShimuraModels (AbS Sp spm Chart UniformisationInFamilies)
open _root_.UnitaryShimuraModels.AbS
open _root_.UnitaryShimuraModels.PeriodMap₃ (CF LL)
open «un-hol» PeriodFamilyFibres
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitaryPELSetting F} {i : IwahoriModel.SG.Lev c.D}
def PresentedFramedFibre {T : Type} [CommRing T] (o : IwahoriModel.SG.NaiveModuliObject i T) (d : o.X.Lie) (b : Fin c.D.g → d.V) (x : GUa F) (q : ℚ) (σ : T →+* ℂ)
    (H : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] (Fin c.D.g → ℂ)) (Z : UnitaryCusps.InfiniteFrame F) : Prop :=
  ∃ (o' : IwahoriModel.SG.NaiveModuliObject i ℂ) (g : o'.X.A ⟶ o.X.A) (d' : o'.X.Lie) (fr : Fin c.D.g → d'.V) (ex : d'.V →+ o'.X.P ℂ)
    (K : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] d'.V) (ℓ : d'.V ≃ₗ[ℂ] (Fin c.D.g → ℂ)), o.IsNaiveObjectBaseChange σ o' g ∧
    UnitaryShimuraModels.IsTangentBaseChange σ d d' g b fr ∧ Pres c o' d' ex x K q ∧ (∀ j, ℓ (fr j) = Pi.single j 1) ∧ (∀ u, ℓ (K u) = H u) ∧
    (∀ u, H (fun w => FrameComplexStructure₂ Z w *ᵥ u w) = -(I • H u)) ∧ ∃ p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC, IwahoriModel.SG.IsImageAtLevel i p o' ∧ IsUniformisedBy c p Z x
theorem presentation_comes_from_frame (un0 : UnitaryShimuraModels.DifferentialInducesHom) {s : ℚ} (hs : s ≠ 0) (pj : SignedFibrePresentation s) (uniformisationExists₄ : ComplexPointsUniformised) (unsurj : UniformisationSurjective) (uniff : UnIff) (ent : IwahoriModel.SG.Entry)
    (lv : IwahoriModel.SG.LevelStructureCalculus) (pcmp : PresCmp) (hU : UnitaryLift.Unr F) {o' : IwahoriModel.SG.NaiveModuliObject i ℂ} {d' : o'.X.Lie} {ex : d'.V →+ o'.X.P ℂ}
    {x₀ : GUa F} {K q₀} (hP : Pres c o' d' ex x₀ K q₀) (hq : 0 < q₀ * s) {p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC} (hp : IwahoriModel.SG.IsImageAtLevel i p o') :
    ∃ Zc : UnitaryCusps.InfiniteFrame F, UnitaryCusps.IsNeg Zc ∧ (∀ u, K (fun w => FrameComplexStructure₂ Zc w *ᵥ u w) = -(I • K u)) ∧
      ∀ h : UnitaryCusps.PlacewiseMatrix F, (∀ w, IsUnit (h w).det) → ∃ p' : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC, IwahoriModel.SG.IsImageAtLevel i p' o' ∧ IsUniformisedBy c p' (UnitaryCusps.changeFrame₂ Zc h) x₀ := by
  obtain ⟨Z', x', hZ', hUn'⟩ := uniformisationExists₄ F c p hU
  obtain ⟨-, -, -, -, -, -, -, K', q', hq', hP', -, hJ', -⟩ := fibre_presentation_of_uniformised un0 pj hZ' hp hUn' d' ex hP.exp
  have hqq : 0 < q₀ * q' := by
    have h2 := mul_pos hq hq'
    rw [show q₀ * s * (q' * s) = q₀ * q' * (s * s) by ring] at h2
    exact (mul_pos_iff_of_pos_right (mul_self_pos.2 hs)).1 h2
  obtain ⟨γ, hγ, δ, hδ, hx, hK⟩ := pcmp F c i o' d' ex x₀ x' K K' q₀ q' hP hP' hqq
  refine ⟨UnitaryCusps.actF γ.val Z', ?_, complexStructure_translated_frame hZ' hγ hK hJ', fun h hh => ?_⟩
  · have e : UnitaryCusps.changeFrame₂ (UnitaryCusps.actF γ.val Z') (fun _ => 1) = UnitaryCusps.actF γ.val Z' := by
      funext w; simp only [UnitaryCusps.changeFrame₂, Matrix.mul_one]
    rw [← e]
    exact negAct hZ' hγ fun _ => by simp
  · have hneg := negAct hZ' hγ hh
    obtain ⟨p'', hUn''⟩ := unsurj F c _ x₀ hneg
    obtain ⟨u'', hu''⟩ := ent c.k c.D ℂ c.sC i p''
    have rel : IwahoriModel.SG.Rel δ p p'' := (uniff F c p p'' Z' _ x' x₀ δ hZ' hneg hUn' hUn'').2
      ⟨γ, hγ, ⟨h, Finset.prod_ne_zero_iff.2 fun w _ => (hh w).ne_zero, rfl⟩, hx⟩
    have iso := ((lv c.k c.D ℂ c.sC i (isUnit_discriminant₂ c)).2.2 p p'' o' u'' hp hu'').2 ⟨δ, hδ, rel⟩
    exact ⟨p'', level_of_iso iso hu'', hUn''⟩
theorem exists_periodFamily_at_level (un0 : UnitaryShimuraModels.DifferentialInducesHom) {s : ℚ} (hs : s ≠ 0) (pj : SignedFibrePresentation s) (per : UniformisationInFamilies) (hob : IwahoriModel.SG.ObjectBaseChange₂) (uniformisationExists₄ : ComplexPointsUniformised) (unsurj : UniformisationSurjective)
    (uniff : UnIff) (ent : IwahoriModel.SG.Entry) (lv : IwahoriModel.SG.LevelStructureCalculus) (pcmp : PresCmp) (hU : UnitaryLift.Unr F) {T : Type} [CommRing T]
    [Algebra ℂ T] [Algebra.FiniteType ℂ T] (n : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T]
    (o : IwahoriModel.SG.NaiveModuliObject i T) (d : o.X.Lie) (b : Module.Basis (Fin c.D.g) T d.V) (σ₀ : T →ₐ[ℂ] ℂ) (x : GUa F)
    (exists_place_above₆ : ∀ (σ : T →ₐ[ℂ] ℂ) (o' : IwahoriModel.SG.NaiveModuliObject i ℂ) (g : o'.X.A ⟶ o.X.A), o.IsNaiveObjectBaseChange σ.toRingHom o' g →
      ∃ p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC, IwahoriModel.SG.IsImageAtLevel i p o')
    (hbase : ∀ (o' : IwahoriModel.SG.NaiveModuliObject i ℂ) (g : o'.X.A ⟶ o.X.A), o.IsNaiveObjectBaseChange σ₀.toRingHom o' g →
      ∃ (p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC) (Z₀ : UnitaryCusps.InfiniteFrame F), UnitaryCusps.IsNeg Z₀ ∧ IsUniformisedBy c p Z₀ x ∧ IwahoriModel.SG.IsImageAtLevel i p o') :
    ∃ (ch : Chart T n σ₀) (lam : Fin (2 * c.D.g) → (Fin n → ℂ) → Fin c.D.g → ℂ)
      (cr : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] (Fin (2 * c.D.g) → ℝ)) (q : ℚ) (v : (Fin n → ℂ) → UnitaryCusps.InfiniteFrame F), 0 < q * s ∧
      (∀ r, DifferentiableOn ℂ (lam r) (Metric.ball 0 ch.r)) ∧ DifferentiableOn ℂ v (Metric.ball 0 ch.r) ∧
      ∀ z ∈ Metric.ball 0 ch.r, UnitaryCusps.IsNeg (v z) ∧
        PresentedFramedFibre o d b x q (ch.σ z).toRingHom (LL (fun r => lam r z) ∘ₗ cr) (v z) := by
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing ℂ T
  obtain ⟨ch, exz, lam, h1, h2, h3⟩ := exists_framedPeriodFibres per hob n o d b σ₀
  let Zb := Metric.ball (0 : Fin n → ℂ) ch.r
  have : PreconnectedSpace Zb := Subtype.preconnectedSpace (convex_ball _ _).isPreconnected
  let Fb := fun z : Zb => (h3 z.1 z.2).some
  let z₀ : Zb := ⟨0, Metric.mem_ball_self ch.pos⟩
  have hb' : ∀ σ : T →ₐ[ℂ] ℂ, σ = σ₀ → ∀ (o' : IwahoriModel.SG.NaiveModuliObject i ℂ) (g : o'.X.A ⟶ o.X.A), o.IsNaiveObjectBaseChange σ.toRingHom o' g →
      ∃ (p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC) (Z₀ : UnitaryCusps.InfiniteFrame F), UnitaryCusps.IsNeg Z₀ ∧ IsUniformisedBy c p Z₀ x ∧ IwahoriModel.SG.IsImageAtLevel i p o' := by
    rintro _ rfl
    exact hbase
  obtain ⟨p₀, Z₀, hZ₀, hUn₀, hp₀⟩ := hb' (ch.σ 0) ch.ctr (Fb z₀).o' (Fb z₀).g (Fb z₀).bc
  obtain ⟨-, -, -, -, -, -, -, K₀, q, hq, hP₀, -, -, -⟩ := fibre_presentation_of_uniformised un0 pj hZ₀ hp₀ hUn₀ (Fb z₀).d' (Fb z₀).ex (Fb z₀).exp
  obtain ⟨cr, hcr⟩ := presentation_spreads_over_connected_family (σ := fun z : Zb => ch.σ z) (lam := fun z r => lam r z.1) (exz := fun z => exz z.1)
    (fun t => (ch.hol t).continuousOn.domRestrict) (fun r => (h1 r).continuousOn.domRestrict) h2
    (fun z => (Fb z).toFib) z₀ hP₀
  let jR : (Fin n → ℂ) → (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] (Fin c.D.g → ℂ) := fun z => (LL fun r => lam r z) ∘ₗ cr
  have hjR : ∀ u, DifferentiableOn ℂ (fun z => jR z u) (Metric.ball 0 ch.r) := fun u => by
    simp only [jR, LinearMap.comp_apply, Fintype.linearCombination_apply]
    exact DifferentiableOn.fun_sum fun r _ => (h1 r).const_smul (cr u r)
  have key : ∀ z, z ∈ Metric.ball 0 ch.r → ∃ Zc : UnitaryCusps.InfiniteFrame F, UnitaryCusps.IsNeg Zc ∧
      (∀ u, jR z (fun w => FrameComplexStructure₂ Zc w *ᵥ u w) = -(I • jR z u)) ∧ Function.Injective (jR z) ∧
      ∀ h : UnitaryCusps.PlacewiseMatrix F, (∀ w, IsUnit (h w).det) → ∀ hz' : z ∈ Metric.ball 0 ch.r, ∃ p' : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC, IwahoriModel.SG.IsImageAtLevel i p' (Fb ⟨z, hz'⟩).o' ∧ IsUniformisedBy c p' (UnitaryCusps.changeFrame₂ Zc h) x := by
    intro z hz
    obtain ⟨K, hP, hJ⟩ := hcr ⟨z, hz⟩
    obtain ⟨p, hp⟩ := exists_place_above₆ (ch.σ z) _ _ (Fb ⟨z, hz⟩).bc
    obtain ⟨Zc, n1, n2, n3⟩ := presentation_comes_from_frame un0 hs pj uniformisationExists₄ unsurj uniff ent lv pcmp hU hP hq hp
    have hjk : ∀ u, jR z u = (Fb ⟨z, hz⟩).ℓ (K u) := fun u => (hJ u).symm
    refine ⟨Zc, n1, fun u => ?_, fun u u' e => ?_, fun h hh _ => n3 h hh⟩
    · rw [hjk, hjk, n2, map_neg, map_smul]
    · rw [hjk, hjk] at e
      exact hP.bij.1 ((Fb ⟨z, hz⟩).ℓ.injective e)
  choose! Zf hZ1 hZ2 hZ3 hZ4 using key
  obtain ⟨r', hr', hle, hD⟩ := frameHol ch.pos hjR hZ3 hZ1 hZ2
  obtain ⟨ch₁, c1, c2⟩ := _root_.UnitaryShimuraModels.PeriodMap₃.shrink_holds T n σ₀ ch r' hr' hle
  refine ⟨ch₁, lam, cr, q, fun z => UnitaryCusps.changeFrame₂ (Zf z) fun w => (frameBottomBlock (Zf z) w)⁻¹, hq,
    fun r => c1 ▸ (h1 r).mono (Metric.ball_subset_ball hle), c1 ▸ hD, fun z hz => ?_⟩
  rw [c1] at hz
  have hz' := Metric.ball_subset_ball hle hz
  have hh : ∀ w, IsUnit (((frameBottomBlock (Zf z) w)⁻¹ : Matrix (Fin Rank.r) (Fin Rank.r) ℂ).det) :=
    fun w => (Matrix.isUnit_nonsing_inv_det_iff).2 (botUnit (hZ1 z hz') w)
  refine ⟨negChg (hZ1 z hz') hh, ?_⟩
  rw [c2]
  obtain ⟨K, hP, hJ⟩ := hcr ⟨z, hz'⟩
  obtain ⟨p', a1, a2⟩ := hZ4 z hz' _ hh hz'
  have eJ : ∀ w, FrameComplexStructure₂ (UnitaryCusps.changeFrame₂ (Zf z) fun w => (frameBottomBlock (Zf z) w)⁻¹) w = FrameComplexStructure₂ (Zf z) w := fun w => frameComplexStructure_changeFrame _ _ w (hh w)
  exact ⟨(Fb ⟨z, hz'⟩).o', (Fb ⟨z, hz'⟩).g, (Fb ⟨z, hz'⟩).d', (Fb ⟨z, hz'⟩).fr, (Fb ⟨z, hz'⟩).ex, K, (Fb ⟨z, hz'⟩).ℓ,
    (Fb ⟨z, hz'⟩).bc, (Fb ⟨z, hz'⟩).tan, hP, (Fb ⟨z, hz'⟩).ℓfr, hJ, fun u => by simp only [eJ]; exact hZ2 z hz' u, p', a1, a2⟩
end PeriodFibreUniformization
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory AlgebraicGeometry NumberField Matrix Complex
open NeronModelInfra (SchemeHomOver)
open scoped ComplexOrder TensorProduct
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace IwahoriModel
namespace LevelMatrixComparison
open _root_.UnitaryShimuraModels (AbS Sp spm Chart UniformisationInFamilies)
open _root_.UnitaryShimuraModels.AbS
open «un-hol» PeriodFamilyFibres PeriodFibreUniformization BaireIdentityTheorem
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitaryPELSetting F} {i : IwahoriModel.SG.Lev c.D} {n : ℕ}
def archimedeanMatrixAction (γ : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) where
  toFun u w := γ.map w.embedding *ᵥ u w
  map_add' a b := by funext w; simp [Matrix.mulVec_add]
  map_smul' t a := by
    funext w
    have e : t • a w = (t : ℂ) • a w := by funext k; simp
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [e, Matrix.mulVec_smul]
    funext k; simp
theorem act_mul (a b : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) (Z : UnitaryCusps.InfiniteFrame F) : UnitaryCusps.actF (a * b) Z = UnitaryCusps.actF a (UnitaryCusps.actF b Z) := by
  funext w
  simp only [UnitaryCusps.actF, Matrix.map_mul, Matrix.mul_assoc]
theorem act_chg (a : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) (Z : UnitaryCusps.InfiniteFrame F) (h : UnitaryCusps.PlacewiseMatrix F) :
    UnitaryCusps.actF a (UnitaryCusps.changeFrame₂ Z h) = UnitaryCusps.changeFrame₂ (UnitaryCusps.actF a Z) h := by
  funext w
  simp only [UnitaryCusps.actF, UnitaryCusps.changeFrame₂, Matrix.mul_assoc]
theorem act_one (Z : UnitaryCusps.InfiniteFrame F) : UnitaryCusps.actF (1 : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F).val Z = Z := by
  funext w; simp [UnitaryCusps.actF]
theorem same_gam (ui : UnIff) (us : UniformisationSurjective) (rc : IwahoriModel.SG.RelCalc) {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) {x : GUa F}
    {γ γ₀ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F} (hγ : γ ∈ GUq F) (hγ₀ : γ₀ ∈ GUq F) {δ δ₀ : c.D.G} (hδ : δ ∈ i.K) (hδ₀ : δ₀ ∈ i.K)
    (hx : x.1 = rationalToAdelicGL₂ γ * x.1 * (c.eG δ).1) (hx₀ : x.1 = rationalToAdelicGL₂ γ₀ * x.1 * (c.eG δ₀).1)
    (hn : NormalizedFrameContinuity.frameNorm (UnitaryCusps.actF γ.val Z) = NormalizedFrameContinuity.frameNorm (UnitaryCusps.actF γ₀.val Z)) : γ = γ₀ := by
  obtain ⟨hh, hd, e⟩ := chg_of_norm (NormalizedFrameContinuity.neg_act ⟨γ, hγ⟩ hZ) (NormalizedFrameContinuity.neg_act ⟨γ₀, hγ₀⟩ hZ) hn
  have hf : ∃ hh : UnitaryCusps.PlacewiseMatrix F, UnitaryCusps.placeDetProduct hh ≠ 0 ∧ Z = UnitaryCusps.changeFrame₂ (UnitaryCusps.actF (γ₀⁻¹ * γ).val Z) hh := by
    refine ⟨hh, hd, ?_⟩
    have e1 := congrArg (UnitaryCusps.actF (γ₀⁻¹).val) e
    rw [act_chg, ← act_mul, ← act_mul] at e1
    rw [Units.val_mul]
    rw [show (γ₀⁻¹).val * γ₀.val = (1 : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F).val by rw [← Units.val_mul, inv_mul_cancel], act_one] at e1
    exact e1
  have hk : (c.eG (δ * δ₀⁻¹)) ∈ Kof c i := ⟨_, i.K.mul_mem hδ (i.K.inv_mem hδ₀), rfl⟩
  have hg : rationalToAdelicGL₂ (γ₀⁻¹ * γ) = (rationalToAdelicGL₂ γ₀)⁻¹ * rationalToAdelicGL₂ γ := by simp [rationalToAdelicGL₂, map_mul, map_inv]
  have hm : (c.eG (δ * δ₀⁻¹)).1 = (c.eG δ).1 * ((c.eG δ₀).1)⁻¹ := by simp [map_mul, map_inv]
  have key : x.1 = rationalToAdelicGL₂ (γ₀⁻¹ * γ) * x.1 * (c.eG (δ * δ₀⁻¹)).1 := by
    rw [hg, hm]
    have a1 : rationalToAdelicGL₂ γ * x.1 = x.1 * ((c.eG δ).1)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq]; exact hx.symm
    have a2 : (rationalToAdelicGL₂ γ₀)⁻¹ * x.1 = x.1 * (c.eG δ₀).1 := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc]; exact hx₀
    calc x.1 = (rationalToAdelicGL₂ γ₀)⁻¹ * x.1 * (c.eG δ₀).1⁻¹ := by rw [a2, mul_assoc, mul_inv_cancel, mul_one]
      _ = (rationalToAdelicGL₂ γ₀)⁻¹ * (rationalToAdelicGL₂ γ * x.1 * (c.eG δ).1) * (c.eG δ₀).1⁻¹ := by rw [← hx]
      _ = _ := by group
  have := RationalStabilizerTriviality.fix_one ui us rc c i hZ x (mul_mem (inv_mem hγ₀) hγ) hf hk key
  rw [inv_mul_eq_one] at this
  exact this.symm
theorem lvlCmp (un0 : UnitaryShimuraModels.DifferentialInducesHom) {s : ℚ} (hs : s ≠ 0) (pj : SignedFibrePresentation s) (ui : UnIff) (us : UniformisationSurjective) (rc : IwahoriModel.SG.RelCalc) (pcmp : PresCmp)
    {T : Type} [CommRing T] {o : IwahoriModel.SG.NaiveModuliObject i T} {d : o.X.Lie} {b : Fin c.D.g → d.V} {x : GUa F} {q : ℚ} (hq : 0 < q * s)
    {r : ℝ} (hr : 0 < r) {σ : (Fin n → ℂ) → (T →+* ℂ)} {H : (Fin n → ℂ) → (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] (Fin c.D.g → ℂ)}
    {v v₂ : (Fin n → ℂ) → UnitaryCusps.InfiniteFrame F} (dv : DifferentiableOn ℂ v (Metric.ball 0 r)) (d₂ : DifferentiableOn ℂ v₂ (Metric.ball 0 r))
    (nv : ∀ z ∈ Metric.ball 0 r, UnitaryCusps.IsNeg (v z)) (n₂ : ∀ z ∈ Metric.ball 0 r, UnitaryCusps.IsNeg (v₂ z))
    (hF : ∀ z ∈ Metric.ball 0 r, PresentedFramedFibre o d b x q (σ z) (H z) (v z))
    (hlev : ∀ z ∈ Metric.ball 0 r, ∀ (o' : IwahoriModel.SG.NaiveModuliObject i ℂ) (g : o'.X.A ⟶ o.X.A), o.IsNaiveObjectBaseChange (σ z) o' g →
      ∃ p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC, IwahoriModel.SG.IsImageAtLevel i p o' ∧ IsUniformisedBy c p (v₂ z) x) :
    ∃ γ₀ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F, ∀ z ∈ Metric.ball 0 r, ∃ (o' : IwahoriModel.SG.NaiveModuliObject i ℂ) (g : o'.X.A ⟶ o.X.A) (d' : o'.X.Lie)
      (fr : Fin c.D.g → d'.V) (p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC) (t : UnitaryShimuraModels.AbS.Hom p.X o'.X) (Γ : Submodule ℤ (Fin c.D.g → ℂ))
      (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) p.X.f ≃ ((Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup))
      (jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ)) (dp : p.X.Lie) (ℓ : dp.V ≃ₗ[ℂ] (Fin c.D.g → ℂ))
      (Dt : dp.V ≃ₗ[ℂ] d'.V), o.IsNaiveObjectBaseChange (σ z) o' g ∧ UnitaryShimuraModels.IsTangentBaseChange (σ z) d d' g b fr ∧ IwahoriModel.SG.IsLevelImageBy i p o' t ∧
      UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e ∧ (∀ v, jR (fun w => FrameComplexStructure₂ (v₂ z) w *ᵥ v w) = -(I • jR v)) ∧
      (∀ y, (p.μ.η (c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector y))).1 = (e.symm (jR (archimedeanEmbeddingVector y) : (Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)).1) ∧
      UnitaryShimuraModels.IsLieDifferentialOfUniformization dp Γ e ℓ ∧ UnitaryShimuraModels.AbS.Lie.IsDifferentialOf dp d' t (Dt : dp.V →ₗ[ℂ] d'.V) ∧
      Function.Bijective (H z ∘ₗ archimedeanMatrixAction γ₀.val) ∧ (∀ u, (H z ∘ₗ archimedeanMatrixAction γ₀.val) (fun w => FrameComplexStructure₂ (v₂ z) w *ᵥ u w) = -(I • (H z ∘ₗ archimedeanMatrixAction γ₀.val) u)) ∧
      ∀ j, (H z ∘ₗ archimedeanMatrixAction γ₀.val) (jR.symm (ℓ (Dt.symm (fr j)))) = Pi.single j 1 := by
  have step : ∀ z ∈ Metric.ball 0 r, ∃ (o' : IwahoriModel.SG.NaiveModuliObject i ℂ) (g : o'.X.A ⟶ o.X.A) (d' : o'.X.Lie)
      (fr : Fin c.D.g → d'.V) (p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC) (t : UnitaryShimuraModels.AbS.Hom p.X o'.X) (Γ : Submodule ℤ (Fin c.D.g → ℂ))
      (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) p.X.f ≃ ((Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup))
      (jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ)) (dp : p.X.Lie) (ℓ : dp.V ≃ₗ[ℂ] (Fin c.D.g → ℂ))
      (Dt : dp.V ≃ₗ[ℂ] d'.V) (ℓ' : d'.V ≃ₗ[ℂ] (Fin c.D.g → ℂ)) (γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) (δ : c.D.G),
      o.IsNaiveObjectBaseChange (σ z) o' g ∧ UnitaryShimuraModels.IsTangentBaseChange (σ z) d d' g b fr ∧ IwahoriModel.SG.IsLevelImageBy i p o' t ∧
      UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e ∧ (∀ v, jR (fun w => FrameComplexStructure₂ (v₂ z) w *ᵥ v w) = -(I • jR v)) ∧
      (∀ y, (p.μ.η (c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector y))).1 = (e.symm (jR (archimedeanEmbeddingVector y) : (Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)).1) ∧
      UnitaryShimuraModels.IsLieDifferentialOfUniformization dp Γ e ℓ ∧ UnitaryShimuraModels.AbS.Lie.IsDifferentialOf dp d' t (Dt : dp.V →ₗ[ℂ] d'.V) ∧ (∀ j, ℓ' (fr j) = Pi.single j 1) ∧
      γ ∈ GUq F ∧ δ ∈ i.K ∧ x.1 = rationalToAdelicGL₂ γ * x.1 * (c.eG δ).1 ∧
      NormalizedFrameContinuity.frameNorm (UnitaryCusps.actF γ.val (v₂ z)) = NormalizedFrameContinuity.frameNorm (v z) ∧
      (∀ u, H z (archimedeanMatrixAction γ.val u) = ℓ' (Dt (ℓ.symm (jR u)))) := fun z hz => by
    obtain ⟨o', g, d', fr, ex, K, ℓ', hbc, htan, hP, hfr, hH, hJv, -⟩ := hF z hz
    obtain ⟨p, hl, hUn⟩ := hlev z hz o' g hbc
    obtain ⟨t, Γ, e, jR, dp, ℓ, Dt, K', q', hq', hP', hK', hJ', hLv, hUf, hJR, hη, hLU, hD⟩ :=
      fibre_presentation_of_uniformised un0 pj (n₂ z hz) hl hUn d' ex hP.exp
    have hqq : 0 < q * q' := by
      have h2 := mul_pos hq hq'
      rw [show q * s * (q' * s) = q * q' * (s * s) by ring] at h2
      exact (mul_pos_iff_of_pos_right (mul_self_pos.2 hs)).1 h2
    obtain ⟨γ, hγ, δ, hδ, hx, hK⟩ := pcmp F c i o' d' ex x x K K' q q' hP hP' hqq
    have hHK : ∀ u, H z (archimedeanMatrixAction γ.val u) = ℓ' (K' u) := fun u => by rw [← hH, ← hK u]; rfl
    have hinj : Function.Injective (H z) := fun a b e => hP.bij.1 (ℓ'.injective (by rw [hH, hH, e]))
    let K₂ : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] (Fin c.D.g → ℂ) := (ℓ'.restrictScalars ℝ).toLinearMap ∘ₗ K'
    have cx := complexStructure_translated_frame (K := H z) (K' := K₂) (n₂ z hz) hγ hHK (fun u => by
      show ℓ' (K' _) = -(I • ℓ' (K' u))
      rw [hJ', map_neg, map_smul])
    refine ⟨o', g, d', fr, p, t, Γ, e, jR, dp, ℓ, Dt, ℓ', γ, δ, hbc, htan, hLv, hUf, hJR, hη, hLU, hD, hfr, hγ, hδ, hx, ?_, ?_⟩
    · exact norm_eq hinj (NormalizedFrameContinuity.neg_act ⟨γ, hγ⟩ (n₂ z hz)) (nv z hz) cx (hJv)
    · exact fun u => by rw [hHK, hK']
  let G : Set (GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) := {γ | γ ∈ GUq F ∧ ∃ δ ∈ i.K, x.1 = rationalToAdelicGL₂ γ * x.1 * (c.eG δ).1}
  obtain ⟨γ₀, ⟨hγ₀, δ₀, hδ₀, hx₀⟩, h₀⟩ := frame_one hr d₂ dv n₂ nv (G := G) (fun γ h => h.1) fun z hz => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, γ, δ, -, -, -, -, -, -, -, -, -, hγ, hδ, hx, hn, -⟩ := step z hz
    exact ⟨γ, ⟨hγ, δ, hδ, hx⟩, hn⟩
  refine ⟨γ₀, fun z hz => ?_⟩
  obtain ⟨o', g, d', fr, p, t, Γ, e, jR, dp, ℓ, Dt, ℓ', γ, δ, hbc, htan, hLv, hUf, hJR, hη, hLU, hD, hfr, hγ, hδ, hx, hn, hK⟩ := step z hz
  obtain rfl : γ = γ₀ := same_gam ui us rc (n₂ z hz) hγ hγ₀ hδ hδ₀ hx hx₀ (hn.trans (h₀ z hz).symm)
  have hH : ∀ u, (H z ∘ₗ archimedeanMatrixAction γ.val) u = ℓ' (Dt (ℓ.symm (jR u))) := hK
  refine ⟨o', g, d', fr, p, t, Γ, e, jR, dp, ℓ, Dt, hbc, htan, hLv, hUf, hJR, hη, hLU, hD, ?_, fun u => ?_, fun j => ?_⟩
  · have : ⇑(H z ∘ₗ archimedeanMatrixAction γ.val) = ℓ' ∘ Dt ∘ ℓ.symm ∘ jR := funext hH
    rw [this]
    exact ℓ'.bijective.comp (Dt.bijective.comp (ℓ.symm.bijective.comp jR.bijective))
  · rw [hH, hH, hJR, map_neg, map_neg, map_neg, map_smul, map_smul, map_smul]
  · rw [hH]
    simp [hfr]
end LevelMatrixComparison
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory AlgebraicGeometry NumberField Matrix Complex
open NeronModelInfra (SchemeHomOver)
open scoped ComplexOrder TensorProduct
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace IwahoriModel
namespace HolomorphicFrameLift
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open _root_.UnitaryShimuraModels (AbS Chart UniformisationInFamilies)
open _root_.UnitaryShimuraModels.AbS
open _root_.UnitaryShimuraModels.PeriodMap₃ (LL)
open «un-hol» PeriodFamilyFibres PeriodFibreUniformization LevelMatrixComparison _root_.IwahoriModel.UnitaryUniformisation.LevelTransferObjects
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem frame_differentiableOn_comp {n m : ℕ} {v : (Fin m → ℂ) → UnitaryCusps.InfiniteFrame F} {w : (Fin n → ℂ) → Fin m → ℂ} {s : Set (Fin n → ℂ)}
    {t : Set (Fin m → ℂ)} (h1 : DifferentiableOn ℂ v t) (h2 : DifferentiableOn ℂ w s) (h : ∀ z ∈ s, w z ∈ t) :
    DifferentiableOn ℂ (v ∘ w) s := by
  let _ : NormedAddCommGroup (Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (Fin Rank.r) ℂ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℂ (Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (Fin Rank.r) ℂ) := Matrix.normedSpace
  exact DifferentiableOn.comp h1 h2 h
theorem lift' (un0 : UnitaryShimuraModels.DifferentialInducesHom) {s : ℚ} (hs : s ≠ 0) (pj : SignedFibrePresentation s) (per : UniformisationInFamilies) (ue : ComplexPointsUniformised) (us : UniformisationSurjective) (ui : UnIff) (pc : PresCmp)
    (u : CoverUniformisationData F) {T : Type} [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] (e : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension e ℂ T] {y : Sp T ⟶ u.XC} (hy : y ≫ u.gC = specMapOfRingHom₂ (algebraMap ℂ T))
    (σ₀ : T →ₐ[ℂ] ℂ) (ch₀ : Chart T e σ₀) (j : u.J) {p₀ : IwahoriModel.SG.InfiniteLevelPoint u.c.D u.c.sC} {Z₀ : UnitaryCusps.InfiniteFrame F} (hZ₀ : UnitaryCusps.IsNeg Z₀)
    (hU₀ : IsUniformisedBy u.c p₀ Z₀ (u.x j))
    (hL₀ : ∀ o'' : IwahoriModel.SG.NaiveModuliObject u.i' ℂ, ((specMapOfRingHom₂ σ₀.toRingHom ≫ y) ≫ u.b') ≫ u.S'.c = u.S'.pt (algebraMap u.R ℂ) o'' → IwahoriModel.SG.IsImageAtLevel u.i' p₀ o'') :
    ∃ (c₁ : Chart T e σ₀) (v : (Fin e → ℂ) → UnitaryCusps.InfiniteFrame F), DifferentiableOn ℂ v (Metric.ball 0 c₁.r) ∧
      ∀ z ∈ Metric.ball 0 c₁.r, UnitaryCusps.IsNeg (v z) ∧ ∃ (p : IwahoriModel.SG.InfiniteLevelPoint u.c.D u.c.sC) (o₂ : IwahoriModel.SG.NaiveModuliObject u.i' ℂ), IwahoriModel.SG.IsImageAtLevel u.i' p o₂ ∧
        IsUniformisedBy u.c p (v z) (u.x j) ∧ ((specMapOfRingHom₂ (c₁.σ z).toRingHom ≫ y) ≫ u.b') ≫ u.S'.c = u.S'.pt (algebraMap u.R ℂ) o₂ := by
  obtain ⟨oP, ePt⟩ := exists_upperLevel_object_of_point u hy
  obtain ⟨⟨d⟩, hd⟩ := _root_.UnitaryShimuraModels.lieEx_holds T _ oP.X
  obtain ⟨f, hf, ⟨b⟩⟩ := _root_.UnitaryShimuraModels.PeriodMap₃.projective_free_after_localisation T d.V _ σ₀.toRingHom (hd d)
  let T' := Localization.Away f
  have i0 := Algebra.IsStandardSmoothOfRelativeDimension.localization_away (S := T') f
  have i1 : Algebra.IsStandardSmoothOfRelativeDimension e ℂ T' := by
    have := Algebra.IsStandardSmoothOfRelativeDimension.trans e 0 ℂ T T'
    rwa [zero_add] at this
  have i2 := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth e (R := ℂ) (S := T')
  let σ' : T' →ₐ[ℂ] ℂ := IsLocalization.Away.liftAlgHom f (f := σ₀) (Ne.isUnit hf)
  have hσ : ∀ t, σ' (algebraMap T T' t) = σ₀ t := fun t => IsLocalization.Away.lift_eq f (Ne.isUnit hf) t
  obtain ⟨o', g, bc⟩ := (IwahoriModel.SG.Done.object_baseChange_holds u.c.k u.c.D T T' (algebraMap T T')).1 u.i' oP
  obtain ⟨⟨d'⟩, -⟩ := _root_.UnitaryShimuraModels.lieEx_holds T' _ o'.X
  obtain ⟨e', -⟩ := _root_.UnitaryShimuraModels.Om.tan_e bc.1 d d'
  let Y : Sp T' ⟶ u.S'.X := specMapOfRingHom₂ (algebraMap T T') ≫ y ≫ u.b'
  have hY : Y ≫ u.S'.c = u.S'.pt ((algebraMap ℂ T').comp (algebraMap u.R ℂ)) o' := by
    have e1 : (algebraMap ℂ T').comp (algebraMap u.R ℂ) = (algebraMap T T').comp ((algebraMap ℂ T).comp (algebraMap u.R ℂ)) := by
      rw [IsScalarTower.algebraMap_eq ℂ T T']; rfl
    rw [e1, u.S'.pt_bc _ _ oP o' g bc, ← ePt]
    simp only [Y, Category.assoc]
  have exists_place_above₆ : ∀ (σ : T' →ₐ[ℂ] ℂ) (o₂ : IwahoriModel.SG.NaiveModuliObject u.i' ℂ) (g₂ : o₂.X.A ⟶ o'.X.A), o'.IsNaiveObjectBaseChange σ.toRingHom o₂ g₂ →
      ∃ p : IwahoriModel.SG.InfiniteLevelPoint u.c.D u.c.sC, IwahoriModel.SG.IsImageAtLevel u.i' p o₂ := fun σ o₂ g₂ b₂ =>
    (fibAt u.S' _ u.injC u.comp (isUnit_discriminant₇ u) hY σ b₂).2
  have e0 : specMapOfRingHom₂ σ'.toRingHom ≫ specMapOfRingHom₂ (algebraMap T T') = specMapOfRingHom₂ σ₀.toRingHom := by
    rw [← specMap_comp_eq₉]; congr 1; exact RingHom.ext hσ
  have hbase : ∀ (o₂ : IwahoriModel.SG.NaiveModuliObject u.i' ℂ) (g₂ : o₂.X.A ⟶ o'.X.A), o'.IsNaiveObjectBaseChange σ'.toRingHom o₂ g₂ →
      ∃ (p : IwahoriModel.SG.InfiniteLevelPoint u.c.D u.c.sC) (Z : UnitaryCusps.InfiniteFrame F), UnitaryCusps.IsNeg Z ∧ IsUniformisedBy u.c p Z (u.x j) ∧ IwahoriModel.SG.IsImageAtLevel u.i' p o₂ := fun o₂ g₂ b₂ =>
    ⟨p₀, Z₀, hZ₀, hU₀, hL₀ o₂ (by
      have := (fibAt u.S' _ u.injC u.comp (isUnit_discriminant₇ u) hY σ' b₂).1
      rw [← this]
      simp only [Y, ← e0, Category.assoc])⟩
  obtain ⟨chB, _, _, _, vB, _, _, dvB, hB⟩ := exists_periodFamily_at_level un0 hs pj per IwahoriModel.SG.Done.object_baseChange_holds ue us ui IwahoriModel.SG.Done.entry IwahoriModel.SG.Done.levelStructureCalculus_holds pc u.unr
    e o' d' (b.map e') σ' (u.x j) exists_place_above₆ hbase
  obtain ⟨c₁, w, dw, hw⟩ := _root_.UnitaryShimuraModels.PeriodMap₃.chart_localisation_holds T T' f e σ₀ σ' hσ ch₀ chB
  refine ⟨c₁, vB ∘ w, frame_differentiableOn_comp dvB dw (fun z hz => (hw z hz).1), fun z hz => ?_⟩
  obtain ⟨n₁, o₂, g₂, -, -, -, -, -, b₂, -, -, -, -, -, p, lp, up⟩ := hB (w z) (hw z hz).1
  refine ⟨n₁, p, o₂, lp, up, ?_⟩
  have e2 : specMapOfRingHom₂ (c₁.σ z).toRingHom = specMapOfRingHom₂ (chB.σ (w z)).toRingHom ≫ specMapOfRingHom₂ (algebraMap T T') := by
    rw [← specMap_comp_eq₉]; congr 1; exact RingHom.ext fun t => ((hw z hz).2 t).symm
  rw [← (fibAt u.S' _ u.injC u.comp (isUnit_discriminant₇ u) hY (chB.σ (w z)) b₂).1]
  simp only [Y, e2, Category.assoc]
theorem main (un0 : UnitaryShimuraModels.DifferentialInducesHom) {s : ℚ} (hs : s ≠ 0) (pj : SignedFibrePresentation s) (per : UniformisationInFamilies) (ue : ComplexPointsUniformised) (us : UniformisationSurjective) (ui : UnIff) (pc : PresCmp)
    (wd : ValueIndependentOfDatum) : PhiHol := by
  intro F _ _ _ u a T _ _ _ e _ y σ₀ hy hUa
  obtain ⟨χ, oT, gT, dT, bT, hχ, bcT, tanT, hOT⟩ := exists_chart_object_of_point u a hy hUa
  obtain ⟨j, Z₀, p₀, hZ₀, hU₀, hL', hL⟩ := basePoint_has_marked_point ui us ue u (fibOver u hy σ₀)
  have exists_place_above₆ : ∀ (σ : T →ₐ[ℂ] ℂ) (o₂ : IwahoriModel.SG.NaiveModuliObject u.i ℂ) (g₂ : o₂.X.A ⟶ oT.X.A), oT.IsNaiveObjectBaseChange σ.toRingHom o₂ g₂ →
      ∃ p : IwahoriModel.SG.InfiniteLevelPoint u.c.D u.c.sC, IwahoriModel.SG.IsImageAtLevel u.i p o₂ := fun σ o₂ g₂ b₂ =>
    (fibAt u.S _ u.injC u.comp (isUnit_discriminant₇ u) hOT σ b₂).2
  have hbase : ∀ (o₂ : IwahoriModel.SG.NaiveModuliObject u.i ℂ) (g₂ : o₂.X.A ⟶ oT.X.A), oT.IsNaiveObjectBaseChange σ₀.toRingHom o₂ g₂ →
      ∃ (p : IwahoriModel.SG.InfiniteLevelPoint u.c.D u.c.sC) (Z : UnitaryCusps.InfiniteFrame F), UnitaryCusps.IsNeg Z ∧ IsUniformisedBy u.c p Z (u.x j) ∧ IwahoriModel.SG.IsImageAtLevel u.i p o₂ := fun o₂ g₂ b₂ =>
    ⟨p₀, Z₀, hZ₀, hU₀, hL o₂ (by
      rw [← (fibAt u.S _ u.injC u.comp (isUnit_discriminant₇ u) hOT σ₀ b₂).1]
      simp only [Category.assoc])⟩
  obtain ⟨chA, lamA, crA, qA, vA, hqA, dlam, dvA, hA⟩ := exists_periodFamily_at_level un0 hs pj per IwahoriModel.SG.Done.object_baseChange_holds ue us ui IwahoriModel.SG.Done.entry
    IwahoriModel.SG.Done.levelStructureCalculus_holds pc u.unr e oT dT bT σ₀ (u.x j) exists_place_above₆ hbase
  obtain ⟨c₁, v₂, dv₂', h₂⟩ := lift' un0 hs pj per ue us ui pc u e hy σ₀ chA j hZ₀ hU₀ hL'
  obtain ⟨c, w, hle, hsig, dw, hw⟩ := _root_.UniformisedCompactification.LevelTransferObjects.chartCmp c₁ chA
  have sub : Metric.ball (0 : Fin e → ℂ) c.r ⊆ Metric.ball 0 c₁.r := Metric.ball_subset_ball hle
  have dv₂ : DifferentiableOn ℂ v₂ (Metric.ball 0 c.r) := dv₂'.mono sub
  have h₂' : ∀ z ∈ Metric.ball 0 c.r, UnitaryCusps.IsNeg (v₂ z) ∧ ∃ (p : IwahoriModel.SG.InfiniteLevelPoint u.c.D u.c.sC) (o₂ : IwahoriModel.SG.NaiveModuliObject u.i' ℂ), IwahoriModel.SG.IsImageAtLevel u.i' p o₂ ∧
      IsUniformisedBy u.c p (v₂ z) (u.x j) ∧ ((specMapOfRingHom₂ (c.σ z).toRingHom ≫ y) ≫ u.b') ≫ u.S'.c = u.S'.pt (algebraMap u.R ℂ) o₂ := fun z hz => by
    rw [hsig]; exact h₂ z (sub hz)
  let H : (Fin e → ℂ) → (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] (Fin u.c.D.g → ℂ) := fun z => LL (fun r => lamA r (w z)) ∘ₗ crA
  have hF : ∀ z ∈ Metric.ball 0 c.r, PresentedFramedFibre oT dT bT (u.x j) qA (c.σ z).toRingHom (H z) (vA (w z)) := fun z hz => by
    rw [← (hw z hz).2]; exact (hA (w z) (hw z hz).1).2
  have hlev : ∀ z ∈ Metric.ball 0 c.r, ∀ (o₃ : IwahoriModel.SG.NaiveModuliObject u.i ℂ) (g₃ : o₃.X.A ⟶ oT.X.A), oT.IsNaiveObjectBaseChange (c.σ z).toRingHom o₃ g₃ →
      ∃ p : IwahoriModel.SG.InfiniteLevelPoint u.c.D u.c.sC, IwahoriModel.SG.IsImageAtLevel u.i p o₃ ∧ IsUniformisedBy u.c p (v₂ z) (u.x j) := fun z hz o₃ g₃ b₃ => by
    obtain ⟨-, p, o₂, lp, up, h⟩ := h₂' z hz
    exact ⟨p, level_of_finer_level u h (by
      rw [← (fibAt u.S _ u.injC u.comp (isUnit_discriminant₇ u) hOT (c.σ z) b₃).1]
      simp only [Category.assoc]) lp, up⟩
  obtain ⟨γ₀, hγ⟩ := lvlCmp un0 hs pj ui us IwahoriModel.SG.Done.relCalc pc hqA c.pos (σ := fun z => (c.σ z).toRingHom) (H := H)
    (v := vA ∘ w) (v₂ := v₂) (frame_differentiableOn_comp dvA dw fun z hz => (hw z hz).1) dv₂ (fun z hz => (hA (w z) (hw z hz).1).1)
    (fun z hz => (h₂' z hz).1) hF hlev
  have hdat : ∀ z ∈ Metric.ball 0 c.r, ∃ V : Fin u.c.D.g → InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ,
      (∀ t, (H z ∘ₗ archimedeanMatrixAction γ₀.val) (V t) = Pi.single t 1) ∧ Function.Bijective (H z ∘ₗ archimedeanMatrixAction γ₀.val) ∧
      (∀ t, (H z ∘ₗ archimedeanMatrixAction γ₀.val) (fun w => FrameComplexStructure₂ (v₂ z) w *ᵥ t w) = -(I • (H z ∘ₗ archimedeanMatrixAction γ₀.val) t)) ∧
      u.π j (v₂ z) = specMapOfRingHom₂ (c.σ z).toRingHom ≫ y ∧
      u.phi a j (v₂ z) = (∏ w, ((v₂ z w).toRows₂).det) * (Matrix.of fun t q => coFr (v₂ z) (V t) (u.ε q)).det := fun z hz => by
    obtain ⟨o', g, d', fr, p, t, Γ, e', jR, dp, ℓ, Dt, hbc, htan, hLv, hUf, hJR, hη, hLU, hD, hbij, hcx, hV⟩ := hγ z hz
    obtain ⟨hn, p₂, o₂, lp, up, h⟩ := h₂' z hz
    have hP : IsUniformisedPoint u.c u.S' (algebraMap u.R ℂ) (v₂ z) (u.x j) ((specMapOfRingHom₂ (c.σ z).toRingHom ≫ y) ≫ u.b') := by
      refine ⟨?_, p₂, o₂, lp, up, h⟩
      rw [Category.assoc, u.pb.w, ← Category.assoc, fibOver u hy, Category.id_comp]
    have hpi := pi_eq ui u hn (fibOver u hy (c.σ z)) hP
    refine ⟨fun r => jR.symm (ℓ (Dt.symm (fr r))), hV, hbij, hcx, hpi, ?_⟩
    have spec := PhiValueChangeOfFrame.phiValue_spec (wd F u a j (v₂ z) hn)
    have e1 : u.pt j (v₂ z) = specMapOfRingHom₂ ((c.σ z).toRingHom.comp χ) ≫ (u.ω.aff a).fromSpec := by
      show u.π j (v₂ z) ≫ u.b' ≫ u.p = _
      rw [hpi, specMap_comp_eq₉, Category.assoc, Category.assoc, hχ]
    exact spec _ o' d' (g ≫ gT) fr p t Γ e' jR dp ℓ (Dt : dp.V →ₗ[ℂ] d'.V) (fun r => Dt.symm (fr r)) e1 (baseChange_comp₃ bcT hbc)
      (_root_.UnitaryShimuraModels.Om.tan_comp tanT htan) hLv hUf hJR hη hLU hD (fun r => by simp)
  choose! V hV hbij hcx hpi hphi using hdat
  have hol : ∀ t, DifferentiableOn ℂ (fun z => (H z ∘ₗ archimedeanMatrixAction γ₀.val) t) (Metric.ball 0 c.r) := fun t => by
    simp only [H, LinearMap.comp_apply, Fintype.linearCombination_apply]
    exact DifferentiableOn.fun_sum fun r _ => (show DifferentiableOn ℂ (fun z => lamA r (w z)) (Metric.ball 0 c.r) from
      (dlam r).comp dw fun z hz => (hw z hz).1).const_smul (crA (archimedeanMatrixAction γ₀.val t) r)
  refine ⟨c, j, v₂, dv₂, ?_, fun z hz => ⟨(h₂' z hz).1, hpi z hz⟩⟩
  exact (HolomorphicDeterminantProduct.holPhi hol hbij dv₂ (fun z hz => (h₂' z hz).1) hcx hV u.ε).congr fun z hz => hphi z hz
end HolomorphicFrameLift
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
theorem periodFramesHolomorphic_of_uniformisation (ui : UnIff) (us : UniformisationSurjective) (wd : ValueIndependentOfDatum) (per : _root_.UnitaryShimuraModels.UniformisationInFamilies) (un0 : _root_.UnitaryShimuraModels.DifferentialInducesHom) : PhiHol := by
  obtain ⟨s, hs, pj⟩ := PeriodFamilyFibres.exists_signedFibrePresentation fibrePresentation_holds
  exact HolomorphicFrameLift.main un0 hs pj per (complexPointsUniformised_of_landherr landherrSplitUnitary₂ un0 UnitarySimilitudeShimura.un IwahoriModel.SG.Done.entry) us ui presCmp wd
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel.SG
theorem mod_v4All_hol (hHol : IwahoriModel.PhiHol) : V4All :=
  mod_v4All IwahoriModel.valueIndependentOfDatum_holds IwahoriModel.phi_nonvanishing_holds hHol IwahoriModel.UnitaryUniformisation.DiagonalUnitaryReduction.finRed
theorem v4All : V4All :=
  mod_v4All_hol (IwahoriModel.periodFramesHolomorphic_of_uniformisation IwahoriModel.uniformisationRelationIff_holds IwahoriModel.uniformisationSurjective_holds IwahoriModel.valueIndependentOfDatum_holds _root_.UnitaryShimuraModels.Done.per UnitarySimilitudeShimura.un0)
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
def CorExY : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' i'' : Lev D) (δ : D.G) (R : Type)
  [CommRing R] [IsDedekindDomain R] [CharZero R] (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (S' : Sh i' s₀) (S'' : Sh i'' s₀)
  (ω : Coc S.X) (o : HodgeBundleLieFrames S ω) (l : ℕ), Function.Injective s₀ → i.Ok s₀ → i'.Ok s₀ → i''.Ok s₀ →
  IsUnit (i.m : R) → IsUnit (i'.m : R) → IsUnit (i''.m : R) →
  i'.K ≤ i.K → i''.K ≤ i'.K → (∀ a ∈ i.K, ∀ b ∈ i'.K, a * b * a⁻¹ ∈ i'.K) → (∀ a ∈ i.K, ∀ b ∈ i''.K, a * b * a⁻¹ ∈ i''.K) →
  (∀ a ∈ i'.K, δ⁻¹ * a * δ ∈ i.K) → (∀ a ∈ i''.K, δ * a * δ⁻¹ ∈ i'.K) →
  (∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ) →
  Smooth S.f → Smooth S'.f → Smooth S''.f →
  (∀ (Δ : Type) [Group Δ] [Finite Δ] (π : i.K →* Δ), Function.Surjective π → (∀ a, π a = 1 ↔ a.1 ∈ i''.K) →
    ¬ l ∣ Nat.card Δ) →
  ∃ (c : UniformisedCompactification.Cor l S.f ω) (e : c.Y ≅ S'.X) (π : i.K →* c.Δ), HeckePointDescription S S' 1 (e.inv ≫ c.p₁) ∧ HeckePointDescription S S' δ (e.inv ≫ c.p₂) ∧
    Function.Surjective π ∧ (∀ a, π a = 1 ↔ a.1 ∈ i'.K) ∧ (∀ a : i.K, HeckePointDescription S' S' (a.1⁻¹) (e.inv ≫ c.σ (π a) ≫ e.hom)) ∧
    (∀ a : i.K, δ⁻¹ * a.1 * δ ∈ i.K → π a ∈ c.Δ') ∧
    (∀ x ∈ c.Δ', ∃ a : i.K, π a = x ∧ δ⁻¹ * a.1 * δ ∈ i.K) ∧ ThetaDet o c.p₁ c.p₂ c.θ ∧ ThetaRel S' o e c.p₁ c.p₂ c.θ δ ∧
    ∀ (ℓ : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (ρ : R →+* κ) (Z : SmallScheme₄) (h : Z ⟶ Sp κ) (b : Z ⟶ S.X)
      (s : ∀ a, Γ(Z, b ⁻¹ᵁ ω.U a)), ℓ.Prime → (ℓ : κ) = 0 → ¬ ℓ ∣ l → IsPullback b h S.f (spm ρ) →
      ω.Sec b (ℓ - 1) s → (∀ (T : Type) [CommRing T] (z : Sp T ⟶ Z) (a : ω.I) (ha : ⊤ ≤ z ⁻¹ᵁ (b ⁻¹ᵁ ω.U a))
        (φ : Γ(S.X, ω.U a) →+* T) (v : NaiveModuliObject i T) (e : v.X.Lie) (gv : v.X.A ⟶ (o.u a).X.A)
        (bs : Module.Basis (Fin D.g) T e.V) (M : Matrix (Fin D.g) (Fin D.g) T), z ≫ b = spm φ ≫ (ω.aff a).fromSpec →
        (o.u a).IsNaiveObjectBaseChange φ v gv → IsTangentBaseChange φ (o.d a) e gv (o.f a) bs → IsHasseMatrix ℓ v.X e bs M → evalAt _ _ ha (s a) = M.det) →
      c.Compat h b (ℓ - 1) s
open LevelQuotientFiniteness in
theorem corExY_of_heckeR_galAct (hHR : HeckeR) (hGA : GalAct) (ob : ObjectBaseChange₂) (hTG : ThetaGlob) (hSu : HeckeMapSurjective) (hCR : HeckeCompR)
    (hLF : LevFin) : CorExY := by
  intro k _ _ D i i' i'' δ R _ _ _ s₀ S S' S'' ω o l hinj hok hok' hfullLevelValid hm hm' hm'' h1 h2 hn1 hn2 hd1 hd2 hMδ hsm hsm' hsm'' hord
  have c1 : ∀ a ∈ i'.K, (1 : D.G)⁻¹ * a * 1 ∈ i.K := fun a ha => by simpa using h1 ha
  have c3 : ∀ a ∈ i''.K, δ⁻¹⁻¹ * a * δ⁻¹ ∈ i'.K := fun a ha => by simpa using hd2 a ha
  have c4 : ∀ a ∈ i''.K, (1 : D.G)⁻¹ * a * 1 ∈ i.K := fun a ha => by simpa using h1 (h2 ha)
  have a1 : ∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • (1 : D.G) • y ∈ D.Λ ∧ M • (1 : D.G)⁻¹ • y ∈ D.Λ :=
    ⟨1, Nat.one_pos, by simp, fun y hy => by simp [hy]⟩
  have ainv : ∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • δ⁻¹ • y ∈ D.Λ ∧ M • δ⁻¹⁻¹ • y ∈ D.Λ := by
    obtain ⟨M, hM0, hMu, hMl⟩ := hMδ
    exact ⟨M, hM0, hMu, fun y hy => ⟨(hMl y hy).2, by simpa using (hMl y hy).1⟩⟩
  obtain ⟨p₁, f₁, fin₁, et₁, pt₁, -⟩ := hHR k D i i' 1 R s₀ S S' hinj hok hok' c1 (Or.inl inferInstance) hm hm' hsm hsm' a1
  obtain ⟨p₂, f₂, fin₂, et₂, pt₂, -⟩ := hHR k D i i' δ R s₀ S S' hinj hok hok' hd1 (Or.inl inferInstance) hm hm' hsm hsm' hMδ
  obtain ⟨q, fq, isFinite_q, etale_q₂, ptq, -⟩ := hHR k D i' i'' δ⁻¹ R s₀ S' S'' hinj hok' hfullLevelValid c3 (Or.inl inferInstance) hm' hm'' hsm' hsm'' ainv
  obtain ⟨c, fc, -, -, ptc, -⟩ := hHR k D i i'' 1 R s₀ S S'' hinj hok hfullLevelValid c4 (Or.inl inferInstance) hm hm'' hsm hsm'' a1
  have hp₁ : HeckePointDescription S S' 1 p₁ := ⟨f₁, pt₁⟩
  have hp₂ : HeckePointDescription S S' δ p₂ := ⟨f₂, pt₂⟩
  have hq : HeckePointDescription S' S'' δ⁻¹ q := ⟨fq, ptq⟩
  have hqc : q ≫ p₂ = c := hCR k D R s₀ i'' i' i S'' S' S δ⁻¹ δ 1 q p₂ c hinj hfullLevelValid hok' hok hq hp₂ ⟨fc, ptc⟩
    (by simp [one_mem])
  have surjective_fst₂ := hSu k D i i' 1 R s₀ S S' p₁ hinj hok hok' hm hm' c1 fin₁ et₁ hp₁
  have surjective_snd := hSu k D i i' δ R s₀ S S' p₂ hinj hok hok' hm hm' hd1 fin₂ et₂ hp₂
  have surjective_q₂ := hSu k D i' i'' δ⁻¹ R s₀ S' S'' q hinj hok' hfullLevelValid hm' hm'' c3 isFinite_q etale_q₂ hq
  obtain ⟨Δ, _, π, σ, πs, πk, gal, hσ⟩ := hGA k D i i' R s₀ S S' p₁ hinj hok hok' hm hm' hsm hsm' h1 hn1 hp₁
  obtain ⟨Γ', _, π', σ', πs', πk', gal', -⟩ := hGA k D i i'' R s₀ S S'' (q ≫ p₂) hinj hok hfullLevelValid hm hm'' hsm hsm''
    (h2.trans h1) hn2 (hqc ▸ ⟨fc, ptc⟩)
  have finΔ := fin_lev hLF h1 π πs πk
  have finΓ := fin_lev hLF (h2.trans h1) π' πs' πk'
  obtain ⟨θ, cL, cR, dU, rel⟩ := hTG k D i i' δ R s₀ S S' ω o p₁ p₂ hinj hok hok' hm hm' hsm hsm' h1 hd1 hp₁ hp₂ hMδ
  let Δ' : Subgroup Δ := (i.K.comap ((MulAut.conj δ⁻¹).toMonoidHom.comp i.K.subtype)).map π
  have inv₂ : ∀ d ∈ Δ', σ d ≫ p₂ = p₂ := by
    rintro _ ⟨a, ha, rfl⟩
    have ha' : δ⁻¹ * a.1 * δ ∈ i.K := by simpa using ha
    refine hCR k D R s₀ i' i' i S' S' S a.1⁻¹ δ δ (σ (π a)) p₂ p₂ hinj hok' hok' hok (hσ a) hp₂ hp₂ ?_
    simpa [mul_assoc] using i.K.inv_mem ha'
  let C : UniformisedCompactification.Cor l S.f ω :=
    { Y := S'.X, p₁ := p₁, p₂ := p₂, ov := by rw [f₂, f₁], fin₁ := fin₁, et₁ := et₁, fin₂ := fin₂, et₂ := et₂,
      surjective_fst₂ := surjective_fst₂, surjective_snd := surjective_snd, Δ := Δ, finΔ := finΔ, σ := σ, gal := gal, Δ' := Δ', inv₂ := inv₂,
      Y' := S''.X, q := q, isFinite_q := isFinite_q, etale_q₂ := etale_q₂, surjective_q₂ := surjective_q₂, Γ := Γ', finΓ := finΓ, σ' := σ', gal' := gal',
      ord := hord Γ' π' πs' πk', θ := θ, θ₁ := cL, θ₂ := cR }
  refine ⟨C, Iso.refl _, π, ?_, ?_, πs, πk, fun a => ?_, fun a ha => ⟨a, by simpa using ha, rfl⟩,
    by rintro _ ⟨a, ha, rfl⟩; exact ⟨a, rfl, by simpa using ha⟩, ?_, rel, ?_⟩
  · show HeckePointDescription S S' 1 (𝟙 S'.X ≫ p₁); rw [Category.id_comp]; exact hp₁
  · show HeckePointDescription S S' δ (𝟙 S'.X ≫ p₂); rw [Category.id_comp]; exact hp₂
  · show HeckePointDescription S' S' (a.1⁻¹) (𝟙 S'.X ≫ σ (π a) ≫ 𝟙 S'.X); rw [Category.id_comp, Category.comp_id]; exact hσ a
  · intro T _ y a a' h φ₁ φ₂ v₁ v₂ e₁ e₂ g₁ g₂ b₁ b₂ x₁ x₂ u₁ u₂ t₁ t₂
    obtain ⟨φ, -, -, Dφ, N, k₁, -, -, k₄, k₅, k₆⟩ := dU T y a a' h φ₁ φ₂ v₁ v₂ e₁ e₂ g₁ g₂ b₁ b₂ x₁ x₂ u₁ u₂ t₁ t₂
    exact ⟨φ, Dφ, N, k₁, k₄, k₅, k₆⟩
  · intro ℓ κ _ _ ρ Z h b s hp hκ _ _ _ hsv T _ y z₁ z₂ q₁ q₂ _ a a' h₁ h₂ h₃
    exact HasseInvariantCharts.compat ob hok.2.2 o dU hp hκ h b s hsv T y z₁ z₂ q₁ q₂ a a' h₁ h₂ h₃
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open CategoryTheory.Limits
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace IwahoriModel
namespace SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
def FamExY : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : IwahoriModel.UnitaryPELSetting F) (p q n : ℕ) (hq : 5 ≤ q)
  (hn : 4 * Rank.r + 10 ≤ n) (R : Type) [CommRing R] [IsDedekindDomain R] [CharZero R] [Algebra R ℂ] (s₀ : 𝓞 c.k →+* R)
  (S : Sh (principalLevel₃ c.D n q (by omega) (by omega)) s₀) (ω : Coc S.X) (o : HodgeBundleLieFrames S ω) (XC : SmallScheme₄) (fC : XC ⟶ Sp ℂ)
  (b : XC ⟶ S.X) (u : UnitaryCusps.Unif F fC ω b) (xj : u.J → IwahoriModel.GUa F) (ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r),
  UnitaryLift.Unr F → p.Prime → q.Prime → q ≠ p → q ∣ n → Function.Injective s₀ → Function.Injective (algebraMap R ℂ) →
  (algebraMap R ℂ).comp s₀ = c.sC → (principalLevel₃ c.D n q (by omega) (by omega)).Ok s₀ → IsUnit (n : R) → Smooth S.f →
  IsPullback b fC S.f (spm (algebraMap R ℂ)) → IwahoriModel.IsReps c (principalLevel₃ c.D n q (by omega) (by omega)) xj →
  (∀ j Z, UnitaryCusps.IsNeg Z → IwahoriModel.IsUniformisedPoint c S (algebraMap R ℂ) Z (xj j) (u.π j Z ≫ b)) →
  (∀ j (γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F), γ ∈ u.Γ j ↔ γ ∈ IwahoriModel.GUq F ∧
    ∃ k ∈ IwahoriModel.Kof c (principalLevel₃ c.D n q (by omega) (by omega)), IwahoriModel.rationalToAdelicGL₂ γ * (xj j).1 = (xj j).1 * k.1) →
  (∀ a j Z, UnitaryCusps.IsNeg Z → IwahoriModel.PhiAt c ε o a (u.π j Z ≫ b) Z (xj j) (u.φ a j Z)) →
  (∀ a j Z, UnitaryCusps.IsNeg Z → ¬ (⊤ ≤ (u.π j Z ≫ b) ⁻¹ᵁ ω.U a) → u.φ a j Z = 0) →
  LatAt c p q n hq hn →
  ∃ (𝒞 : Type) (cf : 𝒞 → UniformisedCompactification.Cor p S.f ω),
    (∀ (j : u.J) (g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) (one : Fin Rank.r) (T₀ : ℕ), UnitaryCusps.IsUni g → ∃ (g' : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) (T : ℕ) (x : 𝒞),
      UnitaryCusps.IsUni g' ∧ UnitaryCusps.cuspSubspace g' one = UnitaryCusps.cuspSubspace g one ∧ T₀ ≤ T ∧ (cf x).AdaptedR u j g' one T) ∧
    (∀ x, ThetaHasseCompatible o (cf x)) ∧ ∀ x, Nonempty (HeckeCorrAtLevel S (cf x))
open SmoothSourceUnits in
theorem famExY_of (hC : CorExY) (hA : IwahoriModel.AdaptU) (hE : EtForR) : FamExY := by
  intro F _ _ _ c p q n hq hn R _ _ _ _ s₀ S ω o XC fC b u xj ε hU hp hqp hqne hqn hs₀ hψ hsC hok hnu hsm hpb hR hpt hΓ
    hφ hφ0 hLat
  have hm1 : IsUnit (((principalLevel₃ c.D n q (by omega) (by omega)).m : ℕ) : R) := by
    show IsUnit ((1 : ℕ) : R)
    simp
  have key : ∀ x : {x : u.J × GL (UnitaryLift.EvenUnitaryIndex Rank.r) F × Fin Rank.r × ℕ // UnitaryCusps.IsUni x.2.1}, ∃ cor : UniformisedCompactification.Cor p S.f ω,
      (∃ (g' : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) (T : ℕ), UnitaryCusps.IsUni g' ∧ UnitaryCusps.cuspSubspace g' x.1.2.2.1 = UnitaryCusps.cuspSubspace x.1.2.1 x.1.2.2.1 ∧
        x.1.2.2.2 ≤ T ∧ cor.AdaptedR u x.1.1 g' x.1.2.2.1 T) ∧ ThetaHasseCompatible o cor ∧ Nonempty (HeckeCorrAtLevel S cor) := by
    rintro ⟨⟨j, g, one, T₀⟩, hg⟩
    obtain ⟨Λ, hΛ, hfg, hsp, huni, hb⟩ := hLat (xj j)
    obtain ⟨g', a, r, hg', ha, hcw, hT, hal, hmv, hct⟩ :=
      UnitaryCusps.adaptBasis F Λ q g one T₀ hfg hsp hqp (by omega) huni hg
    obtain ⟨δ, M, M₁, M₂, e, h₁, h₂, hδ, hM, hdv, hmvδ, hK1, hK2, hn1, hn2, hc1, hc2, hcard⟩ := hb a r ha hmv
    have hu0 : IsUnit (M : R) := unit_of_dvd hnu ((Dvd.intro _ rfl).trans ((Dvd.intro _ rfl).trans hdv))
    have hu1 : IsUnit (M₁ : R) := unit_of_dvd hnu ((Dvd.intro_left _ rfl).trans ((Dvd.intro _ rfl).trans hdv))
    have hu2 : IsUnit (M₂ : R) := unit_of_dvd hnu ((Dvd.intro_left _ rfl).trans hdv)
    have hm1' : IsUnit ((((principalLevel₃ c.D n q (by omega) (by omega)).full M₁ h₁).m : ℕ) : R) := by
      show IsUnit (((1 * M₁ : ℕ)) : R)
      simpa using hu1
    have hm2' : IsUnit ((((principalLevel₃ c.D n q (by omega) (by omega)).full M₂ h₂).m : ℕ) : R) := by
      show IsUnit (((1 * M₂ : ℕ)) : R)
      simpa using hu2
    have hok' : ((principalLevel₃ c.D n q (by omega) (by omega)).full M₁ h₁).Ok s₀ := hok
    have hfullLevelValid : ((principalLevel₃ c.D n q (by omega) (by omega)).full M₂ h₂).Ok s₀ := hok
    obtain ⟨S'⟩ := (IwahoriModel.SG.Done.shEx c.k c.D _ R s₀ hs₀ hok').1
    obtain ⟨S''⟩ := (IwahoriModel.SG.Done.shEx c.k c.D _ R s₀ hs₀ hfullLevelValid).1
    have hsm' : Smooth S'.f := by
      obtain ⟨f, -, _, -, hf⟩ := hE c.k c.D _ M₁ h₁ R s₀ S S' hs₀ hok hm1 hu1 hsm
      rw [← hf.1]
      exact smooth_src f S.f
    have hsm'' : Smooth S''.f := by
      obtain ⟨f, -, _, -, hf⟩ := hE c.k c.D _ M₂ h₂ R s₀ S S'' hs₀ hok hm1 hu2 hsm
      rw [← hf.1]
      exact smooth_src f S.f
    obtain ⟨cor, e', π, hk1, hk2, hπ, hker, hσ, hΔ', hΔ'', hθ, hθr, hcomp⟩ := hC c.k c.D _ _ _ δ R s₀ S S' S'' ω o p hs₀ hok hok'
      hfullLevelValid hm1 hm1' hm2' hK1 hK2 hn1 hn2 hc1 hc2 ⟨M, hM, hu0, hmvδ⟩ hsm hsm' hsm'' hcard
    refine ⟨cor, ⟨g', q ^ r, hg', hcw, hT, ?_⟩, fun ℓ κ _ _ ρ Z h b' s => hcomp ℓ κ ρ Z h b' s,
      ⟨⟨_, S', e', δ, π, hok', rfl, hm1', hK1, hn1, hc1, ⟨M, hM, hu0, hmvδ⟩, hk1, hk2, hσ, hΔ''⟩⟩⟩
    refine hA F c _ _ R s₀ S S' ω o p cor e' π δ XC fC b u xj j g' a one (q ^ r) ε hU hs₀ hψ hsC hok hok' hn hn rfl hpb hR
      hpt hΓ hφ hφ0 hK1 hc1 hk1 hk2 hπ hker hσ hΔ' hθ hθr ha hal hδ ?_
    intro γ hγ hst
    obtain ⟨hγq, k, hk, ek⟩ := (hΓ j γ).1 hγ
    have hγu : UnitaryCusps.IsUni γ := AdelicLatticeRationalPoints.uni_core hγq hk ek
    have hcong : ∀ v ∈ Λ, ∃ v' ∈ Λ, γ.val *ᵥ v - v = n • v' := fun v hv => by
      obtain ⟨y', hy', e⟩ := AdelicLatticeRationalPoints.lev_core (i := principalLevel₃ c.D n q (by omega) (by omega)) rfl (by show 0 < n; omega) hk ek
        (show v ∈ IwahoriModel.rationalLatticeSet c (xj j) by rw [← hΛ]; exact hv)
      exact ⟨y', by rw [← SetLike.mem_coe, hΛ]; exact hy', e⟩
    have hst' : ∀ v, γ.val *ᵥ v ∈ UnitaryCusps.cuspSubspace g one ↔ v ∈ UnitaryCusps.cuspSubspace g one := by rwa [← hcw]
    have hc := hct n γ hγu hst' hcong
    have hau : UnitaryCusps.IsUni (a * γ * a⁻¹) := UnitaryCusps.LocalisedAdaptedBasis.uni_mul (UnitaryCusps.LocalisedAdaptedBasis.uni_mul ha hγu) (UnitaryCusps.LocalisedAdaptedBasis.uni_inv ha)
    obtain ⟨-, k', hk', e'⟩ := AdelicLatticeRationalPoints.cong_core (x := xj j) (i := principalLevel₃ c.D n q (by omega) (by omega)) rfl
      (by show 0 < n; omega) hau (fun y hy => by
        obtain ⟨v', hv', e⟩ := hc y (by rw [← SetLike.mem_coe, hΛ]; exact hy)
        exact ⟨v', by rw [← hΛ]; exact hv', e⟩)
    exact ⟨k', hk', e'⟩
  choose cf hcf using key
  refine ⟨_, cf, fun j g one T₀ hg => ?_, fun x => (hcf x).2.1, fun x => (hcf x).2.2⟩
  obtain ⟨g', T, h1, h2, h3, h4⟩ := (hcf ⟨⟨j, g, one, T₀⟩, hg⟩).1
  exact ⟨g', T, ⟨⟨j, g, one, T₀⟩, hg⟩, h1, h2, h3, h4⟩
end SG
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace SmoothModelCorrVanishingAtLevel
open LocalizationAwayDedekind ComplexFibreSmooth TorsionCardOrdinaryPoint SmoothStageTransfer
theorem smoothModelWithCorrVanishing_at (hMC : UnitaryCusps.MainCov)
    (hSA : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], UnitaryLift.Unr F → UnitaryCusps.SiegAll F) (hSmU : IwahoriModel.SmU)
    (hVT : UniformisationWithRepresentatives) (hFam : FamExY) (hOm : HodgeLineBundleExists) (hHV : HasseVal) (hHO : HasseOrd) (hF : ShField)
    {F : Type} [Field F] [NumberField F] [IsCMField F] (hU : UnitaryLift.Unr F) (c : IwahoriModel.UnitaryPELSetting F)
    (sQ : 𝓞 c.k →+* AlgebraicClosure ℚ) (σ : AlgebraicClosure ℚ →+* ℂ) (hσ : σ.comp sQ = c.sC) {p q n : ℕ}
    (hp : p.Prime) (hq : 5 ≤ q) (hn : 4 * Rank.r + 10 ≤ n) (hqP : q.Prime) (hqp : q ≠ p) (hqn : q ∣ n)
    (hLat : LatAt c p q n hq hn) :
    SmoothModelWithCorrVanishing (Rank.r ^ 2 * Fintype.card (InfinitePlace F)) p c.D (principalLevel₃ c.D n q (by omega) (by omega)) sQ σ := by
  obtain ⟨R, iR, iD, iZ, ψ, s₀, S, hψ, hψs, hft, hok, hs₀, hun, hsm, SC, jM, j, pj, cj, ptj⟩ :=
    stage hSmU hF hU c sQ σ hσ (principalLevel₃ c.D n q (by omega) (by omega)) hqn
  obtain ⟨ω, ⟨o⟩⟩ := hOm c.k c.D _ R s₀ S hs₀ hok
  letI : Algebra R ℂ := (σ.comp ψ).toAlgebra
  have hinj : Function.Injective (algebraMap R ℂ) := σ.injective.comp hψ
  have hcomp : (algebraMap R ℂ).comp s₀ = c.sC := by
    show (σ.comp ψ).comp s₀ = _
    rw [RingHom.comp_assoc, hψs, hσ]
  haveI : FaithfulSMul R ℂ := (faithfulSMul_iff_algebraMap_injective R ℂ).2 hinj
  have pj' : IsPullback j SC.f S.f (spm (algebraMap R ℂ)) := pj
  obtain ⟨ε, u, xj, hr, hpt, hΓ, hφ, hφ0⟩ := hVT F c _ R s₀ S ω o SC.X SC.f j hU hs₀ hinj hcomp hok hn rfl pj'
  haveI := hsm
  obtain ⟨𝒞, cf, hAd, hCH, hHk⟩ := hFam F c p q n hq hn R s₀ S ω o SC.X SC.f j u xj ε hU hp hqP hqp hqn hs₀ hinj hcomp
    hok hun (SmoothOfRelativeDimension.smooth (UnitaryCusps.unitaryDomainDim F) S.f) pj' hr hpt hΓ hφ hφ0 hLat
  obtain ⟨-, hqc, hse⟩ := sh_fin S
  haveI : EtaleCohomologyTheory.IsQuasiCompactSeparated S.X := ⟨QuasiCompact.compactSpace_of_compactSpace S.f, sep_of S.f⟩
  have hCd : UnitaryCusps.Codim F := UnitaryCusps.codim_of_unr F hU
  obtain ⟨r₂, hr₂, hmain⟩ := hMC F p R S.X SC.X S.f ω SC.f j u 𝒞 cf hCd pj' (hSA F hU) hAd
  unfold SmoothModelWithCorrVanishing
  refine ⟨R, iR, iD, ψ, s₀, S, ω, 𝒞, cf, fun x => (hHk x).some, hψ, hψs, hft, hok, by rw [dim_eq]; exact hsm, ⟨SC, jM, j, pj, cj, ptj⟩,
    r₂ * (p : R), mul_ne_zero hr₂ (Nat.cast_ne_zero.2 hp.ne_zero), ?_⟩
  intro ℓ κ _ _ ρ hℓ hκ hρ Z h a ha
  rw [map_mul, map_natCast] at hρ
  have hρ₂ := left_ne_zero_of_mul hρ
  have hρp := right_ne_zero_of_mul hρ
  have hnd : ¬ ℓ ∣ p := fun hd => hρp (by rw [← (Nat.prime_dvd_prime_iff_eq hℓ hp).1 hd]; exact hκ)
  obtain ⟨s, hsec, hsv⟩ := hHV c.k c.D _ R s₀ S ω o ℓ κ ρ Z h a hs₀ hok hℓ hκ ha
  obtain ⟨hcpt, hvan⟩ := hmain κ ρ hρ₂ Z h a ha (ℓ - 1) s (by have := hℓ.two_le; omega) hsec
    (fun x => hCH x ℓ κ ρ Z h a s hℓ hκ hnd ha hsec hsv)
  refine ⟨ω.nz a s, fun z v _ hv => ord_pt Done.object_baseChange_holds hHO hok.2.2 o hℓ hκ ρ a s hsec hsv z v hv, ?_, ?_⟩
  · rw [dim_eq]
    exact hcpt
  · intro Y π₀ _ _ hcov
    rw [dim_eq]
    exact hvan hρp Y π₀ hcov
end SmoothModelCorrVanishingAtLevel
theorem v4AllY_of (hMC : UnitaryCusps.MainCov)
    (hSA : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], UnitaryLift.Unr F → UnitaryCusps.SiegAll F) (hSmU : IwahoriModel.SmU)
    (hVT : UniformisationWithRepresentatives) (hHR : HeckeR) (hGA : GalAct) (ob : ObjectBaseChange₂) (hTG : ThetaGlob) (hSu : HeckeMapSurjective) (hCR : HeckeCompR)
    (hLF : LevFin) (hA : IwahoriModel.AdaptU) (hE : EtForR) (hLL : LatLev) (hOm : HodgeLineBundleExists) (hHV : HasseVal)
    (hHO : HasseOrd) (hF : ShField) : V4AllY := by
  intro F _ _ _ hU c sQ σ hσ p hp
  obtain ⟨q, hq, hqP, hqp, hLat⟩ := hLL F c p hU hp
  exact ⟨q, by omega, q, hqP.pos, fun n hn hqn =>
    SmoothModelCorrVanishingAtLevel.smoothModelWithCorrVanishing_at hMC hSA hSmU hVT (famExY_of (corExY_of_heckeR_galAct hHR hGA ob hTG hSu hCR hLF) hA hE) hOm hHV hHO hF hU c sQ σ
      hσ hp hq hn hqP hqp hqn (hLat n hn hqn)⟩
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
theorem v4AllY (hY : UnitaryCusps.MainCov) : V4AllY :=
  have h := main_hasse
  have hPh : IwahoriModel.PhiIn := IwahoriModel.CoverUniformization.phiIn_of IwahoriModel.valueIndependentOfDatum_holds IwahoriModel.phi_nonvanishing_holds
    (IwahoriModel.periodFramesHolomorphic_of_uniformisation IwahoriModel.uniformisationRelationIff_holds IwahoriModel.uniformisationSurjective_holds IwahoriModel.valueIndependentOfDatum_holds _root_.UnitaryShimuraModels.Done.per UnitarySimilitudeShimura.un0)
  have hHR : HeckeR := main_heckeR (main_heckeExtensionOverDedekind homSpread_holds)
  v4AllY_of hY UnitaryCusps.siegAll IwahoriModel.CoverUniformization.smoothUniformisation_holds
    (IwahoriModel.uniformisationWithRepresentatives_of_finiteReduction IwahoriModel.CoverUniformization.uniIff IwahoriModel.CoverUniformization.uniSurj IwahoriModel.CoverUniformization.uniEx IwahoriModel.arith_stabiliser_at_level hPh IwahoriModel.UnitaryUniformisation.DiagonalUnitaryReduction.finRed)
    hHR (galoisAction_of_heckeMaps hHR main_heckeCompR) Done.object_baseChange_holds (main_thetaGlob homSpread_holds) heckeMapSurjective_holds main_heckeCompR levFin_holds
    (IwahoriModel.CoverUniformization.adaptU_of hPh) etale_forget_level_holds latticeLevel_holds h.2.2.2.1 h.2.1 h.2.2.1 shimuraField_holds
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
namespace IwahoriModel
open IwahoriModel.LocDone IwahoriModel.SG.Done IwahoriModel.IsogenyCorrespondence IwahoriModel.IsogenyCorrespondence.Done
theorem ordAll_holds : OrdAll := ordAll' cmPoint_holds orbitStatement_holds₂ locEnd UniformisedCompactification.cmpAll traitQ
theorem hkIsogU : SG.HomBaseChangeLift.HeckeMapAffineIsogeny := SG.heckeMapAffineIsogeny_of_dedekind (SG.main_heckeMapsOverDedekind (SG.main_heckeExtensionOverDedekind SG.homSpread_holds))
theorem pack : Pack :=
  packOf uniformisationTheorem_holds locEnd (isCorrU_of objAt') SG.v4All shEx corLoc cjPts' cjEt' objAt' MiddleDegreeVanishing.HeckeCorrespondence.cloPts ordAll_holds traitQ UniformisedCompactification.cmpAll
    fun p _ => by
      have := MiddleDegreeVanishing.IdealConjugateAction.coefZMod p
      exact ⟨EtaleDuality.mainS _ _, injOfOf p (EtaleDuality.mainV4 _ _)⟩
theorem packT_of (hY : UnitaryCusps.MainCov) : TowerGeometricDataExists :=
  packTOf unitaryLevelProduct_holds (uniformisation_groups_of_inputs grpEx uniformisationQuotientInputs_holds smoothUniformisation_of_majorant settEx UniformisedCompactification.cmpAll) cofEx fullK (twUp shEx UniformisedCompactification.cmpAll ambEx objAt' MiddleDegreeVanishing.HeckeCorrespondence.cloPts) (twC shEx SG.shimuraField_holds) repsCard
    (isCorrG (holomorphicIsogenySpreading_of_uniformised complexPointsUniformised_holds) uniformisationRelationIff_holds uniformisationSurjective_holds complexPointsUniformised_holds objAt') locEnd (SG.v4AllY hY) shEx
    (SG.galoisAction_of_heckeMaps SG.mod_heckeR SG.main_heckeCompR) SG.levFin_holds dict cjEx' corrOf' cjPts' cjEt' objAt' ordAll_holds traitQ UniformisedCompactification.cmpAll
theorem vanOfT : VanOfT := vanOfTOf hsLevelR heckeRingTransfer_holds actLoc unitaryLevelProduct_holds
end IwahoriModel
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace IwahoriModel
open IwahoriModel.SG (Dat Lev Sh NaiveModuliObject)
namespace HeckeBaseChange

theorem exists_lift_isPullback {C : Type*} [Category C] {X₀ S X' S' B B' : C} {j₀ : X₀ ⟶ S} {f₀ : X₀ ⟶ B'} {f : S ⟶ B}
    {m : B' ⟶ B} (h₀ : IsPullback j₀ f₀ f m) {jX : X' ⟶ S'} {f' : X' ⟶ B'} {fS : S' ⟶ B}
    (h' : IsPullback jX f' fS m) (q : S' ⟶ S) (hq : q ≫ f = fS) :
    ∃ a : X' ⟶ X₀, a ≫ j₀ = jX ≫ q ∧ a ≫ f₀ = f' ∧ IsPullback jX a q j₀ := by
  have hw : (jX ≫ q) ≫ f = f' ≫ m := by rw [Category.assoc, hq, h'.w]
  refine ⟨h₀.lift _ _ hw, h₀.lift_fst _ _ _, h₀.lift_snd _ _ _, ?_⟩
  refine IsPullback.of_bot ?_ (h₀.lift_fst _ _ _).symm h₀
  rw [h₀.lift_snd, hq]; exact h'

theorem qProj_sh_f {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R]
    {s₀ : 𝓞 k →+* R} (S : Sh i s₀) : _root_.UnitaryShimuraModels.IsFiniteOverQuasiProjective S.f := by
  obtain ⟨m, M, h, j, hf, hj, hq, e⟩ := S.qp
  have := S.cl
  exact ⟨m, M, S.c ≫ h, j, inferInstance, hj, hq, by rw [Category.assoc, e]⟩

theorem not_dvd_of_mem_maximalIdeal_of_isUnit {O : Type} [CommRing O] [IsLocalRing O] {l n : ℕ} (hL : (l : O) ∈ maximalIdeal O)
    (h : IsUnit (n : O)) : ¬ l ∣ n := fun ⟨c, hc⟩ => by
  have : (n : O) ∈ maximalIdeal O := by rw [hc, Nat.cast_mul]; exact Ideal.mul_mem_right _ _ hL
  exact (mem_maximalIdeal _).1 this h

theorem tw_ex (hSh : SG.ShEx) (hCmp : UniformisedCompactification.Cmp) (hA : IsogenyCorrespondence.AmbientSchemeExists) {b : TowerBaseData} {i₀ : Lev b.D} {dm : ℕ} {X₀ : TowerLevelModel b i₀ dm}
    {p : ℕ} {U₀ : X₀.A.Xs.Opens} (cv : BoundaryCoverVanishingData X₀ p U₀) {i' : Lev b.D} (S' : Sh i' cv.sR) (ok : i'.Ok cv.sR)
    (hm : IsUnit (i'.m : cv.R)) (q : S'.X ⟶ cv.S.X) [IsFinite q] [Etale q]
    (hq : q ≫ cv.S.f = S'.f) :
    ∃ (X' : TowerLevelModel b i' dm) (jX : X'.S.X ⟶ S'.X) (jM : X'.S.M ⟶ S'.M), IsPullback jX X'.S.f S'.f (specMapOfRingHom₂ cv.ρ) ∧
      jX ≫ S'.c = X'.S.c ≫ jM ∧
      ∀ (T : Type) [CommRing T] (s : b.O₀ →+* T) (u : NaiveModuliObject i' T), X'.S.pt s u ≫ jM = S'.pt (s.comp cv.ρ) u := by
  obtain ⟨M₀, hloc⟩ := cv.loc
  letI := cv.ρ.toAlgebra
  obtain ⟨S₁, jM, j, hpb, hjc, hpt⟩ := ((hSh b.k b.D i' cv.R cv.sR cv.inj ok).2 S').1 b.O₀ M₀
  have hs : ∀ (Ω : Type) [CommRing Ω] (s : b.O₀ →+* Ω), s.comp ((algebraMap cv.R b.O₀).comp cv.sR) = s.comp b.s₀ :=
    fun Ω _ s => by rw [← cv.ρs]; rfl
  let S₂ : Sh i' b.s₀ := { S₁ with adm := fun s u h => by rw [← hs]; exact S₁.adm s u h }
  obtain ⟨a, -, ha, hpa⟩ := exists_lift_isPullback cv.sq (jX := j) (f' := S₂.f) hpb q hq
  have : IsFinite a := MorphismProperty.of_isPullback (P := @IsFinite) hpa inferInstance
  have : Etale a := MorphismProperty.of_isPullback (P := @Etale) hpa inferInstance
  have : SmoothOfRelativeDimension dm S₂.f := by
    have h0 : SmoothOfRelativeDimension (0 + dm) (a ≫ X₀.S.f) := inferInstance
    rw [zero_add, ha] at h0; exact h0
  obtain ⟨Xb, fb, jX, hjX, hXb, hjf⟩ := hCmp b.O₀ S₂.X S₂.f (qProj_sh_f S₂) (UnitaryShimuraModels.HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj (qProj_sh_f S₂)).1
  have := hjX
  have ok' : i'.Ok b.s₀ := by
    refine ⟨by simpa using ok.1.map cv.ρ, by simpa using ok.2.1.map cv.ρ, ?_⟩
    rw [← cv.ρs]; exact ok.2.2.map cv.ρ
  have hn : ¬ b.L.l ∣ i'.n := not_dvd_of_mem_maximalIdeal_of_isUnit b.ov.1 ok'.1
  have ht' : ¬ b.L.l ∣ i'.t := not_dvd_of_mem_maximalIdeal_of_isUnit b.ov.1 ok'.2.1
  have hm' : ¬ b.L.l ∣ i'.m := not_dvd_of_mem_maximalIdeal_of_isUnit b.ov.1 (by simpa using hm.map cv.ρ)
  let cx : IsogenyCorrespondence.Cx := ⟨b.k, b.D, i', b.L, b.O₀, b.s₀, b.inj, ok', b.ov, hn, ht', hm', S₂, dm, Xb, fb, hXb, jX, hjf⟩
  obtain ⟨A, aA, hsqA⟩ := hA cx (AlgebraicClosure ℚ) b.𝒪 b.r b.rinj b.alg inferInstance b.nf
  exact ⟨⟨ok', hn, ht', hm', S₂, Xb, fb, hXb, jX, hjf, A, aA, hsqA⟩, j, jM, hpb, hjc, hpt⟩

end HeckeBaseChange
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace IwahoriModel
open IwahoriModel.SG (Dat Lev Sh NaiveModuliObject HeckePointDescription)
namespace HeckeBaseChange

theorem isPullback_specialFibre_towerLevelModel {b : TowerBaseData} {i : Lev b.D} {dm : ℕ} (X : TowerLevelModel b i dm) : IsPullback X.cy.ia X.A.fs X.S.f (specMapOfRingHom₂ X.cy.sκ) := by
  have := X.A.sqs.paste_horiz X.sq
  rwa [CorrespondenceComplexBaseChange.specMap_comp_specMap₄] at this

theorem inj_loc {R O : Type} [CommRing R] [IsDomain R] [CommRing O] [Nontrivial O] (ρ : R →+* O)
    (h : ∃ M₀ : Submonoid R, @IsLocalization R _ M₀ O _ ρ.toAlgebra) : Function.Injective ρ := by
  obtain ⟨M₀, hM⟩ := h
  letI := ρ.toAlgebra
  have h0 : (0 : R) ∉ M₀ := fun h0 => by
    have := IsLocalization.map_units O (⟨0, h0⟩ : M₀)
    simp at this
  exact IsLocalization.injective O (le_nonZeroDivisors_of_noZeroDivisors h0)

theorem covering_compatible_correspondence (hSh : SG.ShEx) (hCmp : UniformisedCompactification.Cmp) (hA : IsogenyCorrespondence.AmbientSchemeExists) (hRC : SG.RelCalc) (hAct : SG.Act) (hEn : SG.Entry)
    (hLC : SG.LevelStructureCalculus) (hD : IsogenyCorrespondence.IsogenyLatticeDictionary) {p : ℕ} {ι : Type} [Fintype ι] {Φ : TraitSchemeProperty} (W : Tower p ι Φ) {Y : SmallScheme₂}
    (π₀ : Y ⟶ W.U₀.toScheme) (hC : OrdinaryCoverHeckeCompatible W π₀) (x : W.cvd.𝒞) :
    UnitaryCusps.CoverCompatibleWithCorrespondence (W.cvd.c x) (W.X₀.cy.sκ.comp W.cvd.ρ) W.X₀.A.fs (W.X₀.cy.ia ≫ W.cvd.j) (π₀ ≫ W.U₀.ι) := by
  classical
  intro y
  have hρ : Function.Injective W.cvd.ρ := inj_loc W.cvd.ρ W.cvd.loc
  let h := W.cvd.hk x
  have hq1 : (h.e.inv ≫ (W.cvd.c x).p₁) ≫ W.cvd.S.f = h.S'.f := h.hk₁.1
  have hq2 : (h.e.inv ≫ (W.cvd.c x).p₂) ≫ W.cvd.S.f = h.S'.f := h.hk₂.1
  obtain ⟨X', jX, jM, hpb, hjc, hpt⟩ := tw_ex hSh hCmp hA W.cvd h.S' h.ok h.mu _ hq1
  obtain ⟨a₁, ha₁j, ha₁f, hpa₁⟩ := exists_lift_isPullback W.cvd.sq hpb _ hq1
  obtain ⟨a₂, ha₂j, ha₂f, hpa₂⟩ := exists_lift_isPullback W.cvd.sq hpb _ hq2
  have : IsFinite a₁ := MorphismProperty.of_isPullback (P := @IsFinite) hpa₁ inferInstance
  have : Etale a₁ := MorphismProperty.of_isPullback (P := @Etale) hpa₁ inferInstance
  have : IsFinite a₂ := MorphismProperty.of_isPullback (P := @IsFinite) hpa₂ inferInstance
  have : Etale a₂ := MorphismProperty.of_isPullback (P := @Etale) hpa₂ inferInstance
  have hX0 : ∀ (Ω : Type) [Field Ω] (s : W.b.O₀ →+* Ω) (z : Sp Ω ⟶ W.X₀.S.X) (u : NaiveModuliObject W.i₀ Ω),
      z ≫ W.X₀.S.f = specMapOfRingHom₂ s → (z ≫ W.X₀.S.c = W.X₀.S.pt s u ↔ z ≫ W.cvd.j ≫ W.cvd.S.c = W.cvd.S.pt (s.comp W.cvd.ρ) u) :=
    fun Ω _ s z u hz => W.cvd.at_iff Ω s z u hz
  have hX' : ∀ (Ω : Type) [Field Ω] (s : W.b.O₀ →+* Ω) (z : Sp Ω ⟶ X'.S.X) (u : NaiveModuliObject h.i' Ω),
      z ≫ X'.S.f = specMapOfRingHom₂ s → (z ≫ X'.S.c = X'.S.pt s u ↔ z ≫ jX ≫ h.S'.c = h.S'.pt (s.comp W.cvd.ρ) u) :=
    fun Ω _ s z u hz => CorrespondenceComplexBaseChange.bridge h.S' X'.S jM jX W.cvd.ρ hjc hpt s z hz u
  have hk1 : HeckePointDescription W.X₀.S X'.S 1 a₁ := heckePointDescription_baseChange W.cvd.ρ hρ W.cvd.ρs hX0 hX' h.hk₁ ha₁j ha₁f
  have hk2 : HeckePointDescription W.X₀.S X'.S h.δ a₂ := heckePointDescription_baseChange W.cvd.ρ hρ W.cvd.ρs hX0 hX' h.hk₂ ha₂j ha₂f
  have hdis : IsUnit (((W.b.𝒪.subtype.comp W.b.r).comp W.b.s₀) W.b.D.dis) := W.X₀.ok.2.2.map (W.b.𝒪.subtype.comp W.b.r)
  have hdic : ∀ (i : Lev W.b.D), ¬ W.b.L.l ∣ i.n → ¬ W.b.L.l ∣ i.t → ¬ W.b.L.l ∣ i.m → ∀ a (g : LocalGL₃ (W.v a)),
      g ∈ KLf (W.v a) → (W.lw a).inc g ∈ i.K := fun i hn ht hm a g hg =>
    ((hD W.b.k W.b.D i W.b.L (W.w a) W.E (W.v a) (W.lw a) (AlgebraicClosure ℚ) _ 1 hn ht hm hdis le_rfl
      (by have := Rank.pos; omega)).1 g).2 hg
  obtain ⟨M, -, hMu, hMint⟩ := h.int
  have hMl : ¬ W.b.L.l ∣ M := not_dvd_of_mem_maximalIdeal_of_isUnit W.b.ov.1 (by simpa using hMu.map W.cvd.ρ)
  let κ := localCorrectionProd W.lw W.comm h.δ
  have hκ : κ ∈ W.i₀.K := localCorrectionProd_mem _ _ _ _ fun a => hdic W.i₀ W.X₀.hn W.X₀.ht W.X₀.hm a _
    (inv_mem (cw_mem_kLf_of_smul_mem_lattice (W.lw a) h.δ M hMl W.b.L.prime hMint))
  have hκΛ : ∀ z, κ • z ∈ W.b.D.Λ ↔ z ∈ W.b.D.Λ := hκ.1
  have hw₁ : (X'.cy.ia ≫ a₁) ≫ W.X₀.S.f = X'.A.fs ≫ specMapOfRingHom₂ W.X₀.cy.sκ := by
    rw [Category.assoc, ha₁f]; exact (isPullback_specialFibre_towerLevelModel X').w
  have hw₂ : (X'.cy.ia ≫ a₂) ≫ W.X₀.S.f = X'.A.fs ≫ specMapOfRingHom₂ W.X₀.cy.sκ := by
    rw [Category.assoc, ha₂f]; exact (isPullback_specialFibre_towerLevelModel X').w
  obtain ⟨q₁, hq₁i, hq₁f⟩ : ∃ q, q ≫ W.X₀.cy.ia = X'.cy.ia ≫ a₁ ∧ q ≫ W.X₀.A.fs = X'.A.fs :=
    ⟨_, (isPullback_specialFibre_towerLevelModel W.X₀).lift_fst _ _ hw₁, (isPullback_specialFibre_towerLevelModel W.X₀).lift_snd _ _ hw₁⟩
  obtain ⟨q₂, hq₂i, hq₂f⟩ : ∃ q, q ≫ W.X₀.cy.ia = X'.cy.ia ≫ a₂ ∧ q ≫ W.X₀.A.fs = X'.A.fs :=
    ⟨_, (isPullback_specialFibre_towerLevelModel W.X₀).lift_fst _ _ hw₂, (isPullback_specialFibre_towerLevelModel W.X₀).lift_snd _ _ hw₂⟩
  have hconj : ∀ z ∈ h.i'.K, (h.δ * κ)⁻¹ * z * (h.δ * κ) ∈ W.i₀.K := fun z hz => by
    have e : (h.δ * κ)⁻¹ * z * (h.δ * κ) = κ⁻¹ * (h.δ⁻¹ * z * h.δ) * κ := by group
    rw [e]; exact W.i₀.K.mul_mem (W.i₀.K.mul_mem (W.i₀.K.inv_mem hκ) (h.conj z hz)) hκ
  have hκΛ' : ∀ z, κ⁻¹ • z ∈ W.b.D.Λ ↔ z ∈ W.b.D.Λ := (W.i₀.K.inv_mem hκ).1
  have hint : MovesLatticePrimeToL W.b (h.δ * κ) := ⟨M, hMl, fun z hz => ⟨by rw [mul_smul]; exact (hMint _ ((hκΛ z).2 hz)).1, by
    rw [mul_inv_rev, mul_smul, smul_comm]; exact (hκΛ' _).2 (hMint z hz).2⟩⟩
  obtain ⟨P, e', ψ₁, ψ₂, pb1, pb2, hinv⟩ := hC h.i' X' (h.δ * κ) a₁ a₂ q₁ q₂ h.t_eq h.le hconj
    (fun a g => localCorrectionProd_comm W.lw W.comm h.δ a g) hint hk1
    (heckePointDescription_mul_level hRC hAct hEn hLC W.X₀.ok.2.2 hk2 hκ) hq₁i hq₂i hq₁f hq₂f
  have sqX : IsPullback (X'.cy.ia ≫ jX) X'.A.fs h.S'.f (specMapOfRingHom₂ (W.X₀.cy.sκ.comp W.cvd.ρ)) := by
    have := (isPullback_specialFibre_towerLevelModel X').paste_horiz hpb
    rwa [CorrespondenceComplexBaseChange.specMap_comp_specMap₄] at this
  have sqC : IsPullback (X'.cy.ia ≫ jX ≫ h.e.inv) X'.A.fs ((W.cvd.c x).p₁ ≫ W.cvd.S.f)
      (specMapOfRingHom₂ (W.X₀.cy.sκ.comp W.cvd.ρ)) := by
    have e2 : IsPullback h.e.inv h.S'.f ((W.cvd.c x).p₁ ≫ W.cvd.S.f) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, ← hq1, Category.assoc]⟩
    have := sqX.paste_horiz e2
    simpa only [Category.comp_id, Category.assoc] using this
  let φ := IsPullback.isoIsPullback _ _ y.sq sqC
  have hφb : φ.hom ≫ X'.cy.ia ≫ jX ≫ h.e.inv = y.b := IsPullback.isoIsPullback_hom_fst _ _ y.sq sqC
  have hφg : φ.hom ≫ X'.A.fs = y.g := IsPullback.isoIsPullback_hom_snd _ _ y.sq sqC
  have pZ0 : IsPullback (W.X₀.cy.ia ≫ W.cvd.j) W.X₀.A.fs W.cvd.S.f (specMapOfRingHom₂ (W.X₀.cy.sκ.comp W.cvd.ρ)) := by
    have := (isPullback_specialFibre_towerLevelModel W.X₀).paste_horiz W.cvd.sq
    rwa [CorrespondenceComplexBaseChange.specMap_comp_specMap₄] at this
  have hφ1 : φ.hom ≫ q₁ = y.q₁ := by
    refine pZ0.hom_ext ?_ ?_
    · have e1 : (φ.hom ≫ q₁) ≫ W.X₀.cy.ia ≫ W.cvd.j = φ.hom ≫ X'.cy.ia ≫ a₁ ≫ W.cvd.j := by
        rw [Category.assoc φ.hom q₁ (W.X₀.cy.ia ≫ W.cvd.j), ← Category.assoc q₁ W.X₀.cy.ia W.cvd.j, hq₁i,
          Category.assoc X'.cy.ia a₁ W.cvd.j]
      rw [e1, ha₁j, y.q₁a, ← hφb]; simp only [Category.assoc]
    · rw [y.q₁h, Category.assoc φ.hom q₁, hq₁f, hφg]
  have hφ2 : φ.hom ≫ q₂ = y.q₂ := by
    refine pZ0.hom_ext ?_ ?_
    · have e1 : (φ.hom ≫ q₂) ≫ W.X₀.cy.ia ≫ W.cvd.j = φ.hom ≫ X'.cy.ia ≫ a₂ ≫ W.cvd.j := by
        rw [Category.assoc φ.hom q₂ (W.X₀.cy.ia ≫ W.cvd.j), ← Category.assoc q₂ W.X₀.cy.ia W.cvd.j, hq₂i,
          Category.assoc X'.cy.ia a₂ W.cvd.j]
      rw [e1, ha₂j, y.q₂a, ← hφb]; simp only [Category.assoc]
    · rw [y.q₂h, Category.assoc φ.hom q₂, hq₂f, hφg]
  refine ⟨P, e' ≫ φ.inv, ψ₁, ψ₂, ?_, ?_, fun δ₀ hδ₀ τ hτ hτ1 => ?_⟩
  · exact IsPullback.of_iso pb1 (Iso.refl _) (Iso.refl _) φ.symm (Iso.refl _) (by simp) (by simp) (by simp)
      (by simp [← hφ1])
  · exact IsPullback.of_iso pb2 (Iso.refl _) (Iso.refl _) φ.symm (Iso.refl _) (by simp) (by simp) (by simp)
      (by simp [← hφ2])
  obtain ⟨a₀, ha₀π, ha₀δ⟩ := h.sub δ₀ hδ₀
  have hiso : ∀ d, IsIso ((W.cvd.c x).σ d) := fun d => ⟨⟨(W.cvd.c x).σ d⁻¹,
    by rw [← (W.cvd.c x).gal.mul, inv_mul_cancel, (W.cvd.c x).gal.one],
    by rw [← (W.cvd.c x).gal.mul, mul_inv_cancel, (W.cvd.c x).gal.one]⟩⟩
  have hqσ : (h.e.inv ≫ (W.cvd.c x).σ (h.π a₀) ≫ h.e.hom) ≫ h.S'.f = h.S'.f := (h.hkσ a₀).1
  obtain ⟨σ, hσj, hσf, hpσ⟩ := exists_lift_isPullback hpb hpb _ hqσ
  have : IsIso σ := hpσ.isIso_snd_of_isIso
  have hwσ : (X'.cy.ia ≫ σ) ≫ X'.S.f = X'.A.fs ≫ specMapOfRingHom₂ X'.cy.sκ := by rw [Category.assoc, hσf]; exact (isPullback_specialFibre_towerLevelModel X').w
  obtain ⟨σs, hσsi, hσsf⟩ : ∃ t, t ≫ X'.cy.ia = X'.cy.ia ≫ σ ∧ t ≫ X'.A.fs = X'.A.fs :=
    ⟨_, (isPullback_specialFibre_towerLevelModel X').lift_fst _ _ hwσ, (isPullback_specialFibre_towerLevelModel X').lift_snd _ _ hwσ⟩
  let κk := localCorrectionProd W.lw W.comm a₀.1⁻¹
  have hκk : κk ∈ h.i'.K := localCorrectionProd_mem _ _ _ _ fun a => hdic h.i' X'.hn X'.ht X'.hm a _
    (inv_mem (cw_mem_kLf_of_stabilises_lattice (W.lw a) _ (W.i₀.K.inv_mem a₀.2).1 W.b.L.prime))
  have hkK : a₀.1⁻¹ * κk ∈ W.i₀.K := W.i₀.K.mul_mem (W.i₀.K.inv_mem a₀.2) (h.le hκk)
  have hkδ : (h.δ * κ)⁻¹ * (a₀.1⁻¹ * κk) * (h.δ * κ) ∈ W.i₀.K := by
    have e : (h.δ * κ)⁻¹ * (a₀.1⁻¹ * κk) * (h.δ * κ) =
        κ⁻¹ * ((h.δ⁻¹ * a₀.1 * h.δ)⁻¹ * (h.δ⁻¹ * κk * h.δ)) * κ := by group
    rw [e]
    exact W.i₀.K.mul_mem (W.i₀.K.mul_mem (W.i₀.K.inv_mem hκ)
      (W.i₀.K.mul_mem (W.i₀.K.inv_mem ha₀δ) (h.conj κk hκk))) hκ
  have hkn : ∀ z ∈ h.i'.K, (a₀.1⁻¹ * κk)⁻¹ * z * (a₀.1⁻¹ * κk) ∈ h.i'.K := fun z hz => by
    have e : (a₀.1⁻¹ * κk)⁻¹ * z * (a₀.1⁻¹ * κk) = κk⁻¹ * (a₀.1 * z * a₀.1⁻¹) * κk := by group
    rw [e]
    exact h.i'.K.mul_mem (h.i'.K.mul_mem (h.i'.K.inv_mem hκk) (h.nrm a₀.1 a₀.2 z hz)) hκk
  have hkH : HeckePointDescription X'.S X'.S (a₀.1⁻¹ * κk) σ :=
    heckePointDescription_mul_level hRC hAct hEn hLC X'.ok.2.2 (heckePointDescription_baseChange W.cvd.ρ hρ W.cvd.ρs hX' hX' (h.hkσ a₀) hσj hσf) hκk
  have hσ1 : σ ≫ a₁ = a₁ := by
    refine W.cvd.sq.hom_ext ?_ (by rw [Category.assoc, ha₁f, hσf])
    rw [Category.assoc, ha₁j, reassoc_of% hσj]
    simp [(W.cvd.c x).gal.ovr]
  have hσ2 : σ ≫ a₂ = a₂ := by
    refine W.cvd.sq.hom_ext ?_ (by rw [Category.assoc, ha₂f, hσf])
    rw [Category.assoc, ha₂j, reassoc_of% hσj]
    simp [(W.cvd.c x).inv₂ _ (ha₀π ▸ hδ₀)]
  have hφσ : y.σ δ₀ ≫ φ.hom = φ.hom ≫ σs := by
    refine sqC.hom_ext ?_ ?_
    · have e1 : (φ.hom ≫ σs) ≫ X'.cy.ia ≫ jX ≫ h.e.inv = y.b ≫ (W.cvd.c x).σ δ₀ := by
        calc (φ.hom ≫ σs) ≫ X'.cy.ia ≫ jX ≫ h.e.inv = φ.hom ≫ (σs ≫ X'.cy.ia) ≫ jX ≫ h.e.inv := by
              simp only [Category.assoc]
          _ = φ.hom ≫ X'.cy.ia ≫ (σ ≫ jX) ≫ h.e.inv := by rw [hσsi]; simp only [Category.assoc]
          _ = (φ.hom ≫ X'.cy.ia ≫ jX ≫ h.e.inv) ≫ (W.cvd.c x).σ (h.π a₀) := by
              rw [hσj]; simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
          _ = _ := by rw [hφb, ha₀π]
      rw [e1, Category.assoc (y.σ δ₀) φ.hom (X'.cy.ia ≫ jX ≫ h.e.inv), hφb, y.σb]
    · rw [Category.assoc φ.hom σs X'.A.fs, hσsf, hφg, Category.assoc (y.σ δ₀) φ.hom X'.A.fs, hφg, ← y.q₁h,
        ← Category.assoc (y.σ δ₀) y.q₁ W.X₀.A.fs, y.σq]
  have hτ' : τ ≫ e' = e' ≫ σs := by
    calc τ ≫ e' = (τ ≫ e' ≫ φ.inv) ≫ φ.hom := by simp
      _ = e' ≫ φ.inv ≫ y.σ δ₀ ≫ φ.hom := by rw [hτ]; simp only [Category.assoc]
      _ = e' ≫ σs := by rw [hφσ]; simp
  exact hinv _ hkK σ σs hkδ hkn (fun a g => localCorrectionProd_comm W.lw W.comm _ a g) hkH hσ1 hσ2 hσsi hσsf τ hτ' hτ1

end HeckeBaseChange
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel
theorem towerVan_of (hSh : SG.ShEx) (hCmp : UniformisedCompactification.Cmp) (hA : IsogenyCorrespondence.AmbientSchemeExists) (hRC : SG.RelCalc) (hAct : SG.Act)
    (hEn : SG.Entry) (hLC : SG.LevelStructureCalculus) (hD : IsogenyCorrespondence.IsogenyLatticeDictionary) : TowerVan := by
  intro p ι _ Φ W Y π₀ _ _ hC
  exact W.cvd.van Y π₀ fun x => HeckeBaseChange.covering_compatible_correspondence hSh hCmp hA hRC hAct hEn hLC hD W π₀ hC x
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel
variable {p : ℕ} {ι : Type} [Fintype ι] {Φ : TraitSchemeProperty}

theorem exists_family_isBaseChangeHeckeCorr (h : IsogenyCorrespondence.HeckeCorrespondenceExists) (W : Tower p ι Φ) :
    (∀ {i : SG.Lev W.b.D} (X : TowerLevelModel W.b i (Rank.r ^ 2 * Fintype.card ι)), Nonempty (W.Fam X)) ∧
    ∀ T : ι → ℕ → MiddleDegreeVanishing.GenericallyEtaleCorrespondence W.X.A, W.IsTraitHeckeCorrespondence T → ∃ J : W.Fam W.X,
      ∀ a j (hj : j ≤ 2 * Rank.r), 1 ≤ j → IsogenyCorrespondence.IsBaseChangeHeckeCorr (c := W.X.cy) (J a j hj) (T a j) := by
  refine ⟨fun X => ⟨fun a j hj => Classical.choice (h X.cx (W.w a) j hj)⟩, fun T hT => ?_⟩
  classical
  refine ⟨fun a j hj => if h1 : 1 ≤ j then (hT a j h1 hj).choose else Classical.choice (h W.X.cx (W.w a) j hj),
    fun a j hj h1 => ?_⟩
  simp only [dif_pos h1]
  exact (hT a j h1 hj).choose_spec

end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace IwahoriModel
open IwahoriModel.SG (Lev Rel)
open UnitaryVanishing (AllPlacesAboveLSetting FlagLevelScheme sJ jA SIw)
variable {p : ℕ} {ι : Type} [Fintype ι] {Φ : TraitSchemeProperty}
namespace CellPreimageFibre

theorem specialFibre_hom_ext (c : IsogenyCorrespondence.Cy) {T : SmallScheme₂} {g h : T ⟶ c.A.Xs} (h1 : g ≫ c.ia = h ≫ c.ia) (h2 : g ≫ c.A.fs = h ≫ c.A.fs) :
    g = h := by
  refine c.A.sqs.hom_ext (c.sq.hom_ext ?_ ?_) h2
  · simpa only [Category.assoc] using h1
  · rw [Category.assoc, Category.assoc, c.A.sqs.w, ← Category.assoc, h2, Category.assoc]

theorem integralAtL_of_mem_level (b : TowerBaseData) {i : Lev b.D} {k : b.D.G} (hk : k ∈ i.K) : MovesLatticePrimeToL b k :=
  ⟨1, b.L.prime.not_dvd_one, fun y hy => by
    simp only [one_smul]
    exact ⟨(hk.1 y).2 hy, ((inv_mem hk).1 y).2 hy⟩⟩

theorem mem_levelSubgroup_of_commute (hG : UnitaryVanishing.LocalGroupProperties) (c : AllPlacesAboveLSetting) (S : Set (c.ι × ℕ)) {g : c.D.G} (hk : g ∈ c.i.K)
    (hc : ∀ a h, Commute g ((c.lw a).inc h)) : g ∈ c.SchemeLevelSubgroup S := by
  obtain ⟨-, h2, -, h4, -⟩ := hG c
  have cen : ∀ a (h : IwahoriModel.LocalGL₃ (c.v a)), Commute ((c.lw a).cw g) h := fun a h => by
    have := (hc a h).map (c.lw a).cw
    rw [← c.inc_one, h2, Pi.mulSingle_eq_same] at this
    exact this
  refine ⟨hk, Subgroup.mem_inf.2 ⟨(Subgroup.mem_pi _).2 fun a _ => (h4 g hk).1 a, ?_⟩⟩
  refine Subgroup.mem_iInf.2 fun x => Subgroup.mem_iInf.2 fun _ => ?_
  refine Subgroup.mem_comap.2 (Subgroup.mem_map.2 ⟨(c.lw x.1).cw g, (h4 g hk).1 x.1, ?_⟩)
  show _ = (c.lw x.1).cw g
  simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]
  rw [(cen x.1 _).symm.eq, mul_assoc, mul_inv_cancel, mul_one]

end CellPreimageFibre
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace IwahoriModel
open IwahoriModel.SG (Lev Rel)
open UnitaryVanishing (AllPlacesAboveLSetting FlagLevelScheme sJ jA SIw)
variable {p : ℕ} {ι : Type} [Fintype ι] {Φ : TraitSchemeProperty}
namespace CellPreimageFibre

theorem isSeparated_towerLevelModel {b : TowerBaseData} {i : Lev b.D} {dm : ℕ} (X : TowerLevelModel b i dm) : IsSeparated X.S.f := by
  rw [← X.jf]
  have := X.proj.isProper'
  infer_instance

theorem locallyOfFiniteType_towerLevel {b : TowerBaseData} {i : Lev b.D} {dm : ℕ} (X : TowerLevelModel b i dm) : LocallyOfFiniteType X.S.f := by
  have := SmoothOfRelativeDimension.smooth dm X.S.f
  infer_instance

theorem fixes (hPts : UnitaryVanishing.LevelModelGeometricPoints) (hG : UnitaryVanishing.LocalGroupProperties) (hRC : SG.RelCalc) (hAct : SG.Act) (W : Tower p ι Φ)
    {i i' : Lev W.b.D} {X : TowerLevelModel W.b i (Rank.r ^ 2 * Fintype.card ι)} {X' : TowerLevelModel W.b i' (Rank.r ^ 2 * Fintype.card ι)}
    {J : W.Fam X} {J' : W.Fam X'} (Y : FlagLevelScheme (W.cz X J) (sJ fun _ => jA)) (Y' : FlagLevelScheme (W.cz X' J') (sJ fun _ => jA))
    {δ k : W.b.D.G} {a : X'.S.X ⟶ X.S.X} {σ : X'.S.X ⟶ X'.S.X} (m : Y'.C ⟶ Y.C) (mσ : Y'.C ⟶ Y'.C)
    (hm : m ≫ Y.π = Y'.π ≫ a) (hxm : W.IsHeckeTranslateMap Y Y' δ m) (hmσ : mσ ≫ Y'.π = Y'.π ≫ σ) (hxσ : W.IsHeckeTranslateMap Y' Y' k mσ)
    (hσa : σ ≫ a = a) (ha : a ≫ X.S.f = X'.S.f) (hkK : δ⁻¹ * k * δ ∈ i.K)
    (hkc : ∀ v g, Commute k ((W.lw v).inc g)) (hδc : ∀ v g, Commute δ ((W.lw v).inc g)) : mσ ≫ m = m := by
  have := Y'.flat
  have := Y'.red
  have := Y'.isProperProj
  have := Y.isProperProj
  have := locallyOfFiniteType_towerLevel X'
  have := isSeparated_towerLevelModel X
  have : LocallyOfFinitePresentation Y'.toXL₀.f := by
    have : LocallyOfFiniteType Y'.toXL₀.f := by change LocallyOfFiniteType (Y'.π ≫ X'.S.f); infer_instance
    exact LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance
  have : IsSeparated Y.toXL₀.f := by change IsSeparated (Y.π ≫ X.S.f); infer_instance
  let sΩ : W.b.O₀ →+* AlgebraicClosure ℚ := W.b.𝒪.subtype.comp W.b.r
  have inj : Function.Injective sΩ := Subtype.val_injective.comp W.b.rinj
  have hf : m ≫ Y.toXL₀.f = Y'.toXL₀.f := by
    change m ≫ Y.π ≫ X.S.f = Y'.π ≫ X'.S.f
    rw [← Category.assoc, hm, Category.assoc, ha]
  refine ext_of_forall_geometricPoint_comp_eq_of_flat sΩ inj Y'.toXL₀.f Y.toXL₀.f (φ := mσ ≫ m) (ψ := m) ?_ hf ?_
  · rw [Category.assoc, hf]
    change mσ ≫ Y'.π ≫ X'.S.f = Y'.π ≫ X'.S.f
    rw [← Category.assoc, hmσ, Category.assoc, ← ha, reassoc_of% hσa]
  intro x hx
  have hu : IsUnit ((sΩ.comp W.b.s₀) W.b.D.dis) := X.ok.2.2.map sΩ
  have RC := hRC _ W.b.D (AlgebraicClosure ℚ) (sΩ.comp W.b.s₀)
  obtain ⟨P0, hp⟩ := Y'.surj _ sΩ x inj hx
  obtain ⟨q, hq⟩ := hAct _ W.b.D _ (sΩ.comp W.b.s₀) P0 k hu
  have h1 := hxσ _ sΩ x P0 q inj hp hq
  obtain ⟨q', hq'⟩ := hAct _ W.b.D _ (sΩ.comp W.b.s₀) q δ hu
  have h2 := hxm _ sΩ (x ≫ mσ) q q' inj h1 hq'
  obtain ⟨p', hp'⟩ := hAct _ W.b.D _ (sΩ.comp W.b.s₀) P0 δ hu
  have h3 := hxm _ sΩ x P0 p' inj hp hp'
  have hr : Rel (δ⁻¹ * k * δ) p' q' := RC.2.1 _ _ _ _ _ (RC.2.1 _ _ _ _ _ (RC.2.2.1 _ _ _ hp') hq) hq'
  have hK := mem_levelSubgroup_of_commute hG (W.cz X J) (sJ fun _ => jA) hkK
    (fun v g => (((hδc v g).inv_left).mul_left (hkc v g)).mul_left (hδc v g))
  have e := ((hPts (W.cz X J) _ (fun _ h => ⟨h.1, h.2.1⟩) _ sΩ inj).2 _ _ _ _ _ _ h3 h2).2 ⟨_, hK, hr⟩
  refine Y.ext _ _ _ ?_ ?_
  · simpa only [Category.assoc] using e.1.symm
  · intro y hy
    have := congrFun₂ e.2 y hy
    simpa only [Category.assoc] using this.symm

end CellPreimageFibre
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace IwahoriModel
open UnitaryVanishing (AllPlacesAboveLSetting FlagLevelScheme sJ jA HasStepTypesAtClosedPoint IsCell SIw)
variable {p : ℕ} {ι : Type} [Fintype ι] {Φ : TraitSchemeProperty}
namespace CellPreimageFibre

theorem signMatrix_submatrix : sJ (ι := ι) (fun _ => jA) ⊆ SIw ι := fun _ h => ⟨h.1, h.2.1⟩

theorem integralAtL_one (b : TowerBaseData) : MovesLatticePrimeToL b 1 :=
  ⟨1, b.L.prime.not_dvd_one, fun y hy => by simp [hy]⟩

theorem isHeckeMapPrimeToL_π (W : Tower p ι Φ) : W.IsHeckeMapPrimeToL W.X₀ W.X 1 W.π where
  fin := W.fin
  et := W.et
  t_eq := W.t_eq
  hk := W.hk
  conj x hx := by simpa using W.le hx
  comm _ _ := Commute.one_left _
  int := integralAtL_one W.b

theorem tower_ia_comm_square (W : Tower p ι Φ) : W.πs ≫ W.X₀.cy.ia = W.X.cy.ia ≫ W.π := by
  change W.πs ≫ W.X₀.A.i ≫ W.X₀.a = (W.X.A.i ≫ W.X.a) ≫ W.π
  rw [← Category.assoc, ← W.sqs.w, Category.assoc, ← W.sqA.w, Category.assoc]

end CellPreimageFibre

open CellPreimageFibre in
theorem extremeCellHeckeCompatible_of (hJ : IsogenyCorrespondence.HeckeCorrespondenceExists) (hXE : UnitaryVanishing.LevelModelsExist) (hCE : UnitaryVanishing.CellEx) (hMap : LevelSchemeHeckeCompatible) (hTyp : StepTypesPreserved)
    (hPts : UnitaryVanishing.LevelModelGeometricPoints) (hG : UnitaryVanishing.LocalGroupProperties) (hRC : SG.RelCalc) (hAct : SG.Act) : ExtremeCellHeckeCompatible := by
  intro p ι _ Φ W J₀ Y₀ V₀ Ys₀ e₀ π₀ hV₀ hpb₀ i' X' δ a₁ a₂ _ _ _ _ q₁ q₂ ht hK hconj hcomm hint hk₁ hk₂ hq₁ hq₂ hf₁ hf₂
  obtain ⟨J'⟩ := (exists_family_isBaseChangeHeckeCorr hJ W).1 X'
  obtain ⟨Y'⟩ := hXE (W.cz X' J') _ signMatrix_submatrix
  obtain ⟨V', hV'⟩ := hCE (W.cz X' J') _ Y' (extA ι) extremeCellPattern_admissible extA_mem
  have H₁ : W.IsHeckeMapPrimeToL W.X₀ X' 1 a₁ := ⟨inferInstance, inferInstance, ht, hk₁, fun x hx => by simpa using hK hx,
    fun _ _ => Commute.one_left _, integralAtL_one W.b⟩
  have H₂ : W.IsHeckeMapPrimeToL W.X₀ X' δ a₂ := ⟨inferInstance, inferInstance, ht, hk₂, hconj, hcomm, hint⟩
  obtain ⟨m₁, sq₁, hx₁⟩ := hMap p ι Φ W W.i₀ i' W.X₀ X' J₀ J' _ Y₀ Y' 1 a₁ signMatrix_submatrix H₁
  obtain ⟨m₂, sq₂, hx₂⟩ := hMap p ι Φ W W.i₀ i' W.X₀ X' J₀ J' _ Y₀ Y' δ a₂ signMatrix_submatrix H₂
  have pre₁ := cellPre hTyp W Y₀ Y' m₁ H₁ sq₁.w hx₁ V₀ V' hV₀ hV'
  have pre₂ := cellPre hTyp W Y₀ Y' m₂ H₂ sq₂.w hx₂ V₀ V' hV₀ hV'
  have pbP := IsPullback.of_hasPullback (V'.ι ≫ Y'.π) X'.cy.ia
  obtain ⟨mV₁, hmV₁, sqV₁, ψ₁, hψ₁, hψe₁⟩ := isPullback_specialFibre_restrict sq₁ V₀ V' pre₁ hpb₀ pbP q₁ hq₁
  obtain ⟨mV₂, hmV₂, -, ψ₂, hψ₂, hψe₂⟩ := isPullback_specialFibre_restrict sq₂ V₀ V' pre₂ hpb₀ pbP q₂ hq₂
  refine ⟨_, pullback.snd _ _, ψ₁, ψ₂, hψ₁, hψ₂, ?_⟩
  intro k hk σ _ σs hkδ hkc' hkcomm hkσ hσ₁ hσ₂ hσs hσf τ hτe hτ₁
  have Hσ : W.IsHeckeMapPrimeToL X' X' k σ := ⟨inferInstance, inferInstance, rfl, hkσ, hkc', hkcomm, integralAtL_of_mem_level W.b hk⟩
  obtain ⟨mσ, sqσ, hxσ⟩ := hMap p ι Φ W i' i' X' X' J' J' _ Y' Y' k σ signMatrix_submatrix Hσ
  have preσ := cellPre hTyp W Y' Y' mσ Hσ sqσ.w hxσ V' V' hV' hV'
  obtain ⟨mVσ, hmVσ, -, τ', hτ', hτ'e⟩ := isPullback_specialFibre_restrict sqσ V' V' preσ pbP pbP σs hσs
  have fx₁ : mσ ≫ m₁ = m₁ := fixes hPts hG hRC hAct W Y₀ Y' m₁ mσ sq₁.w hx₁ sqσ.w hxσ hσ₁ hk₁.1
    (by simpa using hk) hkcomm fun _ _ => Commute.one_left _
  have fx₂ : mσ ≫ m₂ = m₂ := fixes hPts hG hRC hAct W Y₀ Y' m₂ mσ sq₂.w hx₂ sqσ.w hxσ hσ₂ hk₂.1 hkδ hkcomm hcomm
  have fV : ∀ {mV : V'.toScheme ⟶ V₀} {m : Y'.C ⟶ Y₀.C}, mV ≫ V₀.ι = V'.ι ≫ m → mσ ≫ m = m →
      mVσ ≫ mV = mV := by
    intro mV m h1 h2
    rw [← cancel_mono V₀.ι, Category.assoc, h1, ← Category.assoc, hmVσ, Category.assoc, h2]
  have fq : ∀ {q : X'.A.Xs ⟶ W.X₀.A.Xs} {a : X'.S.X ⟶ W.X₀.S.X}, q ≫ W.X₀.cy.ia = X'.cy.ia ≫ a →
      q ≫ W.X₀.A.fs = X'.A.fs → σ ≫ a = a → σs ≫ q = q := by
    intro q a h1 h2 h3
    refine specialFibre_hom_ext W.X₀.cy ?_ ?_
    · rw [Category.assoc, h1, ← Category.assoc, hσs, Category.assoc, h3]
    · rw [Category.assoc, h2, hσf]
  have hτ : τ = τ' := by
    apply pbP.hom_ext
    · apply sqV₁.hom_ext
      · simp only [Category.assoc]
        calc τ ≫ pullback.fst _ _ ≫ mV₁ = τ ≫ ψ₁ ≫ e₀ := by rw [hψe₁]
          _ = ψ₁ ≫ e₀ := by rw [reassoc_of% hτ₁]
          _ = pullback.fst _ _ ≫ mV₁ := hψe₁
          _ = pullback.fst _ _ ≫ mVσ ≫ mV₁ := by rw [fV hmV₁ fx₁]
          _ = τ' ≫ pullback.fst _ _ ≫ mV₁ := by rw [reassoc_of% hτ'e]
      · simp only [Category.assoc]
        rw [pbP.w, reassoc_of% hτe, reassoc_of% hτ'.w]
    · rw [hτe, hτ'.w]
  rw [hτ]
  apply hpb₀.hom_ext
  · simp only [Category.assoc]
    rw [hψe₂, reassoc_of% hτ'e, fV hmV₂ fx₂]
  · simp only [Category.assoc]
    rw [hψ₂.w, reassoc_of% hτ'.w, fq hq₂ hf₂ hσ₂]

end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace IwahoriModel
open UnitaryVanishing (AllPlacesAboveLSetting FlagLevelScheme sJ jA HasStepTypesAtClosedPoint IsCell SIw)
variable {p : ℕ} {ι : Type} [Fintype ι] {Φ : TraitSchemeProperty}

open CellPreimageFibre in
theorem extG_of (hJ : IsogenyCorrespondence.HeckeCorrespondenceExists) (hXE : UnitaryVanishing.LevelModelsExist) (hCE : UnitaryVanishing.CellEx) (hMap : LevelSchemeHeckeCompatible) (hTyp : StepTypesPreserved) (hFin : ExtFin)
    (hComp : ExtremeCellHeckeCompatible) (hVan : TowerVan) : ExtremeCellVanishingPullback := by
  intro p ι _ Φ W J Y V Ys e π' hV hpb
  obtain ⟨J₀⟩ := (exists_family_isBaseChangeHeckeCorr hJ W).1 W.X₀
  obtain ⟨Y₀⟩ := hXE (W.cz W.X₀ J₀) _ signMatrix_submatrix
  obtain ⟨V₀, hV₀⟩ := hCE (W.cz W.X₀ J₀) _ Y₀ (extA ι) extremeCellPattern_admissible extA_mem
  have pb₀ := IsPullback.of_hasPullback (V₀.ι ≫ Y₀.π) W.X₀.cy.ia
  obtain ⟨π₀, hπ₀, hfin, het⟩ := hFin (W.cz W.X₀ J₀) Y₀ V₀ W.U₀ _ _ _ hV₀ W.ord₀ pb₀
  have pb₀' : IsPullback (pullback.fst (V₀.ι ≫ Y₀.π) W.X₀.cy.ia) (π₀ ≫ W.U₀.ι) (V₀.ι ≫ Y₀.π) W.X₀.cy.ia := by
    rw [hπ₀]; exact pb₀
  have hC := hComp p ι Φ W J₀ Y₀ V₀ _ _ π₀ hV₀ pb₀'
  have hv := hVan p ι Φ W _ π₀ hC
  obtain ⟨m, hsq, hxm⟩ := hMap p ι Φ W W.i₀ W.i W.X₀ W.X J₀ J _ Y₀ Y 1 W.π signMatrix_submatrix (isHeckeMapPrimeToL_π W)
  have hpre := cellPre hTyp W Y₀ Y m (isHeckeMapPrimeToL_π W) hsq.w hxm V₀ V hV₀ hV
  obtain ⟨-, -, -, μ, hμ, -⟩ := isPullback_specialFibre_restrict hsq V₀ V hpre pb₀' hpb W.πs (tower_ia_comm_square W)
  exact ⟨_, π₀, μ, hfin, het, hμ, hv⟩

end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
namespace IwahoriModel
open IwahoriModel.LocDone IwahoriModel.SG.Done IwahoriModel.IsogenyCorrespondence IwahoriModel.IsogenyCorrespondence.Done
theorem packT : TowerGeometricDataExists := packT_of UnitaryCusps.mainCov
theorem towerVan : TowerVan := towerVan_of shEx UniformisedCompactification.cmpAll ambEx relCalc act entry levelStructureCalculus_holds dict
theorem czEx' : CorrFamiliesExist := fun _ _ _ _ W => (exists_family_isBaseChangeHeckeCorr cjEx' W).2
theorem heckeCorrCompatPrimeToL_of_mapExists (hA : HeckeCorrMapExists) : HeckeCorrCompatPrimeToL :=
  cjMap_of hA (heckeCorr_map_cartesian SG.properMonoIso_holds cjProp' localIsogenyCalculus_holds objAt' cjPts' entry)
theorem extG_ofA (hA : HeckeCorrMapExists) (xt : StepTypesPreserved) (hD : UnitaryVanishing.DK) (hM : UnitaryVanishing.ModelSchemeHypotheses) : ExtremeCellVanishingPullback :=
  have cj := heckeCorrCompatPrimeToL_of_mapExists hA
  have xm := levelScheme_hecke_compatible UnitaryVanishing.rkAll hM.levelModelPoints hM.grpM cj
  extG_of cjEx' hM.levelModelExists hM.cellEx xm xt (extFin_of UnitaryVanishing.rkAll hD hM.chainExists hM.cellEx hM.cellSmooth)
    (extremeCellHeckeCompatible_of cjEx' hM.levelModelExists hM.cellEx xm xt hM.levelModelPoints hM.grpM relCalc act) towerVan
theorem lifting_property_valuationRing (h : NearbyCycles.PointLiftingOverAlgebraicNumbers) (c : Cy) : NearbyCycles.LiftP c.𝒪 c.Ω := by
  have := c.algQ
  refine h _ _ fun hf => ?_
  have h1 : ((c.L.l : ℕ) : c.𝒪) ∈ IsLocalRing.maximalIdeal c.𝒪 := by simpa using map_nonunit c.r _ c.ov.1
  rw [IsLocalRing.isField_iff_maximalIdeal_eq.1 hf, Ideal.mem_bot] at h1
  exact c.L.prime.ne_zero (by exact_mod_cast congrArg (fun x : c.𝒪 => (x : c.Ω)) h1)
theorem van_ofA (hA : HeckeCorrMapExists) (xt : StepTypesPreserved) (hZ : UnitaryVanishing.MainZ) (hD : UnitaryVanishing.DK) (hM : UnitaryVanishing.ModelSchemeHypotheses) (hGW : UnitaryVanishing.ModelSystemExists) (hKT : UnitaryVanishing.GenericFibrePointsExist) (hRot : UnitaryVanishing.RotationChainOfWords)
    (hE : UnitaryVanishing.EndAbs) (hR : UnitaryVanishing.RestAll) (hC : ∀ p k : ℕ, p.Prime → 0 < k → NearbyCycles.UniformAbstractVanishing (ZMod (p ^ k)) p)
    (hG : ∀ p k : ℕ, p.Prime → 0 < k → NearbyCycles.GenEq (ZMod (p ^ k)))
    (hMd : ∀ p k : ℕ, p.Prime → 0 < k → NearbyCycles.ModelProperties (ZMod (p ^ k)) p) (hL : NearbyCycles.PointLiftingOverAlgebraicNumbers) (hSP : NearbyCycles.SpreadPhi) (hSD : NearbyCycles.SpecialisationAtGaloisLevel)
    (hSM : NearbyCycles.SpecialisationForSmoothModel) (hER : ∀ p : ℕ, p.Prime → NearbyCycles.ExtRot p) (hEF : NearbyCycles.ExtFin) : UnitaryVanishing.Van :=
  vanOfT NearbyCycles.BijectiveSpecialisationModPrime packT hZ hSP (UnitaryVanishing.towerCohomologicalInput_holds hM hGW hKT hRot hE hR czEx'
    (extTop_of (extG_ofA hA xt hD hM) hEF hMd (lifting_property_valuationRing hL)) hC hG (lifting_property_valuationRing hL) hSD hSM hER)
end IwahoriModel
end
