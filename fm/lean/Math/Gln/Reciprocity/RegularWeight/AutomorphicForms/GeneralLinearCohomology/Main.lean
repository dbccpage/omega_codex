import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.AutomorphicFunctions
import Gln.Functoriality.SmallRank.LieTheory.PerelomovPopov.EmptyWord
import Gln.Functoriality.SmallRank.Adeles.WeightedCovolume.HeightMoments
import Gln.Functoriality.SmallRank.HarmonicAnalysis.Regularity.ArchimedeanChains
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.FrameCalculus
import Gln.Reciprocity.RegularWeight.AutomorphicForms.HarmonicForms.ModerateGrowth
import Gln.Reciprocity.RegularWeight.RealGroups.ComplexPlace.ExteriorContraction
import Gln.Reciprocity.RegularWeight.AutomorphicForms.HarmonicForms.MultisetLemmas
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Smoothing
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.EigensystemData
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.ContinuousRepresentatives
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.WeakClosedness
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.ConjugateStar
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.HomotopyLimit
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.SquareIntegrableClasses
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.Integrality
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.ParabolicSubgroups
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.IwasawaCosets
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.GraysonHeights
import Gln.Reciprocity.RegularWeight.RealGroups.ComplexPlace.CoefficientSystem
import Gln.Reciprocity.RegularWeight.RealGroups.ComplexPlace.HarmonicModule
import Gln.Reciprocity.RegularWeight.AutomorphicForms.HarmonicForms.CentralCharacters
import Gln.Reciprocity.RegularWeight.AutomorphicForms.HarmonicForms.IrreducibleConstituents
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FixedVectors
import Gln.Reciprocity.RegularWeight.AutomorphicForms.HarmonicForms.Main
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.DegreeFunction
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.CuspHeights
import Gln.Reciprocity.RegularWeight.RealGroups.ComplexPlace.Casimir
import Gln.Reciprocity.RegularWeight.AutomorphicForms.HarmonicForms.GelfandInvariants
import Gln.Reciprocity.RegularWeight.AutomorphicForms.HarmonicForms.LevelsAndTwists
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.AdelicEmbedding
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.UnitaryOperators.GenericElement
section
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator ComplexConjugate
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
namespace AutomorphicCohomology.GelfandEigenvalueAssembly
open FormFunctionStatements
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} [LG (GiN E n)] [LG (GfN E n)] {l : GeneralLinearWeight E (n + 1)}
theorem lin (u : GeneralLinearDatum l) {L : ArithmeticGroupCohomology.Level ℂ (GfN E n)} {ψ} (h : IsEquivariantForm u.w u.Γ L ψ) (p) {γ : AutomorphicRepresentationsGL.GA E (Fin (n + 1))} (hγ : γ ∈ u.d.g.Γ) (a) :
    FormEntryFunction u ψ p (γ * a) = FormEntryFunction u ψ p a := by
  have h1 : u.d.g.e γ ∈ u.Γ := ⟨γ, hγ, rfl⟩
  show ψ (u.d.g.e (γ * a)) p = _
  rw [map_mul]
  exact congrFun (h.inv _ h1 _) p
open Classical in
theorem gelfand_eigenvalue_degree_one {F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ} {lam : (E →+* ℂ) → Multiset ℂ} (h : ∀ τ, TwistedTraceFormula.S.HasGelfandEigenvalues F τ (lam τ)) (d : UnitaryTraceFormula.LatticeDatumChoices E n) (i : (A0 E n).I) (b : Bool) :
    ∃ c : ℂ, TwistedTraceFormula.S.gelfandInvariantTrace (TwistedTraceFormula.S.eH (if b then -Complex.I else Complex.I) (TwistedTraceFormula.jP d i)) 1 F = c • F := by
  have e : TwistedTraceFormula.jP d i = AutomorphicRepresentationsGL.jC i := MonoidHom.ext (TwistedTraceFormula.S.BorelEquivariantFunctions.jP_eq_jC d i)
  rw [e]
  have hi : (i.1).IsComplex := i.2
  have key : ∀ τ : E →+* ℂ, InfinitePlace.mk τ = i.1 → (b = true ↔ τ = (InfinitePlace.mk τ).embedding) →
      ∃ c : ℂ, TwistedTraceFormula.S.gelfandInvariantTrace (TwistedTraceFormula.S.eH (if b then -Complex.I else Complex.I) (AutomorphicRepresentationsGL.jC i)) 1 F = c • F := by
    intro τ h1 h2
    have h3 := h τ
    have nr : ¬ (InfinitePlace.mk τ).IsReal := by rw [h1]; exact InfinitePlace.not_isReal_iff_isComplex.2 hi
    rw [TwistedTraceFormula.S.HasGelfandEigenvalues, dif_neg nr] at h3
    obtain ⟨a, -, f, -, -, c, -, h4⟩ := h3 1
    have e1 : (⟨InfinitePlace.mk τ, InfinitePlace.not_isReal_iff_isComplex.1 nr⟩ : AutomorphicRepresentationsGL.CP E) = i := Subtype.ext h1
    rw [e1] at h4
    refine ⟨c, ?_⟩
    by_cases hb : b = true
    · rw [if_pos hb]; rw [if_pos (h2.1 hb)] at h4; exact h4
    · rw [if_neg hb]; rw [if_neg (fun q => hb (h2.2 q))] at h4; exact h4
  cases b
  · refine key (ComplexEmbedding.conjugate (i.1).embedding) ?_ ?_
    · rw [InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding]
    · simp only [Bool.false_eq_true, false_iff]
      intro q
      rw [InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding] at q
      exact (InfinitePlace.isComplex_iff.1 hi) (ComplexEmbedding.isReal_iff.2 q)
  · refine key (i.1).embedding (InfinitePlace.mk_embedding _) ?_
    simp [InfinitePlace.mk_embedding]
theorem hyp (u : GeneralLinearDatum l) {L : Level ℂ (GLa E (n + 1))} {S : Finset (Pl E)} {ψ p}
    {J : ∀ v : Pl E, Subgroup (GLv (Fin (n + 1)) v)} (hL : IsProductLevelGL L S) (hJ : ∀ h : GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E), (∀ v, Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) h ∈ J v) → ∃ hm : (eN E n ((e0 E (n + 1)).symm h)) ∈ L.K, L.χ ⟨_, hm⟩ = 1)
    (hF : Form u.w u.Γ (pulledBackGeneralLinearLevel L) ψ) (hc : Continuous (FormEntryFunction u ψ p)) (hne : ∃ a, FormEntryFunction u ψ p a ≠ 0)
    (hm : UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (K := E) (n := n + 1) (FormEntryFunction u ψ p)) (hs : TwistedTraceFormula.S.HUm (FormEntryFunction u ψ p)) (hk : AutomorphicRepresentationsGL.IsRightTranslationFinite (TwistedTraceFormula.S.ArchimedeanMaximalCompactSet E (n + 1)) (FormEntryFunction u ψ p))
    {lam : (E →+* ℂ) → Multiset ℂ} (hA : ∀ τ, TwistedTraceFormula.S.HasGelfandEigenvalues (FormEntryFunction u ψ p) τ (lam τ)) (hP : IsOrthogonalToCuspForms u.d.g ψ) : TwistedTraceFormula.S.Hyp J (FormEntryFunction u ψ p) := by
  have hsm : ∀ (w : AutomorphicRepresentationsGL.CP E) (a : AutomorphicRepresentationsGL.GA E (Fin (n + 1))), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin (n + 1)) ℂ => FormEntryFunction u ψ p (a * AutomorphicRepresentationsGL.jC w g) := fun w a => TwistedTraceFormula.S.BorelEquivariantFunctions.smoothG_complexPlace_of_uniform_moderate_growth w hs a
  obtain ⟨κ, hκ⟩ := TwistedTraceFormula.S.regZ E n u.d (FormEntryFunction u ψ p) hs hsm fun i b => gelfand_eigenvalue_degree_one hA u.d i b
  refine ⟨hc, hne, hm, fun γ a => lin u hF.1 p (Subgroup.mem_sup_left ⟨γ, rfl⟩) a, fun h hh a => ?_, hk,
    fun w => ((TwistedTraceFormula.S.CentralScalarGelfand.noReal E).false w).elim, hsm, ?_⟩
  · obtain ⟨hm1, hm2⟩ := hJ h hh
    have e : u.d.g.e ((1, h) : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) = (1, (e0 E (n + 1)).symm h) :=
      Prod.ext (by simp [UnitaryTraceFormula.adelicEquiv_fst]) (by simp [UnitaryTraceFormula.adelicEquiv_snd])
    have e2 : u.d.g.e (a * ((1, h) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)))) = ((u.d.g.e a).1, (u.d.g.e a).2 * (e0 E (n + 1)).symm h) := by
      rw [map_mul, e]
      exact Prod.ext (mul_one _) rfl
    have l1 := hF.1.lev ⟨(e0 E (n + 1)).symm h, hm1⟩ (u.d.g.e a)
    have l2 : (pulledBackGeneralLinearLevel L).χ ⟨(e0 E (n + 1)).symm h, hm1⟩ = 1 := hm2
    rw [l2] at l1
    show ψ _ p = _
    rw [e2]
    exact congrFun (l1.trans (by simp)) p
  · intro μ₁ D₁ m1 m2 φ f1 f2 f3 f4
    exact TwistedTraceFormula.S.regP E n u.d (FormEntryFunction u ψ p) 0 κ hc hne (fun γ hγ a => lin u hF.1 p hγ a) hκ (fun φ a b c => hP p φ ⟨a.1, a.2.1, a.2.2.1, b⟩) μ₁ D₁ m1 m2 φ f1 f3 f4 f2
theorem fzCont (u : GeneralLinearDatum l) {L : ArithmeticGroupCohomology.Level ℂ (GfN E n)} {ψ} (ho : OpenLev L) (hF : Form u.w u.Γ L ψ) (p) : Continuous (FormEntryFunction u ψ p) := by
  have c := FormSmoothnessContinuity.cont0 u.w (Γ := u.Γ) (L := L) ho ⟨hF.1, fun y => (hF.2 y).cont⟩
  exact (continuous_apply p).comp (c.comp (UnitaryTraceFormula.eH E n).continuous)
theorem psiN (z2 : SquareIntegrableModerateGrowth) (z3 : ZKt) (z4 : ZHk) (z5 : IsobaricSumFromEigendata) : HarmonicEigenformIsEisenstein := by
  intro hT hD hW hEP hC hS E _ _ n _ _ l u L S ψ c hL hF h1 h2 hq hp hΦ hne hk
  have ho : OpenLev (pulledBackGeneralLinearLevel (E := E) (n := n) L) := LevelIntersection.zLev hL
  obtain ⟨Φ, eΦ, sΦ⟩ := id hΦ
  have hne' : ∃ p a, FormEntryFunction u ψ p a ≠ 0 := by
    by_contra q
    simp only [not_exists, not_not] at q
    refine hne (funext fun x => funext fun p => ?_)
    have := q p ((UnitaryTraceFormula.eH E n).symm x)
    simpa [FormEntryFunction] using this
  obtain ⟨p, a0, ha0⟩ := hne'
  obtain ⟨hm, hs⟩ := z2 E n l u L S ψ Φ hL ho hF hq eΦ sΦ p
  obtain ⟨dg, hdg⟩ := z3 E n l u
  obtain ⟨hkt, hfu⟩ := hdg _ ψ hF.1 p
  have hA := hW hEP hC hS E n l u (pulledBackGeneralLinearLevel L) ψ ho hF h1 h2 hq hΦ p
  obtain ⟨J1, l1, e1, m1⟩ := hL.prod
  obtain ⟨J2, l2, m2, c2⟩ := hL.ker
  have lv := LevelIntersection.lvlMin l1 l2 m1 m2
  have hJS : ∀ v ∉ S, J1 v ⊓ J2 v = SymplecticTransfer.IntegralGLSubgroup v (Fin (n + 1)) := fun v hv => by simp only [m1 v hv, m2 v hv, inf_idem]
  refine z5 hT hD E n l (fun v => J1 v ⊓ J2 v) S (FormEntryFunction u ψ p) c dg lv hJS ?_ hs hkt hA fun v hv k hk' a =>
    z4 E n l u L S ψ v k (c v k) hL hv hk' hF.1 (hk v hv k hk') p a
  refine hyp u hL (fun h hh => ?_) hF (fzCont u ho hF p) ⟨a0, ha0⟩ hm hs hfu hA hp
  have hm1 : eN E n ((e0 E (n + 1)).symm h) ∈ prodGL J1 := LevelIntersection.mem_prod.2 ((TwistedTraceFormula.S.CompactIdempotent.mem_K1 _).2 fun w => by
    simp only [ContinuousMulEquiv.apply_symm_apply]
    exact (hh w).1)
  have hm2 : eN E n ((e0 E (n + 1)).symm h) ∈ prodGL J2 := LevelIntersection.mem_prod.2 ((TwistedTraceFormula.S.CompactIdempotent.mem_K1 _).2 fun w => by
    simp only [ContinuousMulEquiv.apply_symm_apply]
    exact (hh w).2)
  have hmK : eN E n ((e0 E (n + 1)).symm h) ∈ L.K := e1 ▸ hm1
  exact ⟨hmK, c2 ⟨_, hmK⟩ hm2⟩
end AutomorphicCohomology.GelfandEigenvalueAssembly
end
end
section
namespace AutomorphicCohomology
theorem psiN_holds : HarmonicEigenformIsEisenstein := GelfandEigenvalueAssembly.psiN zGrow_holds zKt_holds zHk_holds zData_holds
end AutomorphicCohomology
end
section
namespace AutomorphicCohomology
theorem generalLinearCohomologyInputs_of (hc : GeneralLinearCusps) (hw : WignerLemmaHarmonicForms) : GeneralLinearCohomologyInputs :=
  ⟨deRhamInputs_holds, deRhamIsomorphism_holds, mayerVietorisGermVanishing_holds, flowHomotopyLimit_holds, interiorCohomologyFinite_holds, harmonicCuspFormsInject_holds, harmonicProjection_holds, cohIso_holds, zSplit_holds, nilExt_holds,
    twChar_holds, resAct_holds, sphEx_holds, highestWeightDecomposition_holds, generalLinearDatumExists_holds, graysonHeightProperties_holds, hc, cohN_holds, hw, psiN_holds, purN_proof, temperedPrincipalSeriesCochains_holds,
    wtN_holds, archN_holds, vecN_holds, coreN_holds, TwistedTraceFormula.C.deg1, TwistedTraceFormula.C.deg2, eigToDat_holds, dataComp_holds⟩
theorem ends_of (hc : GeneralLinearCusps) (hw : WignerLemmaHarmonicForms) (ht : TopOf) (hi : CohomologyStatementOfInputs) : A2i ∧ A2o ∧ FrN :=
  ⟨hi (generalLinearCohomologyInputs_of hc hw), endOf_holds cohIso_holds highestWeightDecomposition_holds sphEx_holds
    (parStep_holds cohIso_holds prodKill_holds moduleLyingOver_holds resAct_holds sphEx_holds satakeIntegralityIsobaric_holds levi_holds polRes_holds)
    (ht (generalLinearCohomologyInputs_of hc hw))⟩
end AutomorphicCohomology
end
section
namespace AutomorphicCohomology
theorem wignerLemmaHarmonicForms_holds : WignerLemmaHarmonicForms := WignerLemma.wignerLemmaHarmonicForms_of'' zSm_holds kugaCasimirEigenfunction_holds gelfandActionOfCasimir_holds
theorem generalLinearCohomologyInputs_holds : GeneralLinearCohomologyInputs := generalLinearCohomologyInputs_of cuspN_holds wignerLemmaHarmonicForms_holds
theorem a2o_frN (ht : TopOf) : A2o ∧ FrN := endOf_holds cohIso_holds highestWeightDecomposition_holds sphEx_holds
  (parStep_holds cohIso_holds prodKill_holds moduleLyingOver_holds resAct_holds sphEx_holds satakeIntegralityIsobaric_holds levi_holds polRes_holds) (ht generalLinearCohomologyInputs_holds)
end AutomorphicCohomology
end
section
namespace AutomorphicCohomology
theorem a2o_holds : A2o := (a2o_frN TwistEigenspaceDegree.top_of).1
theorem frN_holds : FrN := (a2o_frN TwistEigenspaceDegree.top_of).2
end AutomorphicCohomology
end
section
namespace AutomorphicCohomology
theorem a2i_holds : A2i := InteriorCohomologyAssembly.parabolicStepImplication_holds generalLinearCohomologyInputs_holds
theorem main : A2i ∧ A2o ∧ FrN ∧ FSEx ∧ ∀ [IwahoriModel.Rank], Chr ∧ UnitaryCohomologyFiniteSpanning :=
  ⟨a2i_holds, a2o_holds, frN_holds, fSEx_holds, ⟨chr_holds, chrS_holds⟩⟩
end AutomorphicCohomology
end
