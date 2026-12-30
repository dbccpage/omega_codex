import Gln.Reciprocity.RegularWeight.HeckeAlgebras.KernelOperators.GenericityElement
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.KernelOperators.IwahoriHyperspecialLevels
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.BaseStatements
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.ParahoricLevel
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.GoodLevel
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.KernelOperators.LevelComparison
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.BlockIdempotentChain
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.IndicatorOperator
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Refinements.InducedFunctionInclusion
import Gln.Reciprocity.RegularWeight.Families.Patching.IwahoriToHyperspecial
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.BlockDiscriminant
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriKernels.Convolution
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriKernels.IwahoriIndicator
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.RelationsFromInvertibility
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.EndpointStatements
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.Construction
import Gln.Reciprocity.RegularWeight.Families.CoefficientRings.MatrixDivisibility
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.LevelAnnihilation
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CohomologyVanishing.TopDegree
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.StepEndpoints
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.NonvanishingNearDiagonal
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.PatchedAnnihilator
import Gln.Reciprocity.RegularWeight.Families.Patching.ActionThroughSubring
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.LengthInvariance
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.WeightCorrespondence
import Gln.Reciprocity.RegularWeight.Families.InitialPoint.LimitsOfSystems
import Gln.Reciprocity.RegularWeight.Families.Patching.MonomialReduction
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctors.IwahoriAnnihilator
import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.StandardLattice
import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.FamilyFibre
import Gln.Reciprocity.RegularWeight.Families.LimitPoints.ClearingDenominators
import Gln.Reciprocity.RegularWeight.Families.LimitPoints.HyperspecialWeightLattice
import Gln.Reciprocity.RegularWeight.Families.LimitPoints.LocalIwahoriData
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.ChainComplexComparison
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.StepDataExistence
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.ConjugatePartition
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.Swaps
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.GenericTuples
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.Main
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.LocalData
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightChains.Main
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PreliminaryField.CharacterKernelField
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.FrobeniusFlagRoots
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.ParahoricFixedVector
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.SymmetricPowerPurity
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.DegreeShiftingStatement
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.DeRhamLifting
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.IsomorphismInvariance
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.SwapChainStatement
import Gln.Reciprocity.RegularWeight.Families.Patching.PrimeUniqueness
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightChains.StandardBase
import Gln.Reciprocity.RegularWeight.Families.WeightChange.StepData
import Gln.Reciprocity.RegularWeight.Families.GenericRoots.ClassicalWeightFiniteness
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.BaseAndSteps
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.EndpointStatements
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.UltraproductPowers
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.WeightStatements
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.AutomorphyFromChangeOfWeight
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ prodGL)
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps ChangeOfWeight.WeightDictionary

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly.ParahoricTwinLattice
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)]
  {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}

theorem twin_cast {W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇} {𝒬b : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {ιb : ∀ n, 𝒬.I n → 𝒬b.I n}
    {J₁ J₂ : LvJ L Rank.r} {K₁ K₂ : Subgroup (W.LA.G LB.m)} (h : Twin W 𝒬b ιb J₁ K₁) (e₁ : J₁ = J₂) (e₂ : K₁ = K₂) :
    Twin W 𝒬b ιb J₂ K₂ := by
  subst e₁ e₂
  exact h

omit [Rank] in
theorem X_mem (i : Fin hA) : (MvPowerSeries.X i : PS E hA) ∈ maximalIdeal (PS E hA) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro h
  have h' := MvPowerSeries.isUnit_constantCoeff _ h
  rw [MvPowerSeries.constantCoeff_X] at h'
  exact not_isUnit_zero h'
end

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp)

def bt (rw : AdelicSymplecticBasics.Pl L → SymplecticTransfer.Blocks Rank.r) : letI := b.kA.lr; b.W.LA.V → SymplecticTransfer.Blocks b.LocalRingAtRank.m :=
  letI := b.kA.lr
  fun v => rw (b.W.pa v)

theorem blk (rw : AdelicSymplecticBasics.Pl L → SymplecticTransfer.Blocks Rank.r) : letI := b.kA.lr; SemistableCompatibility.ParahoricLifting.BlkOf b.W rw (bt b rw) := fun v a => rfl

set_option maxHeartbeats 1600000 in
theorem twin_of (hTw : SemistableCompatibility.ParahoricLifting.T.ParahoricTwinOfIwahoriTwin) (rw : AdelicSymplecticBasics.Pl L → SymplecticTransfer.Blocks Rank.r) (E₀ : Fld) (iw : Prop)
    (R' : Rep Rank.r (Ol l)) (rad : ℝ → ℝ) (K0 : Fld) (fd : FiniteDimensional ℚ_[l] E) (lv : b.TaylorWilesLevelConditions E₀)
    (hk : b.HeckeIdealLaws iw R' rad K0) (hiw : iw) (hJ : J = PatchingLocalRings.iwahoriLevelAbove l J) (J' : LvJ L Rank.r)
    (hJ' : J' = SemistableCompatibility.ParahoricLifting.parahoricLevelOver l (PatchingLocalRings.iwahoriLevelAbove l J) rw) (hg : IsHyperspecialOutsideLevel l J' S) :
    letI := b.kA.lr; Twin b.W b.𝒬b b.ιb J' (SemistableCompatibility.ParahoricLifting.kpG b.W.LA (bt b rw)) := by
  letI := b.kA.lr
  have h1 : Twin b.W b.𝒬b b.ιb (PatchingLocalRings.iwahoriLevelAbove l J) (b.W.LA.SemilocalIwahoriSubgroup b.LocalRingAtRank.m) := twin_cast hk.twin hJ (if_pos hiw)
  have hg' : IsHyperspecialOutsideLevel l (SemistableCompatibility.ParahoricLifting.parahoricLevelOver l (PatchingLocalRings.iwahoriLevelAbove l J) rw) S := hJ' ▸ hg
  have hη : ∀ a, b.W.η a ∈ maximalIdeal (PS E (q + r + 1)) := fun a =>
    (congrArg (fun x => x ∈ maximalIdeal (PS E (q + r + 1))) (hk.eta a).1).mpr (X_mem _)
  have h2 := @hTw _ l _ E L _ _ q b.U b.Λ b.𝒬 b.𝒬b b.ιb b.ix b.ixb (PatchingLocalRings.iwahoriLevelAbove l J) S (q + r + 1) b.kA.lr b.O' b.lO
    b.LocalRingAtRank b.𝒜.𝔇 b.W rw (bt b rw) fd Rank.pos (fun w hw => by simp [PatchingLocalRings.iwahoriLevelAbove, hw]) lv.generalLinearData.1 lv.generalLinearData.2 (blk b rw)
    lv.good.2 hg' hη h1
  exact twin_cast h2 hJ'.symm rfl

set_option maxHeartbeats 1600000 in
theorem lat_of (hWL : SemistableCompatibility.ParahoricLifting.T.WtLatP) (hSE : T.StdExt) (hSL : T.StdLat) (ι : Ql l ≃+* ℂ) (ϖ : OE E) (iw : Prop)
    (A₀ : ℕ) (fd : FiniteDimensional ℚ_[l] E) (lo : b.OkA ϖ iw A₀) (pl : b.PatchedComplexLaws ϖ)
    (rw : AdelicSymplecticBasics.Pl L → SymplecticTransfer.Blocks Rank.r) (J' : LvJ L Rank.r) (hJ' : J' = SemistableCompatibility.ParahoricLifting.parahoricLevelOver l (PatchingLocalRings.iwahoriLevelAbove l J) rw)
    (Tw : letI := b.kA.lr; CharpolyCoefficientIndex.AuxiliaryLevelData b.W J' (SemistableCompatibility.ParahoricLifting.kpG b.W.LA (bt b rw))) (lam : Dom b) (a : Fin r → ℕ) :
    letI := b.kA.lr
    ∃ (d : ℕ) (Wm : levelArithmeticSubgroup l J' →* Matrix (Fin d) (Fin d) (OE E)) (ρC : Representation ℂ (GLq L Rank.r) (Fin d → ℂ))
      (wt : (L →+* ℂ) → Fin Rank.r → ℤ) (V₂ : ProfiniteCoefficientModule (PS E (q + r + 1)) Tw.P.Δ),
      AutomorphicCohomology.IsWt wt ρC ∧ LatOf ι ρC Wm ∧ CharpolyCoefficientIndex.IsReducedLattice Tw (patchingVariableIdeal q r b.sc a true) Wm V₂ ∧
      @CharpolyCoefficientIndex.IsActionExtension _ l _ E L _ _ q b.U b.Λ b.𝒬 (PatchingLocalRings.iwahoriLevelAbove l J) (q + r + 1) b.kA.lr b.O' b.LocalRingAtRank b.𝒜.𝔇 b.W J' _ b.aO Tw lam.1
        (b.Vμ (lam, a, true)) V₂ ∧ WtIs b ι lam wt := by
  have hell : ∃ e : ℕ, 0 < e ∧ ∃ w : b.O'ˣ, ((l : ℕ) : b.O') = b.ϖ' ^ e * w := by
    obtain ⟨e, w, he, hw', -⟩ := lo.ell.2
    exact ⟨e, he, w, hw'⟩
  have h := @hWL hSE hSL _ l _ E L _ _ q b.U b.Λ b.𝒬
    (PatchingLocalRings.iwahoriLevelAbove l J) (q + r + 1) b.kA.lr b.O' b.lO b.aO b.LocalRingAtRank b.𝒜.𝔇 b.W J' _ Tw b.s b.ϖ' b.hL b.eb ι lam.1 lam.2
    (PatchingLocalRings.patchingVariableIdeal q r b.sc a true) (b.Vμ (lam, a, true)) (b.Aμ (lam, a, true)) rw (bt b rw) fd (blk b rw) hJ' rfl
    (fun w hw => by simp [PatchingLocalRings.iwahoriLevelAbove, hw]) lo.alg pl.eb hell (lo.std (lam, a, true))
    (lo.bnd (lam, a, true)).1
  obtain ⟨d, Wm, ρC, wt, V₂, -, -, hIsWt, hLat, hLatV, hLnk, hwt⟩ := h
  exact ⟨d, Wm, ρC, wt, V₂, hIsWt, hLat, hLatV, hLnk, fun e i => (hwt e i).trans rfl⟩
end
end ReciprocityAssembly.ParahoricTwinLattice
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ prodGL)
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps ChangeOfWeight.WeightDictionary

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly.EndWeightAnnihilation
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp)

set_option maxHeartbeats 1600000 in
theorem annihilation_of_heckeIdealLaws (hKP : SemistableCompatibility.ParahoricLifting.T.IwahoriToParahoricTransfer) (hIH : SemistableCompatibility.ParahoricLifting.T.IwahoriToParahoric) (ϖ : OE E) (iw : Prop) (B₀ : ℕ) (R' : Rep Rank.r (Ol l))
    (rad : ℝ → ℝ) (K0 : Fld) (fd : FiniteDimensional ℚ_[l] E) (lo : b.OkA ϖ iw B₀) (hk : b.HeckeIdealLaws iw R' rad K0)
    (rw : AdelicSymplecticBasics.Pl L → SymplecticTransfer.Blocks Rank.r) (J' : LvJ L Rank.r)
    (Tw : letI := b.kA.lr; CharpolyCoefficientIndex.AuxiliaryLevelData b.W J' (SemistableCompatibility.ParahoricLifting.kpG b.W.LA (ParahoricTwinLattice.bt b rw))) (lam : Dom b)
    (V : ProfiniteCoefficientModule b.A.R b.LocalRingAtRank.IwahoriTorusMonoid) (V₂ : ProfiniteCoefficientModule (PS E (q + r + 1)) Tw.P.Δ)
    (hLnk : @CharpolyCoefficientIndex.IsActionExtension _ l _ E L _ _ q b.U b.Λ b.𝒬 (PatchingLocalRings.iwahoriLevelAbove l J) (q + r + 1) b.kA.lr b.O' b.LocalRingAtRank b.𝒜.𝔇 b.W J' _ b.aO Tw
      lam.1 V V₂) (j : ℕ) (z : Tr b →+* Ql l) (h1 : Lin b z)
    (h2 : ∀ f : Tr b, (∀ v : b.𝒜.𝒦₀.K j V, f • v = 0) → z f = 0)
    (hg : letI := b.kA.lr; SemistableCompatibility.ParahoricLifting.IsBlockGeneric b.W (ParahoricTwinLattice.bt b rw) lam.1 fun t => z (b.𝒜.𝔇.utT l t)) :
    letI := b.kA.lr; CharpolyCoefficientIndex.KillsPatchedAnnihilator Tw V₂ (z.comp (CharpolyCoefficientIndex.thR b.W)) :=
  @hKP hIH _ l _ E L _ _ q b.U b.Λ b.𝒬 (PatchingLocalRings.iwahoriLevelAbove l J) (q + r + 1) b.kA.lr b.O' b.lO b.aO b.LocalRingAtRank b.𝒜.𝔇 b.W J' _ Tw
    lam.1 V V₂ b.𝒜.𝒦₀ j z (ParahoricTwinLattice.bt b rw) fd Rank.pos hk.idl lo.alg lam.2 hLnk b.𝒜.anchor₀ h2 h1 rfl hg

set_option maxHeartbeats 1600000 in
theorem base (hDens : T.LinearPointsDense) (hLink : T.WtLink) (hOcc : SemistableCompatibility.ParahoricLifting.T.EndpointOccurrence) (hNak : T.PatchedNakayama) (hCmp : T.CmpOf)
    (hO0 : T.PatchedFibreOccurrence) (hOU : T.SupportToBaseSystem) (hTop : NormFunctor.TopFin) (hDlp : SemistableCompatibility.ParahoricLifting.T.DlpP) (hWL : SemistableCompatibility.ParahoricLifting.T.WtLatP)
    (hKP : SemistableCompatibility.ParahoricLifting.T.IwahoriToParahoricTransfer) (hIH : SemistableCompatibility.ParahoricLifting.T.IwahoriToParahoric) (hTw : SemistableCompatibility.ParahoricLifting.T.ParahoricTwinOfIwahoriTwin) (hSE : T.StdExt) (hSL : T.StdLat)
    (ϖ : OE E) (bb N : ℕ) (A₀ : CompleteNoetherianLocalAlgebra E) (t : A₀.R) (jΛ : Λp.R →ₐ[OE E] A₀.R ⧸ FramedDeformation.spanAlgebraMapPow ϖ N A₀.R)
    (ι : Ql l ≃+* ℂ) (R : Rep Rank.r (Ol l)) (ν : HodgeTateWeightFamily l) (E₀ : Fld) (iw : Prop) (B₀ : ℕ) (R' : Rep Rank.r (Ol l))
    (rad : ℝ → ℝ) (K0 : Fld) (fd : FiniteDimensional ℚ_[l] E) (lv : b.TaylorWilesLevelConditions E₀) (lo : b.OkA ϖ iw B₀) (pl : b.PatchedComplexLaws ϖ)
    (hk : b.HeckeIdealLaws iw R' rad K0) (hinv : HodgeTateGaloisInvariant L ν) (hiw : iw) (hJ : J = PatchingLocalRings.iwahoriLevelAbove l J)
    (rw : AdelicSymplecticBasics.Pl L → SymplecticTransfer.Blocks Rank.r) (J' : LvJ L Rank.r) (hJ' : J' = SemistableCompatibility.ParahoricLifting.parahoricLevelOver l (PatchingLocalRings.iwahoriLevelAbove l J) rw)
    (hg : IsHyperspecialOutsideLevel l J' S) (hoff : ∀ w ∉ UnitaryTraceFormula.ovP L l, J' w = J w)
    (aL : (Level.triv (OE E) (levelAwayFromPrime l J')).Act (MvPolynomial (IxS Rank.r S) (OE E))) (hsL : IsSys aL (sphericalHeckeMultiset Rank.r S))
    (aC : (Level.triv ℂ (prodGL J')).Act (MvPolynomial (IxS Rank.r S) ℂ)) (hsC : IsSys aC (sphericalHeckeMultiset Rank.r S))
    (hsph : ∀ x : IxS Rank.r S, AutomorphicCohomology.ActsAsSphericalHeckeOperator aC x.1.1 (x.2.val + 1) (X x))
    (lam : Dom b) (a : Fin r → ℕ) (hw : HasHodgeTateWeightsAt b lam ν)
    (hFr : letI := b.kA.lr; ∀ i : IxS Rank.r S, i.1.1 ∈ heckeComparisonPlaces₂ l b.cP E₀ L →
      ∃ (c : ∀ n, b.𝒬.I n) (x : ∀ n, b.𝒬.WeylInvariantLevelRing (maximalIdeal (PS E (q + r + 1))) n),
        (∀ᶠ n in (b.U : Filter ℕ), b.ix n (c n) = (i.1.1, i.2.val + 1, true) ∧ x n = b.𝒬.tW _ n (X (c n))) ∧
        (i.2.val = 0 → ∀ z : Tr b →+* Ql l, (b.F ϖ bb N A₀ t jΛ).HeckeGaloisLinkedPlain b.GaloisSubsetSequence z (OPt.pt b.ξR) → ∀ P φ, TameTaylorWilesSystems.Ov i.1.1 P →
          IsFrob L P φ → (gen R φ⁻¹).val.trace = z (CharpolyCoefficientIndex.thR b.W x))) :
    letI := b.kA.lr
    ∃ ge : Tr b, (∀ z : Tr b →+* Ql l, Lin b z →
        SemistableCompatibility.ParahoricLifting.IsBlockGeneric b.W (ParahoricTwinLattice.bt b rw) lam.1 (fun t => z (b.𝒜.𝔇.utT l t)) → z ge ≠ 0) ∧
      WeightChangeData.EndIn (b.F ϖ bb N A₀ t jΛ) b.GaloisSubsetSequence (b.Vμ (lam, a, true)) ge b.ξR L ι R ν J' S E₀ b.cP := by
  have hr : 0 < Rank.r := Rank.pos
  have hD := @hDlp _ l _ E L _ _ q b.U b.Λ b.𝒬 (PatchingLocalRings.iwahoriLevelAbove l J) (q + r + 1) b.kA.lr b.O' b.lO b.aO
    b.LocalRingAtRank b.𝒜.𝔇 b.W (ParahoricTwinLattice.bt b rw) lam.1
  obtain ⟨dl, hdl⟩ := hD
  have htw := ParahoricTwinLattice.twin_of b hTw rw E₀ iw R' rad K0 fd lv hk hiw hJ J' hJ' hg
  have hT := @TwinDatumConstruction.nonempty_twD_of_twin _ l _ E L _ _ q b.U b.Λ b.𝒬 (PatchingLocalRings.iwahoriLevelAbove l J) (q + r + 1) b.kA.lr b.O' b.LocalRingAtRank b.𝒜.𝔇 b.W
    _ _ _ _ htw
  obtain ⟨Tw⟩ := hT
  have hL := ParahoricTwinLattice.lat_of b hWL hSE hSL ι ϖ iw B₀ fd lo pl rw J' hJ' Tw lam a
  obtain ⟨d, Wm, ρC, wt, V₂, hIsWt, hLat, hLatV, hLnk, hwt⟩ := hL
  have hHT := hLink b ι ϖ lam ν wt pl hinv hw hwt
  have hVf := @FinitenessAndLattice.fin_of _ l _ E L _ _ q b.U b.Λ b.𝒬 (PatchingLocalRings.iwahoriLevelAbove l J) (q + r + 1) b.kA.lr b.O' b.lO b.aO b.LocalRingAtRank b.𝒜.𝔇
    b.W J' _ Tw lam.1 (b.Vμ (lam, a, true)) V₂ _ d Wm hLnk hLatV
  have hF := GenericityElement.exists_finI_and_intP_of_finite b fd (b.Vμ (lam, a, true)) hVf
  obtain ⟨I₀, hFI, hIP⟩ := hF
  have hge := fun z hz => GenericityElement.geOf_z b False dl z hz not_false
  refine ⟨GenericityElement.geOf b False dl, fun z hz hg => (hge z hz).trans_ne ((hdl _).2 hg), ?_⟩
  refine ParahoricLevelEnd.endIn_of b ϖ bb N A₀ t jΛ ι R ν E₀ b.cP (b.Vμ (lam, a, true)) (GenericityElement.geOf b False dl) fd hr hg
    Tw Wm ρC wt V₂ hIsWt hLat hHT aL hsL aC hsC hsph I₀ hFI hIP hDens (SupportAndUnits.unit_l b.𝒜.𝔇 l) ?_ ?_ hFr
  · intro j z h1 h2 h3
    exact annihilation_of_heckeIdealLaws b hKP hIH ϖ iw B₀ R' rad K0 fd lo hk rw J' Tw lam (b.Vμ (lam, a, true)) V₂ hLnk j z h1 h2
      ((hdl _).1 ((hge z h1).symm.trans_ne h3))
  · intro z h1 h2 h3
    exact hOcc hNak hCmp hO0 hOU hTop b ι E₀ ϖ iw B₀ R' rad K0 J' _ Tw a d Wm V₂ aL z fd lv lo hk hg hoff htw hsL
      hLatV h1 h2 h3

end
end ReciprocityAssembly.EndWeightAnnihilation
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ prodGL)
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps ChangeOfWeight.WeightDictionary

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly.ParahoricIwahoriLevel

theorem levR_levI {L : Fld} [NumberField L] {m : ℕ} (l : ℕ) (J : LvJ L m) (rw : AdelicSymplecticBasics.Pl L → SymplecticTransfer.Blocks m) :
    SemistableCompatibility.ParahoricLifting.parahoricLevelOver l J rw = SemistableCompatibility.ParahoricLifting.parahoricLevelOver l (PatchingLocalRings.iwahoriLevelAbove l J) rw := by
  funext w
  by_cases hw : w ∈ UnitaryTraceFormula.ovP L l <;> simp [SemistableCompatibility.ParahoricLifting.parahoricLevelOver, PatchingLocalRings.iwahoriLevelAbove, hw]

set_option maxHeartbeats 1600000 in
theorem endAtP_of : ChangeOfWeight.T.LinearPointsDense → ChangeOfWeight.T.WtLink → SemistableCompatibility.ParahoricLifting.T.EndpointOccurrence → ChangeOfWeight.T.FrEnd → ChangeOfWeight.T.PatchedNakayama → ChangeOfWeight.T.CmpOf → ChangeOfWeight.T.PatchedFibreOccurrence →
    ChangeOfWeight.T.SupportToBaseSystem → NormFunctor.TopFin → NormFunctor.C.SysEx → SemistableCompatibility.ParahoricLifting.T.DlpP → SemistableCompatibility.ParahoricLifting.T.WtLatP → SemistableCompatibility.ParahoricLifting.T.IwahoriToParahoricTransfer → SemistableCompatibility.ParahoricLifting.T.IwahoriToParahoric →
    SemistableCompatibility.ParahoricLifting.T.ParahoricTwinOfIwahoriTwin → ChangeOfWeight.T.StdExt → ChangeOfWeight.T.StdLat → SemistableCompatibility.ParahoricLifting.T.EndAtP := by
  intro hDens hLink hOcc hFr hNak hCmp hO0 hOU hTop hSys hDlp hWL hKP hIH hTw hSE hSL
  intro L _ _ n₀ mC l _ ι E I r b rw hiw hb lam a hw
  letI := I.rk
  have hg : IsHyperspecialOutsideLevel l (SemistableCompatibility.ParahoricLifting.parahoricLevelOver l I.J rw) I.S := SemistableCompatibility.ParahoricLifting.goodJ_parahoricLevelOver l I.J I.S rw hb.lv.good.1 I.goodH
  have hS := hSys L (n₀ * mC) l ι I.rk.pos (SemistableCompatibility.ParahoricLifting.parahoricLevelOver l I.J rw) I.S hg
  obtain ⟨hAL, aC, hsC, hsph⟩ := hS
  have hA := hAL (OE E)
  obtain ⟨aL, hsL⟩ := hA
  exact @EndWeightAnnihilation.base I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b hDens hLink hOcc hNak hCmp hO0 hOU hTop hDlp hWL
    hKP hIH hTw hSE hSL I.ϖ I.b I.N I.A I.t I.j ι I.R I.ν I.E₀ I.iw I.A₀ I.R' (I.rad I.δ₀) I.K0 I.top.ok.fd
    hb.lv hb.lo hb.pl hb.hk I.inv.1 hiw (IwahoriOrHyperspecialLevel.level_eq_levI_of_iwahori I hiw) rw (SemistableCompatibility.ParahoricLifting.parahoricLevelOver l I.J rw) (levR_levI l I.J rw) hg
    (fun w hw' => if_neg hw') aL hsL aC hsC hsph lam a hw (hFr I b hb)

end ReciprocityAssembly.ParahoricIwahoriLevel
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ prodGL)
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps ChangeOfWeight.WeightDictionary

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly.EndWeightOccurrence

theorem occEndP : SemistableCompatibility.ParahoricLifting.T.EndpointOccurrence := by
  intro hNak hCmp hOcc hUp hTop _ l _ E L _ _ q D Q J S r Λp b ι E₀ ϖ iw A₀ R' rad K0 J' K' T a d Wm V₂ a₀ z
    hfd hL hA hH hgood hoff htwin hsys hLat hKil hLin hη
  have h1 := fun i => (congrArg (fun t => z (b.𝒜.𝔇.alg l t)) ((hH.eta i).2 0)).symm.trans (hη i 0)
  have hG : GeneralLinearGlobalData b.𝒬 J' b.ix :=
    SemistableCompatibility.ParahoricLifting.generalLinearGlobalData_of_eq_off hL.generalLinearData.1 fun w hw => (hoff w hw).trans (if_neg hw : PatchingLocalRings.iwahoriLevelAbove l J w = J w).symm
  have hβ := @InvariantRingOperators.isE_bt_and_dn_eq _ l _ E L _ _ q D Q J S r Λp b b.kA.lr E₀ hL iw R' rad K0 hH
  exact @TwinConstruction.twin hNak hCmp hOcc hUp hTop _ l _ E L _ _ q r d b.U b.Λ b.𝒬 (iwahoriLevelAbove l J) b.kA.lr b.O' b.LocalRingAtRank b.𝒜.𝔇 b.W J' K' T
    b.kA.noeth S b.ix ι hfd hL.free hgood hG (fun i => (hH.eta i).1) b.kA.complete b.sc a hA.sc Wm V₂ hLat a₀ hsys _ _
    hβ z hKil h1 hLin

end ReciprocityAssembly.EndWeightOccurrence
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements SemistableCompatibility.ParahoricLifting ChangeOfWeight ChangeOfWeight.IwahoriHeckeAction SemistableCompatibility.IwahoriParahoricCosets SemistableCompatibility.ParahoricKernelFunction SemistableCompatibility.ParahoricKernelConvolution SemistableCompatibility.ParahoricIndicatorOperator SemistableCompatibility.UniversalParahoricOperator SemistableCompatibility.ParahoricOperatorProduct
open ChangeOfWeight.InducedFunctionInclusion (killPhi patchedComplexInclusion patchedComplexInclusion_injective incA_naturality_filtration_succ patchedComplexInclusion_C_smul smul_limit_eq_zero_of_rep exists_eq_incA_apply filtration_succ_le₂)

noncomputable section
namespace SemistableCompatibility
namespace ParahoricComparisonSecondPart

set_option maxHeartbeats 4000000 in
theorem parahoricSecondProperty_holds : SemistableCompatibility.ParahoricComparisonStatements.ParahoricSecondProperty := by
  intro p _ A Γ 𝒢 Δ Tp Δ' Tp' Y _ _ _ _ _ _ _ _ _ U R _ 𝒳 P P' 𝒜 ℬ e e' 𝔇 φ ε 𝔇' φ' ε' m Pl _ _ K _ L β ω tU Mi
    V V' ev ac nv j gI cv civ hP hP' hι hp hq hKi hKh hΔ hMi ht hF hacF hac' hacn hnvc hn1 descentField1 hcvp hci g1 g2 hform
  letI : AddCommGroup (LocalizedLimitCohomology p 𝔇 V j) := moduleAddCommGroup p 𝔇 V j
  letI : Module (Ap A p) (LocalizedLimitCohomology p 𝔇 V j) := Module.compHom _ (apM p (𝔇.alg p) (alg_p_unit p 𝔇))
  intro r hr x
  have hIw : ∀ x, gI x ∈ 𝔇.IwG ↔ ∀ v, ω x v ∈ iwahoriSubgroup (L v) m := fun x => (g2 x).trans (hKi x)
  have hPK : ∀ g ∈ P.K, g ∈ P'.K := fun g h => (hKh g).2 fun v => iwahori_par _ _ ((hKi g).1 h v)
  have hKM : ∀ g ∈ P'.K, g ∈ Mi := fun g h => (hMi g).2 fun v => (mem_kmax_of_mem_blockParahoric _ _ ((hKh g).1 h v)).1
  have hembI : ∀ k : Δ, 𝔇.emb k = gI (e.symm k) := fun k => by rw [← g1, MulEquiv.apply_symm_apply]
  have hclsK : ∀ δ : P.Δ, (δ : 𝒢) ∈ P.K → 𝔇.cls (e δ) = 1 := fun δ h => by
    obtain ⟨k, hk1, hk2⟩ := 𝔇.iwahori_surjective (gI δ) ((g2 δ).2 h)
    have : e.symm k = δ := by
      rw [hembI] at hk2
      exact Subtype.ext (gI.injective hk2)
    rw [← this, MulEquiv.apply_symm_apply]; exact hk1
  have hcls1 : 𝔇.cls (e 1) = 1 := hclsK 1 (by simpa using P.K.one_mem)
  have hnv : ∀ δ : P.Δ, (δ : 𝒢) ∈ P.K → nv δ = 1 := fun δ h =>
    (hnvc δ 1 (by rw [hclsK δ h, hcls1])).trans hn1
  have hPa0 : ∀ (δ : P.Δ), (δ : 𝒢) ∈ P.K → ∀ (g : Mi), (g : 𝒢) = δ → ∀ x, ac g x = V.act (e δ) x :=
    fun δ h g hg x => by rw [hacn δ g hg.symm x, hnv δ h, one_smul]
  have hcl : ∀ k : Δ, 𝔇.cls k = 1 → ∀ (g : Mi), (g : 𝒢) = gI.symm (𝔇.emb k) → ∀ x, ac g x = V.act k x :=
    fun k hk g hg x => by
      have hδ : ((e.symm k : P.Δ) : 𝒢) ∈ P.K := (g2 _).1 (by rw [← hembI]; exact 𝔇.iwahori_emb_mem k hk)
      have := hPa0 (e.symm k) hδ g (by rw [hg, hembI, MulEquiv.symm_apply_apply]) x
      rwa [MulEquiv.apply_symm_apply] at this
  set C' : ∀ n, 𝔇.H n := fun n => φ n (MvPolynomial.C (r n)) with hC'
  have hbY : ∀ Y : ∀ k, UPr U 𝔇'.H (fun n => (𝔇'.D n (V'.q k)).H j),
      (∀ k, upMap U (fun n => (𝔇'.map n (V'.tr k)).hmap j) (Y (k + 1)) = Y k) →
      ∀ k, (fun n => φ' n (MvPolynomial.C (r n))) • Y k = 0 := by
    intro Y hY k
    have h1 : (fun n => φ' n (MvPolynomial.C (r n))) ∈ Submodule.annihilator (𝔇'.PatchedCohomologyLimit V' j) :=
      (Submodule.mem_iInf _).1 hr j
    rw [Submodule.mem_annihilator] at h1
    exact congrFun (h1 Y hY) k
  have kill : ∀ Φ : ∀ n k, AdditiveChainMap₂ (𝔇.D n (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V k))) (𝔇.D n (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V k))),
      (∀ n k j v, (𝔇.map n (Pk.qHom V (filtration_succ_le₂ V k))).f j ((Φ n (k + 1)).1 j v) =
        (Φ n k).1 j ((𝔇.map n (Pk.qHom V (filtration_succ_le₂ V k))).f j v)) →
      (∀ n k j v, ∃ w, (Φ n k).1 j v =
        (patchedComplexInclusion 𝒳 P P' 𝒜 ℬ e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM hι 𝔇 φ ε 𝔇' φ' ε' hP hP' n k).f j w) →
      ∀ ξ : ∀ k, UPr U 𝔇.H (fun n => (𝔇.D n (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V k))).H j),
      (∀ k, Pk.plainUltraproductMap 𝔇 (Pk.qHom V (filtration_succ_le₂ V k)) j (ξ (k + 1)) = ξ k) →
      ∀ k, C' • upA U (fun n => (Φ n k).hm j) (ξ k) = 0 :=
    fun Φ hΦ him ξ hξ k => killPhi (fun n k => 𝔇.map n (Pk.qHom V (filtration_succ_le₂ V k))) (fun n k => 𝔇'.map n (V'.tr k)) Φ
      (fun n k => patchedComplexInclusion 𝒳 P P' 𝒜 ℬ e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM hι 𝔇 φ ε 𝔇' φ' ε' hP hP' n k) C'
      (fun n => φ' n (MvPolynomial.C (r n)))
      (fun n k j => patchedComplexInclusion_injective 𝒳 P P' 𝒜 ℬ e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM hι 𝔇 φ ε 𝔇' φ' ε' hP hP' n k j)
      him hΦ (fun n k j w => incA_naturality_filtration_succ 𝒳 P P' 𝒜 ℬ e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM hι 𝔇 φ ε 𝔇' φ' ε' hP hP' n k j w)
      (fun n k j w => patchedComplexInclusion_C_smul 𝒳 P P' 𝒜 ℬ e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM hι 𝔇 φ ε 𝔇' φ' ε' hP hP' n k j (r n) w)
      j hbY ξ hξ k
  have toMt : ∀ (w : Pk.PlainCohomologyLimit 𝔇 V j) (t : Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)), C' • w = 0 →
      (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) C') • (LocalizedModule.mk w t : LocalizedLimitCohomology p 𝔇 V j) = 0 := fun w t hw => by
    rw [← Localization.mk_one_eq_algebraMap, LocalizedModule.mk_smul_mk, hw, LocalizedModule.zero_mk]
  set a1 := invertPrimeNumerator p 0 (1 : Ap A p) with ha1
  by_cases hz : ∃ v, placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω v (civ v) (parahoricIndicator₂ (L v) (β v) (Ap A p)) = 0
  · obtain ⟨v, hv⟩ := hz
    rw [List.prod_eq_zero (List.mem_map.2 ⟨v, Finset.mem_toList.2 (Finset.mem_univ v), hv⟩), LinearMap.zero_apply,
      smul_zero]
  · simp only [not_exists] at hz
    have hρ := fun v => (rhoV_one p 𝔇 gI V Mi ac hacF j m K L β ω v hMi (civ v)).resolve_left (hz v)
    by_cases hPl : (Finset.univ : Finset Pl).toList = []
    · have hPK' : ∀ g ∈ P'.K, g ∈ P.K := fun g _ =>
        (hKi g).2 fun v => absurd (Finset.mem_toList.2 (Finset.mem_univ v)) (by rw [hPl]; exact List.not_mem_nil)
      rw [hPl, List.map_nil, List.prod_nil, Module.End.one_apply]
      induction x using LocalizedModule.induction_on with
      | h z t =>
        refine toMt z t ?_
        let Φ : ∀ n k, AdditiveChainMap₂ (𝔇.D n (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V k))) (𝔇.D n (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V k))) :=
          fun n k => ⟨fun j => AddMonoidHom.id _, fun j v => rfl⟩
        refine smul_limit_eq_zero_of_rep 𝔇 V j Φ C' (kill Φ (fun n k j v => rfl)
          (fun n k j v => exists_eq_incA_apply 𝒳 P P' 𝒜 ℬ e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM hι 𝔇 φ ε 𝔇' φ' ε' hP hP'
            hPK' n k j v)) z z (fun W => ⟨idx V W, le_idx V W, ?_⟩)
        rw [ultraproductAddHom_id U _ (fun n v => AdditiveChainMap₂.cohomologyMap_id₂ _ j (fun w => rfl) v)]
        exact (z.2 _ _ (le_idx V W)).symm
    · rw [prodL p 𝔇 gI V Mi ac hacF j L β ω hMi hIw hcl a1 _ hρ _ (Finset.nodup_toList _) hPl x]
      induction x using LocalizedModule.induction_on with
      | h z t =>
        rw [awayLocalizedAddHom_mk]
        refine toMt _ t ?_
        rw [Finset.toList_toFinset]
        let Φ : ∀ n k, AdditiveChainMap₂ (𝔇.D n (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V k))) (𝔇.D n (Pk.finiteQuotientModule V (FiltrationOpenSubmodule V k))) :=
          fun n k => hkC 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hacF k) (scaledPartialParahoricIndicator L β ω a1 Finset.univ) 1 n
        refine smul_limit_eq_zero_of_rep 𝔇 V j Φ C' (kill Φ
          (fun n k j v => levelHecke_naturality 𝔇 gI V Mi ac (filtration_succ_le₂ V k) _ _ _ _ (okK_scaledIndicator (β := β) hMi hIw hcl _ a1 _) (okK_scaledIndicator (β := β) hMi hIw hcl _ a1 _)
            n j v)
          (fun n k j v => indicatorOperator_mem_range_inclusion 𝒳 P P' 𝒜 ℬ e e' V V' ev Mi ac hF hacF hac' hPa0 hPK hKM hι 𝔇 φ ε 𝔇' φ' ε' hP hP'
            L β ω gI hMi hIw hcl hKi hKh hform a1 n k j v)) _ z (fun W => ⟨idx V W, le_idx V W, ?_⟩)
        unfold hkL
        rw [dif_pos (fun i => okK_scaledIndicator (β := β) hMi hIw hcl _ a1 _)]
        rfl

end ParahoricComparisonSecondPart
end SemistableCompatibility
end
end
section

noncomputable section
namespace SemistableCompatibility
namespace ParahoricLifting

theorem iwahoriToParahoric_of (h : SemistableCompatibility.ParahoricLifting.T.ParahoricTorusGeneration) : SemistableCompatibility.ParahoricLifting.T.IwahoriToParahoric :=
  SemistableCompatibility.ParahoricComparisonAssembly.iwahoriToParahoric_of_combined_of_annihilation
    (SemistableCompatibility.ParahoricComparisonAssembly.parahoricCombinedProperty_of (SemistableCompatibility.ParahoricComparisonAssembly.parahoricFirstProperty_of_hecke NearbyCycles.iwahoriConvolution_holds NearbyCycles.iwahoriCommutation_holds NearbyCycles.iwahoriIndicatorIdentity_holds NearbyCycles.torusOperatorHecke_holds)
      SemistableCompatibility.ParahoricComparisonSecondPart.parahoricSecondProperty_holds)
    (SemistableCompatibility.ParahoricAnnihilationProof.parahoricAnnihilation_of_generation EichlerShimuraIwahori.ihTau h)

end ParahoricLifting
end SemistableCompatibility
end
end
section

open ChangeOfWeight Classicality NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.ParahoricTwin

theorem twinP_holds : SemistableCompatibility.ParahoricLifting.T.ParahoricTwinOfIwahoriTwin := by
  intro _ l _ E L _ _ q U Λ 𝒬 𝒬b ιb ix ixb J S hA _ O' _ LB 𝔇 W rw β hfd hr hJ hd hdb hb hg hg' hη hT
  have hex := hT.ex
  obtain ⟨P₀, 𝔇₀, φ₀, ε₀, hK₀, hΔ₀, hat₀, hpat₀, hI₀, Pkb, ρR, ρ, τ, τ', h1, h2, h3, h4, h5, h6, h7, hDt,
    𝔇b₀, φb₀, εb₀, hpb₀, hIb₀⟩ := hex
  have hl := SemistableCompatibility.ParahoricGoodLevel.natCast_mem_maximalIdeal_PS E hA
  let P' := NormFunctor.PatchedFunctorAtDatum.trivialOperatorDatum W.P.ι (SemistableCompatibility.ParahoricLifting.kpG W.LA β)
  have ha' : GeneralLinearAtP l W.j (SemistableCompatibility.ParahoricLifting.parahoricLevelOver l J rw) P' :=
    SemistableCompatibility.ParahoricGoodLevel.generalLinearAtP_parahoric W.loc LB.m W.rk W.j W.hj rw β hb J W.P W.generalLinearAtP₂
  have hdR := SemistableCompatibility.ParahoricGoodLevel.generalLinearGlobalData_parahoricLevelOver rw hd
  have hdbR := SemistableCompatibility.ParahoricGoodLevel.generalLinearGlobalData_parahoricLevelOver rw hdb
  have hpa := NormFunctor.PatchedFunctorAtDatum.exists_patchedFunctor_at Classicality.toPatched_holds Classicality.brF_holds IntegralDuality.generalLinearCohomologyBounds_holds W.Pk P' W.j (MulEquiv.refl _) hr hdR hg' ha' hη hl
    (NormFunctor.PatchedFunctorAtDatum.trivialOperatorDatum_uniq _ _) rfl (NormFunctor.PatchedFunctorAtDatum.exists_maximalIdeal_pow_smul_top_eq_bot _)
  have hpb := NormFunctor.PatchedFunctorAtDatum.exists_patchedFunctor_at Classicality.toPatched_holds Classicality.brF_holds IntegralDuality.generalLinearCohomologyBounds_holds Pkb P' W.j (MulEquiv.refl _) hr hdbR hg' ha' hη hl
    (NormFunctor.PatchedFunctorAtDatum.trivialOperatorDatum_uniq _ _) rfl (NormFunctor.PatchedFunctorAtDatum.exists_maximalIdeal_pow_smul_top_eq_bot _)
  obtain ⟨𝔇', φ', ε', hpa'⟩ := hpa
  obtain ⟨𝔇b, φb, εb, hpb'⟩ := hpb
  have hTop := IntegralDuality.top_degree_vanishing L Rank.r l q q U Λ 𝒬b (SemistableCompatibility.ParahoricLifting.parahoricLevelOver l J rw) S ixb (OE E) (PS E hA) (W.LA.G LB.m) Unit
    (maximalIdeal (PS E hA)) W.η (cStd (OE E) q Rank.r) Pkb P' W.j hr hdbR hg' ha' hη hl
  exact ⟨⟨P', 𝔇', φ', ε', rfl, rfl, ha', hpa'.1, hpa'.2.2, Pkb, ρR, ρ, τ, τ', h1, h2, h3, h4, h5, h6, h7,
    ⟨_, hTop.2.2⟩, 𝔇b, φb, εb, hpb'.1, hpb'.2.2⟩⟩

end SemistableCompatibility.ParahoricTwin
end
end
section

namespace SemistableCompatibility.ParahoricLifting

theorem twinP : SemistableCompatibility.ParahoricLifting.T.ParahoricTwinOfIwahoriTwin := SemistableCompatibility.ParahoricTwin.twinP_holds

theorem wtLatP : SemistableCompatibility.ParahoricLifting.T.WtLatP := SemistableCompatibility.ParahoricWeightLattice.wtLatP

end SemistableCompatibility.ParahoricLifting
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ prodGL)
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps ChangeOfWeight.WeightDictionary

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly.ParahoricEndWeight

theorem atU_of_fixGalOf (hF : ChangeOfWeight.T.FixGalOf) : SemistableCompatibility.ParahoricLifting.T.EndpointsAtIwahoriLevel := by
  intro _ l _ E L _ _ q D Q J S r Λp b x hN hiw R k hk hR e c' ξ z hc hξ hn hl hE hs
  exact SemistableCompatibility.IwahoriEndpointEigenvalues.atAnyO hF b x hN hiw R k hk hR e c' ξ z hc hξ hn hl hE hs

theorem atU : SemistableCompatibility.ParahoricLifting.T.EndpointsAtIwahoriLevel := atU_of_fixGalOf NormFunctor.C.fixGalOfM

open ChangeOfWeight.T ChangeOfWeight.KillingAfterLocalization ChangeOfWeight.CharpolyCoefficientIndex ReciprocityAssembly NormFunctor NormFunctor.C IntegralDuality in
theorem endAtP : SemistableCompatibility.ParahoricLifting.T.EndAtP :=
  ParahoricIwahoriLevel.endAtP_of densLHolds wtLinkHolds EndWeightOccurrence.occEndP frEndHolds patchedNakayama_holds cmpOfHolds occurrence_base_holds supportToBaseSystem_holds
    topFin_holds sysExM SemistableCompatibility.ParahoricLifting.dlpP SemistableCompatibility.ParahoricLifting.wtLatP SemistableCompatibility.ParahoricLifting.parahoric_kilP_holds (SemistableCompatibility.ParahoricLifting.iwahoriToParahoric_of SemistableCompatibility.ParahoricLifting.ihParT) SemistableCompatibility.ParahoricLifting.twinP
    stdExtHolds stdLatHolds

end ReciprocityAssembly.ParahoricEndWeight

end
end
section

open scoped Matrix Classical
open PadicHodge

namespace SemistableCompatibility
namespace LocalPlaceDataFromChain
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open EichlerShimuraIwahori EichlerShimuraIwahori.ShrunkSubgroupWeightSum EichlerShimuraIwahori.LocalCharacterIngredients EichlerShimuraIwahori.StepCharacterWeights EichlerShimuraIwahori.StepCharacterOrderMonotone EichlerShimuraIwahori.StepGenericity EichlerShimuraIwahori.SwapPointRelationStatements

theorem localPlaceDataWithRows_of_goodChain (n₀ m : ℕ) (hC : SemistableCompatibility.T.CrystallineCharacterLaws₂ p) (hL : SemistableCompatibility.T.SemistableLocalLaws) (hRN : SemistableCompatibility.T.MonodromyDatumPoints p) (hGC : SemistableCompatibility.T.GoodChain p)
    (hTB : SemistableCompatibility.T.TupleTensorBasePointSingle p (n₀ := n₀) (m := m)) (hTC : SemistableCompatibility.T.TuplePeriodsTwistInvariant p (n₀ := n₀) (m := m))
    (hTA : SemistableCompatibility.T.TupleSortedAdmissible p (n₀ := n₀) (m := m)) (hBC : SemistableCompatibility.T.BasePointConjInvariant p) (hAC : SemistableCompatibility.T.AdmConj p)
    (hTS : SemistableCompatibility.T.TupleSwapConnected p (n₀ := n₀) (m := m)) (hSO' : SemistableCompatibility.T.AdjacentSwapOrders p) (hGT : SemistableCompatibility.T.TupleGenericOfChainMonodromy p) (hGD : SemistableCompatibility.T.GenDat p)
    (hSa : PhiModuleTheory.P.Same p) (hPD : PhiModuleTheory.P.PDp p) (hSO : SemistableCompatibility.T.StepPropertiesOfData p) (hA : StepSwaps (p := p) (n₀ := n₀) (m := m))
    (hB : PtT (p := p) (n₀ := n₀) (m := m)) (hRl : EndpointRelations (p := p) (n₀ := n₀) (m := m))
    (hD : TupleGenericData (p := p) (n₀ := n₀) (m := m)) : SemistableCompatibility.T.LocalPlaceDataWithRows p (n₀ := n₀) (m := m) := by
  intro H C J G hG
  have hch := hGC m H C J G hG
  obtain ⟨H₁, γ, β, blk, lev, l₁, o₁, gC₁, gD₁, ch₁, γeq, genβ, mB, mL⟩ := hch
  have hinj : Function.Injective fun j => (blk j, lev j) := by
    intro j j' h
    simp only [Prod.mk.injEq] at h
    rcases lt_trichotomy j j' with h5 | h5 | h5
    · have := mL _ _ h.1 h5; omega
    · exact h5
    · have := mL _ _ h.1.symm h5; omega
  have hrk : ∀ k, (Finset.univ.filter fun j => k ≤ IteratedMapHeight.ht blk lev j).card ≤ rkJ J k := by
    intro k
    have hLp := hL p
    obtain ⟨-, hW, -⟩ := hLp
    have hn := hC.nrm H₁ 0 0 Fin.elim0 Fin.elim0 Fin.elim0 o₁ (fun i => i.elim0) (fun i => i.elim0)
    obtain ⟨H'', hl, f, T, π, he, -⟩ := hn
    have hty : TyL J H'' C := (SemistableMonotone.goodC_of_le_of_isOpen gC₁ hl he.op).2.2.1
    exact NilpotentColumnRankBound.rk_bound hinj hW hty (ch₁ H'' hl he.op f he.rd) k
  refine ⟨RowSizePartition.blocks blk lev n₀, RowSizePartition.rowTy hinj J hrk, ?_⟩
  intro χ' χ c Ks cls hKs hT' hT hcls hcls2
  have hI := StepDataExistence.exists_step_ingredients (c := c) (cls := cls) hC hL l₁ o₁ gC₁ gD₁ ch₁ γeq genβ mB mL hT' hT hcls
  obtain ⟨I, -, -, hIb, hIl⟩ := hI
  have hAI := hA H C J G χ' χ c Ks cls I hTS hAC hSO'
  obtain ⟨hA0, hA1⟩ := hAI
  have hRI := hRl H C J G χ' χ c Ks cls I hL hSa hPD hcls
  obtain ⟨hR1, hR2, hR3, hR4⟩ := hRI
  have hP := hB H C J G χ' χ c Ks cls I hL hRN hGT hcls
  have hGn := hD H C J G χ' χ c Ks cls I hC hRN hGD hcls
  have hrow := RowOrderAtPlace.rowAt I
  rw [hIb, hIl] at hrow
  refine ⟨I.H', step I, I.le, ⟨I.op, ⟨hKs, fun k => step_properties I hSO hL hTB hTC hTA hBC hAC hcls hcls2 k,
    fun δ => ⟨cls δ, rfl, fun k h => h.symm⟩, ?_, hA0, hA1⟩, fun k δ => Iff.rfl,
    fun k δ => ⟨(hP k 0 (Nat.zero_le 1)).1 δ, (hP k 1 le_rfl).1 δ⟩, hR1, hR2, hR3, hR4,
    fun k s hs => (hP k s hs).2.1, fun k => ⟨hGn k 0 (Nat.zero_le 1), hGn k 1 le_rfl⟩, ?_⟩, hrow⟩
  · intro k k' hk x h _
    change chS I k'.val x h = chS I k.val x h * I.θ k x h ^ 1
    rw [hk, chS_succ_eq_mul, pow_one]
  · intro k P hPm
    rcases hPm with rfl | hPm
    · exact (hP k 0 (Nat.zero_le 1)).2.2
    · rw [Set.mem_singleton_iff] at hPm; subst hPm; exact (hP k 1 le_rfl).2.2

end
end LocalPlaceDataFromChain

open BlockY in
theorem localPlaceDataWithRows_holds (p : ℕ) [Fact p.Prime] {n₀ m : ℕ} : T.LocalPlaceDataWithRows p (n₀ := n₀) (m := m) :=
  LocalPlaceDataFromChain.localPlaceDataWithRows_of_goodChain n₀ m (chrL_holds p) Main0.locS (A.realN p) (D.goodChainC p) (PeriodModule.tuple_base_point_holds p)
    (tupCrv p) (tupAdm p) (baseCj p) (admConj p) tupSwp swpOrd (genTup p) genDat (PhiModuleTheory.P.same p)
    (PhiModuleTheory.P.crystalline_character_sums_potentially_connected p) (stepProperties_holds p) stepSwaps_holds ptT relT genT

end SemistableCompatibility
end
section

namespace SemistableCompatibility.ParahoricLifting
theorem semistableConditionsWithRows_holds : SemistableCompatibility.T.SemistableConditionsWithRows := SemistableCompatibility.atPWRS_of_localPlaceDataWithRows fun p _ _ _ => SemistableCompatibility.localPlaceDataWithRows_holds p
end SemistableCompatibility.ParahoricLifting
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace SemistableCompatibility
namespace GlobalConstructionAssembly
open FramedDeformation FramedDeformation.LiftChainLocalSteps

theorem globalConstructionWithRows_of_parts (hLW : SemistableCompatibility.LocalRowStatements.T.LocalDataWithRows) (hFl : SemistableCompatibility.FieldChoiceWithRows.T.FinalFieldWithRows) (hU : T.UnrFd) (hFin : T.TaylorWilesDataForChain)
    (hEX : CoeffFieldChoiceStatements.CoefficientFieldChoice) (hGX : SemistableCompatibility.GlobalPointsWithRows.T.GlobalDataWithRows) (hPX : CoeffFieldChoiceStatements.PathDataStatement) (hOX : CoeffFieldChoiceStatements.FamiliesAwayFromL) (hLX : CoeffFieldChoiceStatements.PrimePowMemUniformiserPow) (hAX : CoeffFieldChoiceStatements.UniformiserPowDivisibility)
    (hNX : CoeffFieldChoiceStatements.NormOfAssociatedUniformiserPow) (hCY : LiftChainLocalSteps.T.ChainY) (hLk : LiftChainLocalSteps.T.LinkOverEll) (hTB : FramedDeformation.T.TanBd) (hNS : LiftChainLocalSteps.T.PointNearStepPoints)
    (hLo : FramedDeformation.T.LocEx) (hGd : GtSt.GoodDecompositionGroups) : SemistableCompatibility.ParahoricLifting.T.GlobalConstructionWithRows := by
  intro l _ n₀ mC L B a r r' R R' ν ν' 𝒞 Y Z ρ₀ row hRI hP hOff hExt hExt' hRep hInv hTr hCut hAt hHT hY hYg hZ hMu hρ hk
  obtain ⟨Ks, hKs⟩ := hLW l n₀ mC L B a r r' R R' ν ν' 𝒞 row hRI hP hExt hExt' hRep hInv hTr hCut hAt
    (fun j g hg => (hHT j g hg).1) (fun j g hg => (hHT j g hg).2)
  obtain ⟨L', M, u, h, δ, x, a₀, s, c₀, N₀', c₁, N₀, E₀, σ₀, Np, No, Eo, T, cc, hF, hKR⟩ :=
    hFl l n₀ mC L B a r r' 𝒞 ν ν' Ks ρ₀ Y Z row hP hOff hY hYg hZ hMu hρ hk hKs
  obtain ⟨hNF, hCM, hUnr⟩ := hU L' hF.fd
  have hN0 : 0 < N₀' := by have := hF.cN; omega
  refine ⟨L', M, hNF, hCM, u, h, δ, hF.twr, hF.fd, hF.disj,
    fun P h1 h2 => (hF.locZ P h1 h2).trans (inf_le_left.trans inf_le_left), hF.fdM, hF.galM, hF.LM,
    fun g hg i j => FramedDeformation.TwAsm2.small_lt hF.xlt hN0 ((hF.small g hg i j).2), hF.hinf, hF.upos,
    by rw [hF.del]; exact pow_pos (norm_pos_iff.2 hF.xne) _, hF.spanR, hF.spanR', hF.mu, hUnr, hF.k1, ?_⟩
  intro E₁ hE₁
  obtain ⟨E, D, rE, ϖ, b, c, N, N₀, dp, A, Λ, t, j, a₀, a₁, rt, ε, x₀, y₀, y₁, β, σ₀, Ks, yk, hE, hDF, hDL, ha,
    hR', hrE, hout, hW, hSR, hrad⟩ := SemistableCompatibility.RowStepsAssembly.assembly_with_rows hEX hGX hPX hOX hLX hAX hNX hCY hLk hTB hNS hLo hGd hP hInv hF hKR E₁ hE₁
  refine ⟨E, D, rE, ϖ, b, c, N, N₀, dp, A, Λ, t, j, a₀, a₁, rt, ε, x₀, y₀, y₁, β, σ₀, Ks, yk, hE, hDF, hDL, ha,
    hR', hrE, hout, hW, hSR, hrad, ?_⟩
  intro h' K bad hh' hK hKc
  have hcm : CM D.F D.L := hW.ok.cm
  obtain ⟨q, ι, Q, hq, hQ⟩ := hFin l n₀ mC L' M (fun g => (D.R' g).map ((↑) : OE E → Ql l)) u h δ E D rE ϖ b c N
    N₀ dp A Λ t j a₀ a₁ rt ε x₀ y₀ y₁ β σ₀ 𝒞 Ks yk ν ν' (AutomorphicCohomology.lz L' (n₀ * mC)) bad hW hcm hF.upos hF.hinf h' K hh' hK hKc
  refine ⟨q, ι, Q, hq, fun n => ⟨(hQ n).1, (hQ n).2.1, (hQ n).2.2.1, fun i =>
    ⟨((hQ n).2.2.2 i).2.2.2, ((hQ n).2.2.2 i).1, ((hQ n).2.2.2 i).2.1, ?_⟩⟩⟩
  exact FramedDeformation.TwAsm2.disc_conv hR' hF.LM (hh' (ι i)).1.1 ((hQ n).2.2.2 i).2.1.1 ((hQ n).2.2.2 i).2.2.1

end GlobalConstructionAssembly

open FramedDeformation FramedDeformation.LiftChainLocalSteps in
theorem ParahoricLifting.globalConstructionWithRows_of (hR : ∀ (l : ℕ) [Fact l.Prime], PeriodModule.StepCongruentOnDeepGroups l) : SemistableCompatibility.ParahoricLifting.T.GlobalConstructionWithRows :=
  GlobalConstructionAssembly.globalConstructionWithRows_of_parts (LocalRowStepsProof.localDataWithRows_holds hR)
    (FieldChoiceWithRows.finalFieldWithRows_of pathEx_holds (offFam_holds elemPath_holds) LinearPaths.tower_holds AutomorphicTensorProduct.TensorProductFromCohomology.fieldConstructions_unconditional) unrFd_holds
    (taylorWilesDataForChain_of_injective taylorWilesPrimesInjective_holds) SeparableRootField.eX_holds GlobalPointsWithRows.globalDataWithRows_holds LiftMonotoneNilpotent.placeChoice_holds GlobalDataFieldLemmas.integersChoice_holds CoeffFieldArithmetic.localChoice_holds CoeffFieldArithmetic.aX_holds
    CoeffFieldArithmetic.degreeChoice_holds (chainY_of tanBd_holds linPath_holds) (linkOverEll_of_tangentBound tanBd_holds) tanBd_holds pointNearStepPoints_holds locEx_holds
    goodDgp
end SemistableCompatibility

end
end
section
open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup BlockMatrix₃ GlobalLiftingData BlockLocalCondition OPt)
open NormFunctor
set_option linter.unusedVariables false

namespace SemistableCompatibility.ParahoricLifting
open NormFunctor.PwM

theorem pTwoCP_of (hG : SemistableCompatibility.ParahoricLifting.T.GlobalConstructionWithRows) (h1 : SemistableCompatibility.ParahoricLifting.T.ParahoricLiftingCore) (h2 : NormFunctor.C.LatExU) (h3 : NormFunctor.C.PsiEx) (h4 : WeightedShifting.TraceEqOfEqOffCharacterKernel)
    (h5 : ReciprocityAssembly.A.FrPre) : SemistableCompatibility.ParahoricLifting.T.PTwoCP := by
  intro l _ n₀ m ι L B a r r' R R' ν ν' 𝒞 box 𝒞A row rad A₀ Y Z E₀ Φ hP hOff hExt hExt' hRep hInv hRI hAt hReg hReg'
    hHI hHI' hTr hCut hCDR hDeR hYf hYg hZ hE₀ hE₀L hbox hrad hAinv hGram hClosA hClos0 hN hMu hk₁ hν hν' hSeed
  obtain ⟨aG, hGram⟩ := hGram
  have hl0 : 0 < ‖(l : Ql l)‖ := (NormFunctor.PwA.norm_l_lt l).2
  have hpos : 0 < n₀ * m := by omega
  have hcore : ∀ δ : ℝ, ∃ ε : ℝ, 0 < δ → 0 < ε ∧ ∀ (L₂ : Fld) [NumberField L₂] [IsCMField L₂] (E : Cf l)
      (I : ChangeOfWeight.PatchingInputRecord L₂ n₀ m l ι E) (row : Ideal Zb → SymplecticTransfer.Blocks (n₀ * m)), I.iw → SemistableCompatibility.RowInv L₂ row →
      SemistableCompatibility.ParahoricLifting.StepsR I.D I.ϖ I.c I.Ks I.yk I.ν I.ν' row →
      I.δ₁ = min δ (‖(l : Ql l)‖ ^ aG) → I.δ₀ = δ → I.ε₀ ≤ ε →
      ∃ (π : Cusp L₂ (Fin (n₀ * m))) (wt : (L₂ →+* ℂ) → Fin (n₀ * m) → ℤ), π.Wt wt ∧
        ChangeOfWeight.T.WeightMatchesHodgeTate ι L₂ (hf (n₀ * m)) I.ν wt ∧ HasLocalFixedVectors π I.J ∧ IsAttachedHalfExponent π ι (hf (n₀ * m)) I.R ∧
        ∀ (P : Ideal Zb) (hP : P.IsMaximal), (l : Zb) ∈ P →
          AutomorphicRepresentationsGL.Fixes (π.loc (PolarisedDeformation.pt L₂ P hP).v) (AutomorphicTensorProduct.Par _ (row P)) := by
    intro δ
    by_cases hδ : 0 < δ
    · obtain ⟨ε, hε, hc⟩ := h1 n₀ m l (min δ (‖(l : Ql l)‖ ^ aG)) δ (lt_min hδ (pow_pos hl0 _)) hδ
      exact ⟨ε, fun _ => ⟨hε, fun L₂ _ _ E I => hc L₂ ι E I⟩⟩
    · exact ⟨1, fun h => absurd h hδ⟩
  choose ε₀ hε₀ using hcore
  set ρ₀ : ℝ → ℝ := fun δ => if 0 < δ then min (ε₀ δ) (rad δ (ε₀ δ)) else 1 with hρ₀def
  have hρ₀ : ∀ x : ℝ, 0 < x → 0 < ρ₀ x := fun x hx => by
    simp only [hρ₀def, hx, if_true]; exact lt_min (hε₀ x hx).1 (hrad x _ hx (hε₀ x hx).1)
  obtain ⟨L', M, _, _, u, h, δ, hTwr, hFd, hDisj, hloc, hMf, hMg, hLM, hM1, hh, hu, hδ, hsp, hsp', hMu', hUnr', hk₁',
    hrest⟩ := hG l n₀ m L B a r r' R R' ν ν' 𝒞 Y Z ρ₀ row hRI hP hOff hExt hExt' hRep hInv hTr hCut hAt
      (fun j g hg => ⟨hHI j g hg, hHI' j g hg⟩) hYf hYg hZ hMu hρ₀ hk₁
  have : FiniteDimensional ℚ (kp L') := PolarisedDeformation.hu.fd_le hFd.1.le
  have : NumberField (kp L') := @NumberField.mk _ _ inferInstance inferInstance
  have hLL : Gal L' ≤ Gal L := Gal_anti (PolarisedDeformation.hu.le_of_fieldTower₂ hTwr)
  have hLk : Gal L' ≤ Gal (kp L') := Gal_anti hFd.1.le
  have hML : Gal M ≤ Gal L' := Gal_anti hLM
  have hHL : ∀ g ∈ CyclotomicTowerGroup l L', g ∈ Gal L' := fun g hg => (Subgroup.mem_inf.1 hg).1
  have hsR : Submodule.span (Ql l) ((fun g => (gen R g).val) '' CyclotomicTowerGroup l L') = ⊤ := by
    rw [← hsp]; congr 1
    exact Set.image_congr fun g hg => (hExt g (hLL (hHL g hg))).symm
  have hsR' : Submodule.span (Ql l) ((fun g => (gen R' g).val) '' CyclotomicTowerGroup l L') = ⊤ := by
    rw [← hsp']; congr 1
    exact Set.image_congr fun g hg => (hExt' g (hLL (hHL g hg))).symm
  obtain ⟨wt', π', J, S, hSA, hwt', hFO, hGH, hPure, ⟨E₃, hE₃, hSP⟩, hbdw, hJ, hOS, hDS, hΦ⟩ :=
    hSeed L' hTwr hFd hsR' hDisj hloc
  letI : IwahoriModel.Rank := ⟨n₀ * m, hpos⟩
  obtain ⟨Θ, Nθ, Mf, Kθ, cx, -, -, hZF, hKθf, hKθg, hKθc, hθK, hmove⟩ :=
    h5 l L' J S E₀ R' M 1 hFO hMu' hUnr' (by show 2 ≤ n₀ * m; omega) hMf one_pos hSA.rep
  obtain ⟨ζ, hζ, hζ1⟩ := NormFunctor.PwC.root_ne_one l (hZF.thd.pr.1.two_le)
  have hmv : ∀ i, ∃ h₁ ∈ CyclotomicTowerGroup l L', (h i)⁻¹ * h₁ ∈ Gal M ∧ Θ.θ h₁ = 1 ∧ Θ.θ (cx * h₁ * cx⁻¹) = ζ :=
    fun i => hmove 1 ζ (one_pow _) hζ (h i) (hh i)
  choose h₁ hh₁ hh₁M hθ₁ hθ₂ using hmv
  have hMK : Gal (M ⊔ Kθ) = Gal M ⊓ Gal Kθ := PolarisedDeformation.hu.gal_sup M Kθ
  obtain ⟨E₂, h', Kn, K0, c₀, hE₂, hK0, hh', hKn, hKc, hDrest⟩ := hDS δ hδ (M ⊔ Kθ) u h₁
    (by haveI := hMf; haveI := hKθf; infer_instance)
    ⟨hMg.1.trans le_sup_left, fun g hg x hx => by
      rw [hMK] at hx ⊢; exact ⟨hMg.2 g hg x hx.1, hKθg.2 g hg x hx.2⟩⟩ (hLM.trans le_sup_left)
    (fun g hg i j => by
      have hgM : g ∈ Gal M := (hMK ▸ hg : g ∈ Gal M ⊓ Gal Kθ).1
      have := hM1 g hgM (Sum.inl i) (Sum.inl j)
      rw [← hExt' g (hLL (hML hgM))]
      simpa [Matrix.toBlocks₁₁, Matrix.one_apply] using this) hh₁
  obtain ⟨c₁, hc₁⟩ := h3 h4 L' (n₀ * m) l ι hpos E₀ hE₀ (hE₀L.trans (PolarisedDeformation.hu.le_of_fieldTower₂ hTwr))
  obtain ⟨E₁, hE₁, hLat⟩ := h2 L' (n₀ * m) l ι hpos
  obtain ⟨E₅, hE₅, hroots⟩ := NormFunctor.PwA.roots_fin (r' (h ⟨0, hu⟩)).toBlocks₁₁
  obtain ⟨E₆, hE₆, hemb⟩ := NormFunctor.PwC.emb_fin l L'
  haveI := hE₁; haveI := hE₂; haveI := hE₃; haveI := hE₅; haveI := hE₆
  obtain ⟨E, D, rE, ϖ, b, c, N, N₀, dp, A, Λ, t, j, a₀, a₁, rt, ε, x₀, y₀, y₁, β, σ₀, Ks, yk, le_preimage_slice_box, hF, hL, ha,
    hAR', hAR, hOut, hW, hSt, hρ, hTW⟩ := hrest (E₁ ⊔ E₂ ⊔ E₃ ⊔ E₅ ⊔ E₆) inferInstance
  have hE : FiniteDimensional ℚ_[l] E := hW.ok.fd
  obtain ⟨rq, hrq, hrq2⟩ := NormFunctor.PwC.prime_under Θ.q₂
  obtain ⟨q, ιq, Q, hlq, hQ⟩ := hTW h' (fun n => Kn n ⊔ Kθ) {rq}
    (fun i => ⟨(hh' i).1, by
      have := mul_mem (hh₁M i) ((hMK ▸ (hh' i).2 : (h₁ i)⁻¹ * h' i ∈ Gal M ⊓ Gal Kθ).1)
      simpa [mul_assoc] using this⟩)
    (fun n => by haveI := hKn n; haveI := hKθf; infer_instance)
    (fun n g hg g' hg' => by rw [PolarisedDeformation.hu.gal_sup]; exact ⟨hKc n g hg g' hg', hKθc g hg g' hg'⟩)
  have hE6 : E₆ ≤ E := le_sup_right.trans le_preimage_slice_box
  have hE5 : E₅ ≤ E := (le_sup_right.trans le_sup_left).trans le_preimage_slice_box
  have hE3 : E₃ ≤ E := ((le_sup_right.trans le_sup_left).trans le_sup_left).trans le_preimage_slice_box
  have hE2 : E₂ ≤ E := (((le_sup_right.trans le_sup_left).trans le_sup_left).trans le_sup_left).trans le_preimage_slice_box
  have hE1 : E₁ ≤ E := (((le_sup_left.trans le_sup_left).trans le_sup_left).trans le_sup_left).trans le_preimage_slice_box
  have hblk : ∀ g ∈ Gal L', (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val ∧
      (rE g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R g).val := fun g hg =>
    ⟨(congrArg Matrix.toBlocks₁₁ (hAR' g (hLk hg))).trans (hExt' g (hLL hg)),
      (congrArg Matrix.toBlocks₁₁ (hAR g (hLk hg))).trans (hExt g (hLL hg))⟩
  have hint : ∀ g ∈ Gal L', ∀ i j, (gen R' g).val i j ∈ OE E := fun g hg i j => by
    rw [← (hblk g hg).1]; exact (D.R' g (Sum.inl i) (Sum.inl j)).2
  have hOutS : ∀ w P, TameTaylorWilesSystems.Ov w P → (GreenbergWilesCohomology.Out (kp L') D.T P ↔ w ∉ S) := fun w P hw => by
    rw [← hF]; exact (hOut P hw.1).trans (hOS w P hw)
  have hφ : ∀ n i, (Q n).φ i ∈ Gal L' := fun n i => by
    have := (hQ n).2.1.max i
    have hfr := (hQ n).2.1.frob i
    rw [hF] at hfr
    exact ((hQ n).2.2.2 i).2.1 (CharactersWithLocalConditions.frob_Dec hfr)
  have hdis : ∀ n i, δ ≤ ‖(gen R' ((Q n).φ i)).val.charpoly.discr‖ := fun n i => by
    rw [← hExt' _ (hLL (hφ n i))]; exact ((hQ n).2.2.2 i).2.2.2
  have hh0 : h ⟨0, hu⟩ ∈ Gal L' := hHL _ (hh _)
  have hreg : ∃ t₁ : Fin (n₀ * m) → OE E,
      (D.R' (h ⟨0, hu⟩)).toBlocks₁₁.charpoly = ∏ i, (Polynomial.X - Polynomial.C (t₁ i)) ∧
      ∀ i j, i ≠ j → min δ (‖(l : Ql l)‖ ^ aG) ≤ ‖((t₁ i - t₁ j : OE E) : Ql l)‖ := by
    have hm : (D.R' (h ⟨0, hu⟩)).toBlocks₁₁.map ((↑) : OE E → Ql l) = (r' (h ⟨0, hu⟩)).toBlocks₁₁ :=
      congrArg Matrix.toBlocks₁₁ (hAR' _ (hLk hh0))
    refine NormFunctor.PwA.reg_of _ (min_le_left _ _) ?_ fun x hx => hE5 (hroots x (hm ▸ hx))
    rw [hm]
    have := hW.disc ⟨0, hu⟩ 1 (one_mem _)
    rw [mul_one, Matrix.toBlocks₁₁] at this
    rw [← congrArg Matrix.toBlocks₁₁ (hAR' _ (hLk hh0))]
    simpa [Matrix.toBlocks₁₁] using this
  have hspl : ∀ n i (w : Pl L'), TameTaylorWilesSystems.Ov w ((Q n).P i) → UnitarySimilitudeShimura.SplitE E₀ w := by
    intro n i w hw
    have hP := (hQ n).2.1.max i
    have e : (UnitarySimilitudeShimura.FromSplitPrimes.pk L' ((Q n).P i) hP).v = w := IsDedekindDomain.HeightOneSpectrum.ext hw.2
    rw [← e]
    have hE₀L' : E₀ ≤ L' := hE₀L.trans (PolarisedDeformation.hu.le_of_fieldTower₂ hTwr)
    exact UnitarySimilitudeShimura.FromSplitPrimes.split_of_dec hE₀ hE₀L' hP ((((hQ n).2.2.2 i).2.1).trans (Gal_anti hE₀L'))
  have hq2 : ∀ n i (w : Pl L') (r₂ : ℕ), TameTaylorWilesSystems.Ov w ((Q n).P i) → r₂.Prime → (r₂ : 𝓞 L') ∈ Θ.q₂.asIdeal →
      (r₂ : 𝓞 L') ∉ w.asIdeal := by
    intro n i w r₂ hw hr₂ hr₂q hr₂w
    obtain ⟨-, hOv2, -⟩ := hZF.thd.pl
    have h₁ : (rq : Zb) ∈ Θ.Q₂ := (CharactersWithLocalConditions.nat_mem_under L' Θ.Q₂ rq).1 (by rw [hOv2.2]; exact hrq2)
    have h₂ : (r₂ : Zb) ∈ Θ.Q₂ := (CharactersWithLocalConditions.nat_mem_under L' Θ.Q₂ r₂).1 (by rw [hOv2.2]; exact hr₂q)
    have e : r₂ = rq := by
      by_contra ne; exact TotallyRealModularity.SmoothingRotationAverages.two_primes hOv2.1 hr₂ hrq ne h₂ h₁
    subst e
    exact ((hQ n).2.2.2 i).1 r₂ (Finset.mem_singleton_self _) hr₂
      ((CharactersWithLocalConditions.nat_mem_under L' _ r₂).1 (by rw [hw.2]; exact hr₂w))
  have hcxN := Classicality.FrobeniusConjugacy.galIff hZF.isComplexConjugation₈ L'
  have hθhom : IsHom (Gal L') Θ.θ := hZF.thd.hom.1
  have hnat : ∀ (g : G) (k : ℕ), g • (k : Zb) = k := fun g k => map_natCast (MulSemiringAction.toRingHom G Zb g) k
  have hne : ∀ (w : Pl L') (P : Ideal Zb), TameTaylorWilesSystems.Ov w P → (rq : Zb) ∉ P → w ≠ Θ.q₂ := fun w P hw hP e => by
    apply hP; rw [← CharactersWithLocalConditions.nat_mem_under L' P rq, hw.2, e]; exact hrq2
  have hthq : ∀ i, ∃ z₁ z₂ : (Ol l)ˣ, z₁ * z₂ ≠ 1 ∧ ∀ n (w : Pl L') φ, TameTaylorWilesSystems.Ov w ((Q n).P i) → Classicality.FrAt w φ →
      Θ.θ φ = z₁ ∧ Θ.θ (cx * φ * cx⁻¹) = z₂ := by
    intro i
    refine ⟨1, ζ, by simpa using hζ1, fun n w φ hw hφ => ?_⟩
    have hP := (hQ n).2.1.max i
    have hbadP : (rq : Zb) ∉ (Q n).P i := ((hQ n).2.2.2 i).1 rq (Finset.mem_singleton_self _) hrq
    have hfr := (hQ n).2.1.frob i
    rw [hF] at hfr
    have hsplit := (hQ n).2.1.split i
    rw [hF, hL] at hsplit
    have h₀ : IsFrob L' ((Q n).P i) ((Q n).φ i) := EichlerShimuraIwahori.HeckeOperatorUniformizerChange.isFrob_up hP hLk (fun g hg => (hsplit hg).1) hfr
    obtain ⟨g, hg, hmem⟩ := NormFunctor.PwD.frob_move hP hw h₀ hφ
    obtain ⟨ι', hι', e⟩ := hmem
    have e : (Q n).φ i * ι' = g⁻¹ * φ * g := e
    have hφ₀ : (Q n).φ i ∈ Gal L' := h₀.1
    set z := (h₁ (ιq i))⁻¹ * (Q n).φ i with hzdef
    have hz : z ∈ Gal L' ⊓ Gal Kθ := by
      have a1 := (hMK ▸ (hh' (ιq i)).2 : (h₁ (ιq i))⁻¹ * h' (ιq i) ∈ Gal M ⊓ Gal Kθ)
      have a2 := ((hQ n).2.2.2 i).2.2.1
      rw [PolarisedDeformation.hu.gal_sup] at a2
      have a3 := mul_mem a1 (show (h' (ιq i))⁻¹ * (Q n).φ i ∈ Gal M ⊓ Gal Kθ from ⟨a2.1, a2.2.2⟩)
      rw [show (h₁ (ιq i))⁻¹ * h' (ιq i) * ((h' (ιq i))⁻¹ * (Q n).φ i) = z by rw [hzdef]; group] at a3
      exact ⟨hML a3.1, a3.2⟩
    have hh₁L : h₁ (ιq i) ∈ Gal L' := hHL _ (hh₁ _)
    have e0 : (Q n).φ i = h₁ (ιq i) * z := by rw [hzdef]; group
    have hθ0 : Θ.θ ((Q n).φ i) = 1 := by
      rw [e0, NormFunctor.PwD.th_mul hθhom hh₁L hz.1, hθ₁, (hθK _ hz).1, one_mul]
    have hθ0c : Θ.θ (cx * (Q n).φ i * cx⁻¹) = ζ := by
      rw [e0, show cx * (h₁ (ιq i) * z) * cx⁻¹ = (cx * h₁ (ιq i) * cx⁻¹) * (cx * z * cx⁻¹) by group,
        NormFunctor.PwD.th_mul hθhom ((hcxN _).1 hh₁L) ((hcxN _).1 hz.1), hθ₂, (hθK _ hz).2, mul_one]
    have hιL : ι' ∈ Gal L' := hι'.2
    have hθι : Θ.θ ι' = 1 := hZF.thd.unr w _ (hne w _ hw hbadP) hw ι' hι'
    have hmax' : (cx • (Q n).P i).IsMaximal := WeilDeligneTheory.max_smul _ hP
    have hw' : TameTaylorWilesSystems.Ov (UnitarySimilitudeShimura.FromSplitPrimes.pk L' (cx • (Q n).P i) hmax').v (cx • (Q n).P i) := ⟨hmax', rfl⟩
    have hbad' : (rq : Zb) ∉ cx • (Q n).P i := fun h => by
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, hnat] at h; exact hbadP h
    have hθιc : Θ.θ (cx * ι' * cx⁻¹) = 1 :=
      hZF.thd.unr _ _ (hne _ _ hw' hbad') hw' _ ⟨PolarisedDeformation.hf.conj_mem_inertia_smul₁₀ hι'.1, (hcxN _).1 hιL⟩
    have eφ : φ = g * ((Q n).φ i * ι') * g⁻¹ := by rw [e]; group
    have hφι : (Q n).φ i * ι' ∈ Gal L' := mul_mem hφ₀ hιL
    constructor
    · rw [eφ, NormFunctor.PwD.th_conj hθhom hg hφι, NormFunctor.PwD.th_mul hθhom hφ₀ hιL, hθ0, hθι, one_mul]
    · rw [eφ, show cx * (g * ((Q n).φ i * ι') * g⁻¹) * cx⁻¹ =
          (cx * g * cx⁻¹) * ((cx * (Q n).φ i * cx⁻¹) * (cx * ι' * cx⁻¹)) * (cx * g * cx⁻¹)⁻¹ by group,
        NormFunctor.PwD.th_conj hθhom ((hcxN _).1 hg) (mul_mem ((hcxN _).1 hφ₀) ((hcxN _).1 hιL)),
        NormFunctor.PwD.th_mul hθhom ((hcxN _).1 hφ₀) ((hcxN _).1 hιL), hθ0c, hθιc, mul_one]
  obtain ⟨π, wt, hπW, hHT, hFix, hAtt, hFx⟩ := (hε₀ δ hδ).2 L' E
    { D := D, r := rE, R := R, R' := R', ν := ν, ν' := ν', 𝒞 := 𝒞, box := box, 𝒞A := 𝒞A, iw := True, rad := rad,
      A₀ := A₀, wt' := wt', π' := π', J := J, S := S, E₀ := E₀, q := q, Q := Q, δ₀ := δ, M := M, u := u, h := h,
      δ := δ, ϖ := ϖ, b := b, c := c, N := N, N₀ := N₀, dp := dp, A := A, Λ := Λ, t := t, j := j, a₀ := a₀,
      a₁ := a₁, rt := rt, ε := ε, x₀ := x₀, y₀ := y₀, y₁ := y₁, β := β, σ₀ := σ₀, Ks := Ks, yk := yk, K0 := K0,
      δ₁ := min δ (‖(l : Ql l)‖ ^ aG), ε₀ := ε₀ δ, one_lt := hN, Θ := Θ, Nθ := Nθ, Mf := Mf, cx := cx,
      zf := hZF,
      zq := { dec := fun n i => ((hQ n).2.2.2 i).2.1, spl := hspl, q2 := hq2, thetaFrobeniusValues := hthq },
      emb := fun σ x => hE6 (hemb σ x),
      fd := hFd, top := hW, blk := hblk, rep := PolarisedDeformation.hu.isRep_mono hLL hRep, spanR := hsR, spanR' := hsR',
      reg := hReg, reg' := hReg', inv := ⟨fun j g hg => hHI j g (hLL hg), fun j g hg => hHI' j g (hLL hg)⟩,
      cond_deRham := hCDR, crys := fun hn => absurd trivial hn, cnd := ⟨hInv, hTr, hCut⟩, cond_inv_tr_cut := hAinv, trT := hbox, deR := hDeR,
      lat := fun wt hwt => by
        obtain ⟨V', i1, i2, ρC', hWt', hL'⟩ := hLat wt hwt
        exact ⟨V', i1, i2, ρC', hWt', hL' E hE1 hE J hSA.good.lev⟩,
      closA := fun A' => by rw [hF, hL]; exact limitClosureCondition_false_congr (hClosA A' L' hTwr hFd),
      closureCondition := by rw [hF, hL]; exact limitClosureCondition_false_congr (hClos0 L' hTwr hFd),
      abs_weight_le₂ := hbdw, bdν := hν, bdν' := hν', seed := hSA, seedW := hwt', seedP := NormFunctor.PwC.seedP_mono hSP hE3,
      pure := hPure, fld := hFO, goodH := hGH, fdK0 := hK0, lev := hJ, out := hOutS, δ₀pos := hδ, radius_pos₂ := hrad,
      ds := ⟨max c₀ c₁, fun cP hcP => ⟨hc₁ cP (le_of_max_le_right hcP), by
        intro θ' hθ' dL cc A' wt V' _ _ ρC' d' W' hA hwt hWt' hLat'
        obtain ⟨s, N₁, Kf, 𝓔, Γ, hGam, h𝓔, hD⟩ := hDrest cP (le_of_max_le_left hcP) E hE2 hE hint θ' D.T q ιq
          dL cc hθ' hOutS A' wt V' ρC' d' W' hA hwt hWt' hLat'
        refine ⟨s, N₁, Kf, 𝓔, Γ, hGam, h𝓔, fun n b' Yl hb hTw => hD n b' (Q n) Yl hb ?_ ?_ hTw⟩
        · have := taylorWiles_condition_mono (hQ n).2.1; rw [hF, hL] at this; exact this
        · intro i
          have hm := ((hQ n).2.2.2 i).2.2.1
          rw [PolarisedDeformation.hu.gal_sup] at hm
          exact ⟨((hQ n).2.2.2 i).2.1, ⟨hMK ▸ ⟨hm.1, hm.2.2⟩, hm.2.1⟩, hdis n i⟩⟩⟩,
      ε₀pos := (hε₀ δ hδ).1,
      gram := NormFunctor.PwC.gram_of D.R' (hGram L' hTwr hFd hDisj) hSA.rep (fun g hg => (hblk g hg).1) (min_le_right _ _),
      exists_regular_element := ⟨h ⟨0, hu⟩, hL ▸ hh0, hreg⟩,
      ball := by
        have := hρ; simp only [hρ₀def, hδ, if_true] at this; exact this,
      lq := hlq, injφ := fun n => (hQ n).1,
      tw := fun n => ⟨(hQ n).2.1, (hQ n).2.2.1, fun i => ⟨((hQ n).2.2.2 i).2.1, hdis n i⟩⟩,
      mu := hMu', unr := hUnr', many := hk₁' } row trivial (fun g hg P => hRI g (hLL hg) P) hSt rfl rfl le_rfl
  exact ⟨L', inferInstance, π, wt, hTwr, hFd, hDisj, hAtt, hπW, hHT, hΦ wt hHT π hπW hFix hFx⟩

end SemistableCompatibility.ParahoricLifting
end
section
open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedVariables false

noncomputable section
namespace SemistableCompatibility.ParahoricLifting

theorem potentialAutomorphyLifting_of_degreeShifting (hP : SemistableCompatibility.ParahoricLifting.T.PTwoCP) (hD : SemistableCompatibility.T.IwahoriDegreeShifting) (hA : SemistableCompatibility.T.SemistableConditionsWithRows) (l3 : RegularReciprocity.St.GaloisRepExistsConjUnramified) (iwP : AutomorphyLifting.T.PotentiallyIwahoriLevel)
    (hB : ChangeOfWeight.T.BcY) (b2 : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) (b3 : DeRhamReciprocity.AvoidFieldsAndWitnesses) :
    SemistableCompatibility.Z.PotentialAutomorphyLifting := by
  intro p n₀ m _ ι K _ μ μ' R R' π' P₀ n1 fK mu rep unr aut cg span off drR reg drR' pure stb hP₀ hp Y av
  obtain ⟨lo, hi, lohi, hD'⟩ := hD (n₀ * m) n1
  obtain ⟨rad, radp, hDS⟩ := hD' p
  have : FiniteDimensional ℚ K := fK.1.fd
  obtain ⟨K₁, ext0, tw0, bf0, kp0, hT⟩ := FieldTowerExistence.tower (N := K) b3 b2 (p ^ (2 * (n₀ * m))) fK av rep
    aut.att.1 inferInstance
  have fK₁ : Fd K₁ := bf0.fd
  have : FiniteDimensional ℚ K₁ := fK₁.1.fd
  have : NumberField K₁ := ⟨⟩
  have KK : K ≤ K₁ := FramedDeformation.TowerRegularityDescent.le_of_fieldTower tw0
  have gKK : Gal K₁ ≤ Gal K := NormFunctor.ConjugateBoxCondition.gal_anti KK
  have span₁ := NormFunctor.ConjugateBoxCondition.span_of_forall_exists_eq kp0 span
  have irr₁ : Irr (Gal K₁) (gen R') := FramedDeformation.IrreducibleOfSpan.irr_of_span (S := DeRhamReciprocity.RegularElements K₁ R') (fun x hx => hx.1.1) span₁.2
  obtain ⟨π'', aut₁, -, -⟩ := hB p (n₀ * m) ι K K₁ (hf (n₀ * m)) μ' R' π' (by omega) fK fK₁ KK aut irr₁
  have deg : ∀ L' : Fld, K₁ ≤ L' → FiniteDimensional ℚ L' → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
      2 * (n₀ * m) ≤ PerfectRingCohomology.deg p L' P := fun L' h fd P hP hl =>
    (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1
      (((hT P hP hl).2 L' h fd).trans (ResidueCardinalityBound.qqDeg p L' P fd hP hl))
  obtain ⟨BR, hBR⟩ := unr
  obtain ⟨L, _, π, wt, ext1, att, wtπ, wtH, phi⟩ := ParahoricSemistableLifting.core hP hA l3 iwP BlockC.boxSLaw (Main1.algBox A.weilDeligneOfPeriodMatrix_holds) hB b2 b3 p n₀ m ι K₁ Y μ μ' R R'
    π'' P₀ hP₀ hp lo hi lohi rad radp hDS n1 fK₁ (fun z hz => KK (mu z hz)) av.fin (NormFunctor.ConjugateBoxCondition.isRep_mono gKK rep)
    ⟨BR, fun P hP o => NormFunctor.ConjugateBoxCondition.unram_mono gKK (hBR P hP o)⟩ aut₁ (fun x hx => cg x (gKK hx)) span₁
    (fun P hP hp => ⟨NormFunctor.ConjugateBoxCondition.monEq_mono gKK (off P hP hp).1, NormFunctor.ConjugateBoxCondition.generic_mono₂ fK₁.1.fd KK (off P hP hp).2⟩)
    (DeRhamWeightBounds.drW_of_le inferInstance KK drR) reg (DeRhamWeightBounds.drW_of_le inferInstance KK drR') pure stb deg
    (fun L _ _ π S aut sph offp mat => InitialPurity.seedPure n1 aut sph offp mat)
    (InitialAutomorphicPoint.seedP (NormFunctor.ConjugateBoxCondition.isRep_mono gKK aut.att.1) (DeRhamWeightBounds.drW_of_le inferInstance KK drR'))
  have ext := b3.2.1 K K₁ L Y Y ext0 ext1 le_rfl
  exact ⟨L, inferInstance, π, ext, ⟨wt, wtπ⟩, att, phi⟩

end SemistableCompatibility.ParahoricLifting
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements IsLocalRing
open ChangeOfWeight ChangeOfWeight.T

noncomputable section
namespace SemistableCompatibility.WeightChangeSwapPath

theorem swapPathChain_of_move_end_step (hM : ChangeOfWeight.T.PlainMove) (hE : ChangeOfWeight.T.PlainEnd) (hW : ChangeOfWeight.T.WStepP) : SemistableCompatibility.ParahoricLifting.T.SwapPathChain := by
  intro l _ E m q k D U ex Q Dn A' Δ Tp _ _ F r δ Ks X Sw c₀ hc a ε₀ a₀ a₁ Js Je cs ce d gs ge zs ξs ξR Swe uR
    hOs hAs hChs hGs hcs hId hSt hJun hSe hPe hOe hce hAe hNR hChR
  obtain ⟨P, hP, hPle, hPd, hPf, hPc⟩ := hGs
  have hSup : F.𝒜.𝒦.Sup P ((X 0).Vp 0) := ChangeOfWeight.GaloisPointGluing.sup_of_chi _ _ P hPc
  obtain ⟨ξ₁, z₁, e1, e2, e3, e4⟩ := hM (F.upd ((X 0).Vp 0) Js cs d gs) δ c₀ hc a ε₀ zs ξs a₀
    (((X 0).dg 0).comp (X 0).ιR) a₀ hOs hAs hChs P hP hPle hSup hPd
  have hG1 : Good F.𝒜.𝒦 ((X 0).Vp 0) (RingHom.ker z₁) δ := ⟨P, hP, e4, hPd, hPf, hPc⟩
  have hN1 : F.Near a₀ (X 0).c ξ₁ := ChangeOfWeight.GaloisPointGluing.near_mono F hcs e2
  have hS0 : ChangeOfWeight.GaloisPointGluing.DiagonalPointCondition F Dn ((X 0).Vp 0) δ (X 0).c a₀ (((X 0).dg 0).comp (X 0).ιR)
      (fun t => (((X 0).dg 0 ((X 0).bR t) : OE E) : Ql l)) :=
    ChangeOfWeight.GaloisPointGluing.diagonalPointCondition_of_reflTransGen F Dn _ δ _ a₀ _ (Sw 0) (hSt 0).2.2 (hId ξ₁ z₁ e1 hN1 e3 hG1)
      ⟨ξ₁, z₁, e1, hN1, e3, fun _ => rfl, hG1⟩
  have key : ∀ i : Fin (Ks + 1), ChangeOfWeight.GaloisPointGluing.DiagonalPointCondition F Dn ((X i).Vp 0) δ (X i).c a₀ (((X i).dg 0).comp (X i).ιR)
      (fun t => (((X i).dg 0 ((X i).bR t) : OE E) : Ql l)) := by
    intro i
    induction i using Fin.induction with
    | zero => exact hS0
    | succ s ih =>
      obtain ⟨j1, j2, j3, j4⟩ := hJun s
      have h1 := ChangeOfWeight.GaloisPointGluing.diagonalPointCondition_weight_change hW ex Q Dn F r δ (X s.castSucc) c₀ hc a ε₀ a₀ (hSt _).1 (hSt _).2.1 ih
      rw [j1, j2] at h1
      obtain ⟨ξ, z, g1, g2, g3, g4, g5⟩ :=
        ChangeOfWeight.GaloisPointGluing.diagonalPointCondition_of_reflTransGen F Dn _ δ _ a₀ _ (Sw s.succ) (hSt s.succ).2.2 j4 h1
      exact ⟨ξ, z, g1, ChangeOfWeight.GaloisPointGluing.near_mono F j3 g2, g3, g4, g5⟩
  have hL := ChangeOfWeight.GaloisPointGluing.diagonalPointCondition_weight_change hW ex Q Dn F r δ (X (Fin.last Ks)) c₀ hc a ε₀ a₀
    (hSt _).1 (hSt _).2.1 (key _)
  obtain ⟨ξ, z, g1, g2, g3, g4, g5⟩ := ChangeOfWeight.GaloisPointGluing.diagonalPointCondition_of_reflTransGen F Dn _ δ _ a₀ _ Swe hSe hPe hL
  obtain ⟨P', hP', hP'le, hP'd, -, hP'c⟩ := g5
  have hSupP : F.𝒜.𝒦.Sup P' ((X (Fin.last Ks)).Vp 1) := ChangeOfWeight.GaloisPointGluing.sup_of_chi _ _ P' hP'c
  have hSupz : F.𝒜.𝒦.Sup (RingHom.ker z) ((X (Fin.last Ks)).Vp 1) := ChangeOfWeight.GaloisPointGluing.sup_mono _ _ hP'le hSupP
  have hAt := hAe ξ z g1 (ChangeOfWeight.GaloisPointGluing.near_mono F hce g2) g3 g4 hSupz
  have hCh : Chain F.ϖ ce F.N Je d (F.jΛ.comp (F.xΛ.comp F.Z.f)) (ξ.comp F.Z.f, a₀) (ξR.comp F.Z.f, a₁) := by
    rw [g1]
    exact hChR
  obtain ⟨zR, k1, k2⟩ := hE (F.upd ((X (Fin.last Ks)).Vp 1) Je ce d ge) δ c₀ hc a ε₀ z ξ a₀ ξR a₁ hOe hAt hNR
    hCh P' hP' hP'le hSupP hP'd
  exact ⟨P', hP', zR, hSupP, fun hg => hAt.gne (RingHom.mem_ker.1 (hP'le hg)), k2, k1⟩

end SemistableCompatibility.WeightChangeSwapPath

namespace SemistableCompatibility.ParahoricLifting

theorem swapPathChain_holds : SemistableCompatibility.ParahoricLifting.T.SwapPathChain :=
  SemistableCompatibility.WeightChangeSwapPath.swapPathChain_of_move_end_step ChangeOfWeight.plainMove_holds ChangeOfWeight.plainEnd_holds (ChangeOfWeight.wStepPHolds ChangeOfWeight.concreteWeightStep_holds)

end SemistableCompatibility.ParahoricLifting

end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField
open IwahoriModel (Rank)
open FramedDeformation (GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.PlaceUnderConjugatePrime

theorem ov_inv_smul_of_ind {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] (j : Qb →+* Ql l) {Q : Ideal Zb} (hQ : Q.IsMaximal)
    {g : G} (w : AdelicSymplecticBasics.Pl L) (hi : PadicHodge.Ind j Q)
    (hpl : ∀ x : 𝓞 L, x ∈ w.asIdeal ↔ ‖j (g ((x : L) : Qb))‖ < 1) : TameTaylorWilesSystems.Ov w (g⁻¹ • Q) := by
  refine ⟨Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb g⁻¹), ?_⟩
  ext x
  rw [Ideal.under, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, hi, hpl]
  rfl

theorem stDExR : SemistableCompatibility.ParahoricLifting.T.StDExR := by
  intro L _ _ n₀ mC l _ ι E I row rw hinv hrw hst
  obtain ⟨e, w, hew⟩ := FramedDeformation.DecompositionGroupConjugation.ram_ex I.top.unif
  obtain ⟨P₀, hP₀⟩ := FramedDeformation.StandardBaseSteps.over_T I.D I.top.ok
  obtain ⟨c', W, _, Pw, jw, H, C, S, cw, hcF, hcL, hw, hrow, hu, hreal, norms_le_uniformBound, ⟨d, a, hda, hdvd, hrdy⟩, hwts, -⟩ :=
    hst
  obtain ⟨w₀, -, -⟩ := hu P₀ true hP₀
  let wc : I.D.T → Bool → W := fun P s => if h : ∃ w, Pw w = (P, s) then h.choose else w₀
  have hwc : ∀ P s, (l : Zb) ∈ P.1 → Pw (wc P s) = (P, s) := by
    intro P s hl
    have h : ∃ w, Pw w = (P, s) := (hu P s hl).exists
    simp only [wc, dif_pos h]; exact h.choose_spec
  let j₀ : I.D.T → Bool → Qb →+* Ql l := fun P s =>
    if s then jw (wc P s) else (jw (wc P s)).comp (cw : Qb →+* Qb)
  refine ⟨e, j₀, ⟨w, hew⟩, ?_, ?_⟩
  · intro P s hl
    have h1 := (hw (wc P s)).2.1
    rw [hwc P s hl] at h1
    cases s
    · simp only [Bool.false_eq_true, if_false] at h1
      exact PadicHodge.Ind.smul h1
    · exact h1
  · intro r b hstd hj
    let _ := I.rk
    have hok := hstd.ok
    have hLL : I.D.L = L := I.top.hL
    let wv : b.Pd.V → W := fun v => wc (b.eV v).1.1 (b.eV v).2
    have hPw : ∀ v, Pw (wv v) = ((b.eV v).1.1, (b.eV v).2) := fun v => hwc _ _ (b.eV v).1.2
    have hcw1 : ∀ g ∈ Gal L, cw * g * cw⁻¹ ∈ Gal L := fun g hg => by
      rw [← hLL] at hg ⊢; exact FramedDeformation.StandardBaseSteps.conj_mem_gal_of_cm₂ I.top.ok.cm hcF hg
    have hcw2 : ∀ g ∈ Gal L, cw⁻¹ * g * cw ∈ Gal L := fun g hg => by
      rw [← hLL] at hg ⊢; simpa using FramedDeformation.StandardBaseSteps.conj_mem_gal_of_cm₂ I.top.ok.cm (inv_mem hcF) hg
    have hjv : ∀ v, b.Pd.j v = if (b.eV v).2 then jw (wv v) else (jw (wv v)).comp (cw : Qb →+* Qb) :=
      fun v => hj v
    have hPP : ∀ v, b.Pd.P v = ((b.eV v).1.1 : Ideal Zb) := fun v => by rw [b.Gl.hP v, (hok.pl.eV v).1]
    have hH : ∀ v, b.Pd.H v = PadicHodge.localGaloisComap (jw (wv v)) I.D.L
        (if (Pw (wv v)).2 then (Pw (wv v)).1.1 else cw • (Pw (wv v)).1.1) := by
      intro v
      rw [hPw v]
      show PadicHodge.localGaloisComap (b.Pd.j v) b.Pd.k (b.Pd.P v) = _
      rw [hjv v, b.Gl.hk, hPP v, hLL]
      cases (b.eV v).2
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact FramedDeformation.DecompositionGroupConjugation.localSubgroup_comp _ _ _ _ hcw1 hcw2
      · simp only [↓reduceIte]
    have hcx : cw * b.cx ∈ Gal L := by
      have h := I.top.ok.cm.two cw hcF b.cx hok.pl.cx.2.1 hcL hok.pl.cx.2.2.1
      rwa [hLL] at h
    have hjj : ∀ v (νx : LocalLiftingRing.HodgeTateWeightFamily l), (∀ (j : Qb →+* Ql l) (g : G), g ∈ Gal L → νx (j.comp (g : Qb →+* Qb)) = νx j) →
        ∀ δ : PadicHodge.Γ l, νx ((δ : Ql l →+* Ql l).comp (b.Gl.jj v)) = νx ((δ : Ql l →+* Ql l).comp (jw (wv v))) := by
      intro v νx hν δ
      have e1 : ∀ x, b.Gl.jj v x = if (b.eV v).2 then jw (wv v) x else jw (wv v) (cw (b.cx x)) := by
        intro x; rw [b.Gl.hj v x, (hok.pl.eV v).2, hjv v]; cases (b.eV v).2 <;> rfl
      cases hs : (b.eV v).2
      · have : (δ : Ql l →+* Ql l).comp (b.Gl.jj v) =
            ((δ : Ql l →+* Ql l).comp (jw (wv v))).comp ((cw * b.cx : G) : Qb →+* Qb) := by
          ext x; simp [e1, hs, AlgEquiv.mul_apply]
        rw [this, hν _ _ hcx]
      · congr 1; ext x; simp [e1, hs]
    have hmem : ∀ v, ∀ γ ∈ b.Pd.H v, γ ∈ H (wv v) ⊓ PadicHodge.localGaloisComap (jw (wv v)) I.D.L
        (if (Pw (wv v)).2 then (Pw (wv v)).1.1 else cw • (Pw (wv v)).1.1) := fun v γ hγ => by
      rw [hH v] at hγ; exact ⟨(hw (wv v)).2.2.1 hγ, hγ⟩
    refine ⟨{ c' := c'
              d := d
              a := a
              Hv := fun v => H (wv v)
              C := fun v => C (wv v)
              S := fun v => S (wv v)
              β := fun v => (hreal (wv v)).choose },
      { two := hstd.two
        pos := (hw w₀).2.2.2.pos
        iw := ?_
        ram := hstd.ram
        x₀ := hok.ga.xα.2.2
        plc := fun v => ⟨(hw (wv v)).2.2.2, by rw [hH v]; exact (hw (wv v)).2.2.1⟩
        rdy := fun k v => ⟨⟨H (wv v), c', by rw [hH v]; exact (hw (wv v)).2.2.1, (hw (wv v)).2.2.2.ok k⟩,
          by rw [hH v]; exact hrdy (wv v) k, hok.pl.unif v⟩
        dep := ⟨FramedDeformation.StandardBaseSteps.dep_le hda, hdvd⟩
        real := ?_
        wts := ?_
        eV := hok.pl.eV }, ?_⟩
    · by_cases h : I.iw
      · exact Or.inl h
      · exact Or.inr (I.crys h).2
    · intro v k ε γ hγ
      have h := (hreal (wv v)).choose_spec k ε γ (hmem v γ hγ)
      have hε : (if ε = 0 then (0 : ℕ) else 1) = ε.val := by fin_cases ε <;> rfl
      rw [hε] at h
      have key : (b.Pd.ρ v (PadicHodge.res (b.Pd.j v) γ)).map (if ε = 0 then I.yk k.castSucc else I.yk k.succ) =
          (if (Pw (wv v)).2 then
            ((I.D.ρ (Sum.inl (Pw (wv v)).1) (PadicHodge.res (jw (wv v)) γ)).map (if ε = 0 then I.yk k.castSucc else I.yk k.succ)).toBlocks₁₁
          else ((I.D.ρ (Sum.inl (Pw (wv v)).1) (cw⁻¹ * PadicHodge.res (jw (wv v)) γ * cw)).map
            (if ε = 0 then I.yk k.castSucc else I.yk k.succ)).toBlocks₂₂) := by
        rw [b.Gl.hρ v, (hok.pl.eV v).1, (hok.pl.eV v).2, hjv v, hPw v]
        cases (b.eV v).2
        · simp only [Bool.false_eq_true, ↓reduceIte, PadicHodge.res_comp]; rfl
        · simp only [↓reduceIte]; rfl
      rw [key]
      exact h
    · intro v δ
      rw [hjj v _ I.inv.2 δ, hjj v _ I.inv.1 δ]
      exact hwts (wv v) δ
    · intro v
      show SemistableCompatibility.RowAt (rw (b.W.pa (b.Cp.pv v))) (S (wv v))
      have hrv := hrow (wv v)
      have hiv := (hw (wv v)).2.1
      have hmx : ((Pw (wv v)).1.1).IsMaximal := I.top.ok.reps.1 _ (Pw (wv v)).1.2
      rw [hPw v] at hrv hiv hmx
      have hpl := b.Gl.pl v
      have e1 : ∀ x, b.Gl.jj v x = if (b.eV v).2 then jw (wv v) x else jw (wv v) (cw (b.cx x)) := by
        intro x; rw [b.Gl.hj v x, (hok.pl.eV v).2, hjv v]; cases (b.eV v).2 <;> rfl
      simp only [e1] at hpl
      cases hs : (b.eV v).2
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hrv hiv hpl
        have hov := SemistableCompatibility.PlaceUnderConjugatePrime.ov_inv_smul_of_ind (g := cw * b.cx) (jw (wv v))
          (Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb cw)) _ hiv
          (fun x => by rw [hpl x]; rfl)
        rw [hrw _ _ hov, hinv _ (inv_mem hcx)]
        exact hrv
      · simp only [hs, ↓reduceIte] at hrv hiv hpl
        have hov := SemistableCompatibility.PlaceUnderConjugatePrime.ov_inv_smul_of_ind (g := 1) (jw (wv v)) hmx _ hiv (fun x => by rw [hpl x]; rfl)
        rw [hrw _ _ hov, inv_one, one_smul]
        exact hrv

end SemistableCompatibility.PlaceUnderConjugatePrime
end
end
section

open ChangeOfWeight ChangeOfWeight.T

namespace SemistableCompatibility.ParahoricLifting

theorem stDExR : SemistableCompatibility.ParahoricLifting.T.StDExR := SemistableCompatibility.PlaceUnderConjugatePrime.stDExR

theorem readyR_of : WeightDescent₂.T.SmallEx → PreEx → SemistableCompatibility.ParahoricLifting.T.StDExR → BaseEx → NeedAOf → NeedHOf → NeedGOf → NeedEOf →
    SemistableCompatibility.ParahoricLifting.T.ReadyR :=
  SemistableCompatibility.RowHypothesesVerification.readyR_of

theorem rowU_holds : SemistableCompatibility.ParahoricLifting.T.RowOrderedGenericUValues := SemistableCompatibility.RowSwapEigenvalues.rowOrderedGenericUValues_holds

end SemistableCompatibility.ParahoricLifting

end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField
open IwahoriModel (Rank)
open FramedDeformation.GlobalPatchedRing ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.ParahoricLifting

theorem swapsPreserveGood_of (h1 : ChangeOfWeight.T.AdjacentSwapsPreserveGood) (h3 : ChangeOfWeight.T.HeckeOperatorMonomial₂) (h4 : ChangeOfWeight.T.HeckeGenerationHypothesis) : SemistableCompatibility.ParahoricLifting.T.SwapsPreserveGood := by
  intro _ l _ E L _ _ q D Q J S r Λp b x hN lam a
  exact ChangeOfWeight.WeightStepBaseData.swOk_standardModule h1 h3 h4 b x hN lam a (ReciprocityAssembly.ClassicalWeightFiniteness.finite_at_classical_weight hN lam a)

theorem parahoric_atU_of_fixGalOf (hF : ChangeOfWeight.T.FixGalOf) : SemistableCompatibility.ParahoricLifting.T.EndpointsAtIwahoriLevel := by
  intro _ l _ E L _ _ q D Q J S r Λp b x hN hiw R k hk hR e c' ξ z hc hξ hn hl hE hs
  exact SemistableCompatibility.IwahoriEndpointEigenvalues.atAnyO hF b x hN hiw R k hk hR e c' ξ z hc hξ hn hl hE hs

theorem parahoricLiftingCore_of (hR : T.ReadyR) (h₀ : ChangeOfWeight.WeightChangeSteps.T.TauGal) (hW : ChangeOfWeight.WeightChangeSteps.T.WeightsAndDirectionsExist) (hRO : ChangeOfWeight.WeightChangeSteps.T.RingOf)
    (hRsO : ChangeOfWeight.WeightChangeSteps.T.RingsOf) (hSt : ChangeOfWeight.WeightChangeSteps.T.StepEx) (hGal : ChangeOfWeight.T.GalOfB) (hLoc : ChangeOfWeight.T.LocOfB)
    (hSeed : ChangeOfWeight.T.SeedOfB) (hRowOrderedGenericUValues : T.RowOrderedGenericUValues) (hSwE : T.SwapsPreserveGood) (hAtU : T.EndpointsAtIwahoriLevel) (hEnd : T.EndAtP) (hP2 : T.SwapPathChain)
    (hSd : ChangeOfWeight.T.SeedGood) (hEY : ChangeOfWeight.T.WeightChangeEndpoint) (h1 : ChangeOfWeight.T.OneDegF) (h2 : ChangeOfWeight.T.OneGlue) (h3 : ChangeOfWeight.T.OneGood)
    (h4 : ChangeOfWeight.T.ClFib) (t1 : NormFunctor.TorsionSystemsToEigenclasses) (t2 : NormFunctor.C.IrreducibleEigenclassIsCuspidal) (t3 : AutomorphicCohomology.A2o) (t4 : NormFunctor.GalAe) : T.ParahoricLiftingCore := by
  intro n₀ mC l _ δ₁ δ₀ p₁ p₀
  obtain ⟨ε₁, hε, H⟩ := hR n₀ mC l δ₁ δ₀ p₁ p₀
  refine ⟨ε₁, hε, fun L _ _ ι E I row hiw hInv hSteps e₁ e₀ le => ?_⟩
  have hrw := SemistableCompatibility.RowParahoricFixedVectors.rwOf_blocksAtPlace L row hInv
  have hY0 := H L ι E I row (SemistableCompatibility.RowParahoricFixedVectors.blocksAtPlace L row) hInv hrw hSteps e₁ e₀ le
  obtain ⟨Y, hY, hRT⟩ := hY0
  let _ := I.rk
  have hRi := SemistableCompatibility.CoefficientRingExistence.ringExL h₀ hW hRO hRsO I Y.r Y.b Y.e _ Y.b.cx Y.hc I.ε₀ Y.T hY.need.A hY.ring
  obtain ⟨R, hRg, ha, k', l₀, hk', hRD⟩ := hRi
  have hS := hSt Y.b Y.x hY.need R hRg
  obtain ⟨s, hs, hst, hIn⟩ := hS
  obtain rfl : R = fun k => (s k).R := funext fun k => (hs k).symm
  have hO : ChangeOfWeight.WeightChangeData.StepOutputsValid Y.b Y.x s := ⟨hRg, ha, hst⟩
  have hRU := hRowOrderedGenericUValues I Y (SemistableCompatibility.RowParahoricFixedVectors.blocksAtPlace L row) hY hRT k' l₀ (s (Fin.last _)).R hk' hRD
  obtain ⟨uR, hpath, hgen, hUE⟩ := hRU
  have hE := hEnd I Y.b (SemistableCompatibility.RowParahoricFixedVectors.blocksAtPlace L row) hiw hY.std.ok ((s (Fin.last _)).R.lam 1) ((s (Fin.last _)).R.av 1)
    hRg.w₁
  obtain ⟨ge, hge, hEI⟩ := hE
  have hSe := hSeed I Y s hY hO
  obtain ⟨gs, hgs⟩ := hSe
  have hG := hGal I Y s hY hO gs ge
  obtain ⟨hvalidZero, hvalidOne, hCh0, hNr, hCh1, hη, hξR⟩ := hG
  have hT := hIn 1 (fun z _ _ => by rw [map_one]; exact one_ne_zero)
  obtain ⟨hStep, hJun, hc0, hce, -⟩ := hT
  have hL := hLoc I Y s hY hO
  obtain ⟨hSw, hId0, hIdJ⟩ := hL
  obtain ⟨Φ, 𝔫, Ii, a', l₀', dS, hPhi, hCM, hn, hdim, hδ, hl₀, hOcc⟩ := hgs
  obtain ⟨wt, V', _, _, ρE, dE, WE, aL, aC, Hs, Tc, hGJ, hFD, hLat, hSysL, hSysC, hSph, hWt, hHT, hJac, hIw, hOcE,
    hFr⟩ := hEI
  have hSd' := hSd h1 h2 h3 h4 _ _ _ _ _ _ _ _ Φ 𝔫 Ii a' l₀' dS hvalidZero hPhi hCM hn hdim hδ hl₀ hOcc
  obtain ⟨zs, hAts, hGood⟩ := hSd'
  have hA := hAtU Y.b Y.x hY.need hiw (s (Fin.last _)).R _ (Nat.lt_succ_iff.1 (Fin.last _).2) (hRg.ok (Fin.last _))
  have hAtE := fun ξ z hξ hn' hl hu hsup => SemistableCompatibility.CoefficientRingExistence.at_ge (s (Fin.last _)).R hA ge uR hUE
    (fun z hz hu => hge z hz (by
      have e : (fun t => z (Y.b.𝒜.𝔇.utT l t)) = uR := funext hu
      rw [e]; exact hgen)) ξ z hξ hn' hl hu hsup
  have hPP := hP2 (fun _ => 1) I.Q Y.b.GaloisSubsetSequence (PlainSetting Y.b Y.x) Y.r Y.x.δ Y.x.Kn (ChangeOfWeight.WeightChangeData.stX Y.b Y.x s)
    (fun k => Y.b.Pd.IsAdjacentSwap ((s k).R.lam 0).1) Y.x.c₀ Y.x.hc Y.b.aG Y.x.ε₀ Y.x.p₀ I.a₁ I.D.J I.D.J Y.x.c Y.x.cm Y.x.dF
    gs ge zs Y.b.ξs Y.b.ξR (Y.b.Pd.IsAdjacentSwap ((s (Fin.last _)).R.lam 1).1) uR hvalidZero hAts hCh0 hGood hc0 hId0
    (fun k => ⟨(hStep k).1, (hStep k).2, hSw k⟩) (fun k => ⟨(hJun k).1, (hJun k).2.1, (hJun k).2.2, hIdJ k⟩)
    (hSwE Y.b Y.x hY.need _ _) hpath hvalidOne hce hAtE hNr hCh1
  obtain ⟨P, hPp, zR, hSup, hge', hPz, hLk⟩ := hPP
  have hF := hEY t1 t2 t3 t4 Y.b.GaloisSubsetSequence (PlainSetting Y.b Y.x) ((ChangeOfWeight.WeightChangeData.stX Y.b Y.x s (Fin.last _)).Vp 1) ge P zR Y.b.ξR L ι I.R I.ν
    (parahoricLevelOver l I.J (SemistableCompatibility.RowParahoricFixedVectors.blocksAtPlace L row)) I.S wt I.E₀ Y.b.L₁ Y.b.cP dE V' ρE WE aL aC Hs Tc
    (Nat.zero_lt_of_lt I.one_lt) hGJ hFD hLat hSysL hSysC hSph hWt hHT hY.std.ok.lv.psi I.rep I.spanR hSup hge' hPz hLk
    hη hξR (hJac P hPp hSup hge') hIw hOcE hFr
  obtain ⟨π, wt₁, hWt1, hHT1, hFix, hAtt⟩ := hF
  exact ⟨π, wt₁, hWt1, hHT1, SemistableCompatibility.RowParahoricFixedVectors.fixJ_of_fixJ_parahoricLevelOver I _ hiw π hFix, hAtt, SemistableCompatibility.RowParahoricFixedVectors.par_of I.J row _ hrw π hFix⟩

end SemistableCompatibility.ParahoricLifting
end
end
section

namespace SemistableCompatibility.ParahoricLifting
open ChangeOfWeight
theorem pTwoCP (sm : WeightDescent₂.T.SmallEx) (pre : ChangeOfWeight.T.PreEx) (base : ChangeOfWeight.T.BaseEx) (nA : ChangeOfWeight.T.NeedAOf) (nH : ChangeOfWeight.T.NeedHOf)
    (nG : ChangeOfWeight.T.NeedGOf) (nE : ChangeOfWeight.T.NeedEOf) (tau : WeightChangeSteps.T.TauGal) (wts : WeightChangeSteps.T.WeightsAndDirectionsExist) (ro : WeightChangeSteps.T.RingOf) (rso : WeightChangeSteps.T.RingsOf)
    (st : WeightChangeSteps.T.StepEx) (gal : ChangeOfWeight.T.GalOfB) (loc : ChangeOfWeight.T.LocOfB) (seed : ChangeOfWeight.T.SeedOfB) (sw : ChangeOfWeight.T.AdjacentSwapsPreserveGood) (um : ChangeOfWeight.T.HeckeOperatorMonomial₂)
    (hg : ChangeOfWeight.T.HeckeGenerationHypothesis) (conditionAtPlace : T.EndpointsAtIwahoriLevel) (fin : T.EndAtP) (sg : ChangeOfWeight.T.SeedGood) (ey : ChangeOfWeight.T.WeightChangeEndpoint) (o1 : ChangeOfWeight.T.OneDegF)
    (o2 : ChangeOfWeight.T.OneGlue) (o3 : ChangeOfWeight.T.OneGood) (cf : ChangeOfWeight.T.ClFib) (t1 : NormFunctor.TorsionSystemsToEigenclasses) (t2 : NormFunctor.C.IrreducibleEigenclassIsCuspidal) (t3 : AutomorphicCohomology.A2o)
    (t4 : NormFunctor.GalAe) (rdy : ∀ (l : ℕ) [Fact l.Prime], PeriodModule.StepCongruentOnDeepGroups l) (lat : NormFunctor.C.LatExU) (psi : NormFunctor.C.PsiEx) (dv : WeightedShifting.TraceEqOfEqOffCharacterKernel)
    (fr : ReciprocityAssembly.A.FrPre) : T.PTwoCP :=
  pTwoCP_of (globalConstructionWithRows_of rdy)
    (parahoricLiftingCore_of (readyR_of sm pre stDExR base nA nH nG nE) tau wts ro rso st gal loc seed rowU_holds (swapsPreserveGood_of sw um hg) conditionAtPlace fin
      swapPathChain_holds sg ey o1 o2 o3 cf t1 t2 t3 t4) lat psi dv fr
theorem potentialAutomorphyLifting_of_iwahoriLevel (hP : T.PTwoCP) (hD : SemistableCompatibility.T.IwahoriDegreeShifting) (l3 : RegularReciprocity.St.GaloisRepExistsConjUnramified) (iwP : AutomorphyLifting.T.PotentiallyIwahoriLevel) (hB : ChangeOfWeight.T.BcY)
    (b2 : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) (b3 : DeRhamReciprocity.AvoidFieldsAndWitnesses) : SemistableCompatibility.Z.PotentialAutomorphyLifting := potentialAutomorphyLifting_of_degreeShifting hP hD semistableConditionsWithRows_holds l3 iwP hB b2 b3
end SemistableCompatibility.ParahoricLifting
end
section

namespace SemistableCompatibility.ParahoricLifting
open ChangeOfWeight ReciprocityAssembly
theorem pTwoCP_holds : T.PTwoCP :=
  pTwoCP WeightDescent₂.smallExHolds preliminary_existence_holds (PatchingBaseLevels.baseEx_of_concretePatchedFunctorExists a2all.2.2.2.1) weight_chain_input_holds
    (weight_chain_input_of_weightDescent WeightDescent₂.smallExHolds WeightDescent₂.finOfHolds WeightDescent₂.T.weight_descent_property_holds) needGOf
    (weight_chain_input_of_generic_point WeightDescent₂.smallExHolds WeightDescent₂.finOfHolds nearOf_holds testElementsNearPointHolds_holds galoisInputAtGenericPoint_holds)
    (WeightChangeSteps.T.tauGal_of placeLocalFacts_holds) WeightChangeSteps.weightsAndDirectionsExist_of₂ WeightChangeSteps.ringOf_holds (WeightChangeSteps.ringsOf_of RefinedLimit.identP) stepEx galois_data_of_base (locOfB_of locInY)
    seedOfB localDatum_statement_holds heckeOperatorMonomial_holds hGenHolds ParahoricEndWeight.atU ParahoricEndWeight.endAtP KillingAfterLocalization.seedGoodHolds ChangeOfWeight.T.weightChange_end_holds oneDegFHolds
    oneGlueHolds (oneGoodHolds eulHolds) classicalFibre_holds IntegralDuality.topC_holds NormFunctor.C.endG_holds₂ AutomorphicCohomology.a2o_holds (NormFunctor.C.galAeM galM_false)
    (fun l _ => PeriodModule.rdyEx l) NormFunctor.C.lattice_over_common_field_exists NormFunctor.C.psiExM WeightedShifting.traceEqOfEqOffCharacterKernel_holds a2all.2.2.1
theorem potentialAutomorphyLifting_holds : SemistableCompatibility.Z.PotentialAutomorphyLifting :=
  potentialAutomorphyLifting_of_iwahoriLevel pTwoCP_holds iwahoriDegreeShifting_holds galoisRepExistsConjUnramified_holds DeRhamReciprocity.iwPot (ChangeOfWeight.nonPolarized_baseChange_of_galoisReps galM_false) DeRhamReciprocity.frattini_avoidFieldKeepsJointImage_holds DeRhamReciprocity.avoidFieldsAndWitnesses_holds
end SemistableCompatibility.ParahoricLifting
end
