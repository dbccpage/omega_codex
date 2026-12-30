import Gln.Reciprocity.RegularWeight.Statements.WeightChange.InitialPoint
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.BaseAndSteps
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.WeightCorrespondence
import Gln.Reciprocity.RegularWeight.Families.WeightChange.StepData
import Gln.Reciprocity.RegularWeight.Families.InitialPoint.CompleteLocalRings
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.UltraproductPowers
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.StandardReduction
import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.LatticeFiniteness
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Gln.Reciprocity.RegularWeight.Families.Patching.UltraproductAnnihilation
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.DepthAssociatedPrimes
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.ClassicalAccumulation
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.PowerSeriesQuotients
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.KernelOperators.OccurrenceSideConditions
import Gln.Reciprocity.RegularWeight.Families.InitialPoint.Occurrence
import Gln.Reciprocity.RegularWeight.Families.InitialPoint.LimitsOfSystems
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.ProductLevels
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Main
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.FrobeniusFlagConjugation
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.RefinedBlockLimits
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.RamifiedExtension
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.BlockCompoundMatrix
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.HodgeTateOperations
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.LocalLimitInvariance
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.LimitConjugation
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.ConjugateDecompositionGroups
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.ExtensionContainingConjugates
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.ConjugationConditions
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.LocalDataOverP
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.TransportAtPlace
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.StableEigenlines
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.PeriodMatrixLaws
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctors.AnnihilatorVanishing
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.ResidueFieldCardinality
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.RefinedEigenvalues
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AutomorphicDatumExistence
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.RootGaps
import Gln.Reciprocity.RegularWeight.Families.InitialPoint.IntegralHeckeOperators
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.PatchedAnnihilator
import Gln.Reciprocity.RegularWeight.Families.WeightChange.LocalDatum
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.NonvanishingNearDiagonal
import Gln.Reciprocity.RegularWeight.Families.InitialPoint.GenericLattice
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.ChainComplexComparison
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe CyclotomicTowerGroup)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps ChangeOfWeight.WeightChangeData

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.InitialPointExistence
theorem seedOfB_of (hC : T.SeedCore) (hW : ChangeOfWeight.T.WtSeed) : ChangeOfWeight.T.SeedOfB := by
  intro L _ _ n₀ mC l _ ι E I Y s hY hs
  letI := I.rk
  have ok := hY.std.ok
  have hy : Y.b.ξs.comp Y.b.Z.f = I.y₀ := ok.ga.xs.2.2.2
  have hB : InitialPointHypotheses Y.b Y.x ι I.R' I.π' I.wt' I.E₀ I.K0 (I.rad I.δ₀) ((s 0).R.lam 0) :=
    { need := hY.need, okL := ok.lv, okA := ok.lo, okP := ok.pl, okH := ok.hk, two := I.one_lt,
      hD := ⟨I.top.hL, I.top.hF, I.top.polarization_condition⟩, blk := fun g hg => (I.blk g hg).1, span := I.spanR', seed := I.seed,
      lev := fun w hw => by
        rw [I.lev w hw]; unfold WeightedShifting.iwahoriOrHyperspecialLevel₂; split_ifs
        · exact le_rfl
        · exact (Subgroup.closure_le _).2 fun g hg => hg.1
      seedP := I.seedP,
      wt := hW Y.b ι I.ϖ _ I.ν' I.wt' I.π' ok.pl hs.rings.w₀ I.seed.wt I.seedW,
      bd := (hs.rings.ok 0).bd 0, sZ := ok.ga.sZ, xs := ⟨ok.ga.xs.1, ok.ga.xs.2.2.1⟩,
      pts := fun v g hg => by rw [hy]; exact (I.top.pts v g hg).2.1
      near := near_mono I.top.cN hY.ends.near.nearS
      tan := by rw [hy]; exact I.top.tan₀
      dl := ⟨rfl, I.lq⟩
      el := by
        obtain ⟨gd, gs, hp, -, i, hi⟩ := hY.std.pre
        exact ⟨i, by rw [hi]; exact ⟨hp.hs.1, hp.hs.2, (hp.fix gs (by simp)).2⟩⟩
      galoisCondition := hY.ends.galoisCondition }
  exact ⟨1, hC Y.b Y.x ι I.R' I.π' I.wt' I.E₀ I.K0 (I.rad I.δ₀) _ ((s 0).R.av 0) hB⟩
end ChangeOfWeight.InitialPointExistence
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.InitialPointModules
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp)

theorem standardModule_finite_and_smul_eq (hA : RingAndLocalBaseConditions b x) (lam : Dom b) (a : Fin r → ℕ)
    (hbij : Function.Bijective ((Ideal.Quotient.mk (Iμ b x a true)).comp (b.sA : b.kS.A.R →+* b.A.R))) :
    Module.Finite b.A.R (b.Vμ (lam, a, true)).X ∧
    (∀ z : b.A.R, ∃ s : b.kS.A.R, ∀ v : (b.Vμ (lam, a, true)).X, (z - b.sA s) • v = 0) ∧
    (letI := (b.sA : b.kS.A.R →+* b.A.R).toAlgebra; Module.Flat b.kS.A.R (KillingAfterLocalization.RestrictedScalarsCarrier b.kS.A.R (b.Vμ (lam, a, true)))) ∧
    ∀ i, (b.Vμ (lam, a, true)).F i = maximalIdeal b.A.R ^ i • ⊤ := by
  letI := b.lO
  letI : Fintype b.LocalRingAtRank.Emb := b.LocalRingAtRank.ft
  have hstd := hA.std (lam, a, true)
  obtain ⟨n, ⟨bas⟩⟩ := (stdExHolds E b.O' b.LocalRingAtRank b.s b.ϖ' b.hL lam.1 lam.2).1 Finset.univ
  obtain ⟨hfin, hsurj, hflat⟩ := KillingAfterLocalization.stdPhiHolds E b.O' b.LocalRingAtRank b.s b.ϖ' b.hL lam.1 lam.2 b.A.R (Iμ b x a true)
    (b.Vμ (lam, a, true)) n b.kS.A.R (b.sA : b.kS.A.R →+* b.A.R) ⟨bas⟩ hstd hbij
  obtain ⟨ε, -, -, hF⟩ := hstd
  exact ⟨hfin, hsurj, hflat, hF⟩
end ChangeOfWeight.InitialPointModules
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.InitialPointModules
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp)

variable {ι : Ql l ≃+* ℂ} {R' : Rep Rank.r (Ol l)} {π' : AutomorphicRepresentationsGL.Cusp L (Fin Rank.r)}
  {wt' : (L →+* ℂ) → Fin Rank.r → ℤ} {E₀ K0 : Fld} {rad : ℝ → ℝ} {lam : Dom b} (a : Fin r → ℕ)

theorem fixedWeight_anchored : IsAnchoredToPlainComplexes (ChangeOfWeight.InitialPointExistence.InitialSetting b x lam a).𝒜.𝔇 l (ChangeOfWeight.InitialPointExistence.InitialSetting b x lam a).𝒜.𝒦 := b.𝒜.anchor₀

theorem shortExact_of_shortExactExists (hB : ChangeOfWeight.InitialPointExistence.InitialPointHypotheses b x ι R' π' wt' E₀ K0 rad lam) :
    ∀ a' c d, ProfiniteCoefficientModule.ShortExactExists a' c d → (ChangeOfWeight.InitialPointExistence.InitialSetting b x lam a).𝒜.𝒦.Ses a' c d :=
  fun a' c d h => (hB.okH.k0.2.1 a' c d).2 h

theorem pMul (hB : ChangeOfWeight.InitialPointExistence.InitialPointHypotheses b x ι R' π' wt' E₀ K0 rad lam) : ∀ (y : b.A.R) a' c, ProfiniteCoefficientModule.IsCokernelOfSmul y a' c →
    (ChangeOfWeight.InitialPointExistence.InitialSetting b x lam a).𝒜.𝒦.SesX ((ChangeOfWeight.InitialPointExistence.InitialSetting b x lam a).𝒜.𝔇.alg l y) a' c :=
  fun y a' c h => (hB.okH.k0.2.2 y a' c h).1

theorem pFin (h : Module.Finite b.A.R (b.Vμ (lam, a, true)).X) : Module.Finite b.A.R (ChangeOfWeight.InitialPointExistence.InitialSetting b x lam a).V.X := h

theorem pSurj (h : ∀ z : b.A.R, ∃ s : b.kS.A.R, ∀ v : (b.Vμ (lam, a, true)).X, (z - b.sA s) • v = 0) :
    ∀ z : b.A.R, ∃ s : (ChangeOfWeight.InitialPointExistence.InitialSetting b x lam a).S.R, ∀ v : (ChangeOfWeight.InitialPointExistence.InitialSetting b x lam a).V.X,
      (z - (ChangeOfWeight.InitialPointExistence.InitialSetting b x lam a).sA s) • v = 0 := h

theorem pFil (h : ∀ i, (b.Vμ (lam, a, true)).F i = maximalIdeal b.A.R ^ i • ⊤) :
    ∀ i, ∃ j, (maximalIdeal b.A.R ^ j • ⊤ : Submodule b.A.R (ChangeOfWeight.InitialPointExistence.InitialSetting b x lam a).V.X) ≤
      (ChangeOfWeight.InitialPointExistence.InitialSetting b x lam a).V.F i := fun i => ⟨i, (h i).ge⟩
end ChangeOfWeight.InitialPointModules
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.InitialPointModules
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp)
variable {ι : Ql l ≃+* ℂ} {R' : Rep Rank.r (Ol l)} {π' : AutomorphicRepresentationsGL.Cusp L (Fin Rank.r)}
  {wt' : (L →+* ℂ) → Fin Rank.r → ℤ} {E₀ K0 : Fld} {rad : ℝ → ℝ} {lam : Dom b} (a : Fin r → ℕ)

theorem pFlat (h : letI := (b.sA : b.kS.A.R →+* b.A.R).toAlgebra
      Module.Flat b.kS.A.R (KillingAfterLocalization.RestrictedScalarsCarrier b.kS.A.R (b.Vμ (lam, a, true)))) :
    letI := (ChangeOfWeight.InitialPointExistence.InitialSetting b x lam a).algS
    Module.Flat (ChangeOfWeight.InitialPointExistence.InitialSetting b x lam a).S.R (KillingAfterLocalization.RestrictedScalarsCarrier (ChangeOfWeight.InitialPointExistence.InitialSetting b x lam a).S.R (ChangeOfWeight.InitialPointExistence.InitialSetting b x lam a).V) := h

theorem pPhi (hB : ChangeOfWeight.InitialPointExistence.InitialPointHypotheses b x ι R' π' wt' E₀ K0 rad lam) (hR : ChangeOfWeight.InitialPointExistence.InitialPointRings b x a) :
    ∃ I, (ChangeOfWeight.InitialPointExistence.InitialSetting b x lam a).CoefficientFunctorLaws ((ChangeOfWeight.InitialPointExistence.InitialSetting b x lam a).Phi (maximalIdeal b.A.R)) I ∧
      QuotientIntegralAwayFrom (ChangeOfWeight.InitialPointExistence.InitialSetting b x lam a).ιS I l := by
  have hN : IsNoetherianRing b.A.R := b.A.noeth
  obtain ⟨hfin, hsurj, hflat, hF⟩ := standardModule_finite_and_smul_eq b x hB.need.A lam a hR.bij
  exact @KillingAfterLocalization.phiExHolds tensor_quotient_finite_holds coefficientFunctorExact_holds coefficientFunctorMul_holds coefficientFiniteIdeal_holds KillingAfterLocalization.coefficientIsoInvariance_holds fin0Holds plainLimit_finite_holds
    anchored_killing_holds l _ E Rank.r q 1 D b.U b.A.R b.LocalRingAtRank.IwahoriTorusMonoid b.LocalRingAtRank.IwahoriDoubleCoset₃ _ b.kA.lr hN _ _ _ (ChangeOfWeight.InitialPointExistence.InitialSetting b x lam a)
    (fixedWeight_anchored b x a) (shortExact_of_shortExactExists b x a hB) (pMul b x a hB) hR.fin b.kA.complete (pFin b x a hfin) (pSurj b x a hsurj)
    (pFlat b x a hflat) (pFil b x a hF) (fun i => ⟨i, (hF i).le⟩)
end ChangeOfWeight.InitialPointModules
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.InitialPointModules
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem cmPart (q : ℕ) (fd : FiniteDimensional ℚ_[l] E) : ∀ 𝔭 : Ideal (PS E q), 𝔭.IsPrime →
    ∃ s : List (PS E q), (∀ y ∈ s, y ∈ 𝔭) ∧ (s.length : ℕ∞) = 𝔭.height ∧
      RingTheory.Sequence.IsWeaklyRegular (PS E q) s :=
  (ReciprocityAssembly.sDim_holds l E q (PS E q) (RingEquiv.refl _) fd).1

theorem kerPart (q : ℕ) (fd : FiniteDimensional ℚ_[l] E) (I : Ideal (PS E q))
    (hI : I = Ideal.span (Set.range fun i : Fin q => (MvPowerSeries.X i : PS E q))) :
    ∃ s : List (PS E q), Ideal.ofList s = I ∧ RingTheory.Sequence.IsWeaklyRegular (PS E q) s := by
  obtain ⟨-, ⟨s, hs, hw⟩, -⟩ := ReciprocityAssembly.sDim_holds l E q (PS E q) (RingEquiv.refl _) fd
  exact ⟨s, hs.trans hI.symm, hw⟩

theorem dimPart (q : ℕ) (fd : FiniteDimensional ℚ_[l] E) (T : Type) [CommRing T] (ι : PS E q →+* T) (I : Ideal T)
    (hu : IsUnit ((l : ℕ) : T)) (hi : QuotientIntegralAwayFrom ι I l) : ∀ (P : Ideal T) (_ : P.IsPrime), I ≤ P →
    ringKrullDim (T ⧸ P) + ((P.comap ι).height : WithBot ℕ∞) = q :=
  (ReciprocityAssembly.sDim_holds l E q (PS E q) (RingEquiv.refl _) fd).2.2 T ι I hu hi
end

variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp)

theorem unitTr : IsUnit ((l : ℕ) : Tr b) := by
  rw [← map_natCast (algebraMap (∀ n, b.𝒜.𝔇.H n) (b.𝒜.𝔇.Tr l))]
  exact IsLocalization.Away.algebraMap_isUnit _

theorem qCm (fd : FiniteDimensional ℚ_[l] E) : ∀ 𝔭 : Ideal b.kS.A.R, 𝔭.IsPrime → ∃ s : List b.kS.A.R,
    (∀ y ∈ s, y ∈ 𝔭) ∧ (s.length : ℕ∞) = 𝔭.height ∧ RingTheory.Sequence.IsWeaklyRegular b.kS.A.R s :=
  cmPart q fd

theorem qKer (fd : FiniteDimensional ℚ_[l] E)
    (hk : RingHom.ker (ChangeOfWeight.InitialPointExistence.aug b) = Ideal.span (Set.range fun i : Fin q => (MvPowerSeries.X i : PS E q))) :
    ∃ s : List b.kS.A.R, Ideal.ofList s = RingHom.ker (ChangeOfWeight.InitialPointExistence.aug b) ∧
      RingTheory.Sequence.IsWeaklyRegular b.kS.A.R s :=
  kerPart q fd _ hk

theorem qDim (x : Cx D Λp) (lam : Dom b) (a : Fin r → ℕ) (fd : FiniteDimensional ℚ_[l] E) (I : Ideal (Tr b))
    (hi : QuotientIntegralAwayFrom (ChangeOfWeight.InitialPointExistence.InitialSetting b x lam a).ιS I l) : ∀ (P : Ideal (Tr b)) (_ : P.IsPrime), I ≤ P →
    ringKrullDim (Tr b ⧸ P) + ((P.comap (ChangeOfWeight.InitialPointExistence.InitialSetting b x lam a).ιS).height : WithBot ℕ∞) = q :=
  dimPart q fd (Tr b) (ChangeOfWeight.InitialPointExistence.InitialSetting b x lam a).ιS I (unitTr b) hi
end ChangeOfWeight.InitialPointModules

namespace ChangeOfWeight.InitialPointExistence
theorem sdPhiHolds : T.SdPhi := by
  intro h0 _ l _ E L _ _ q D Q J S r Λp b x ι R' π' wt' E₀ K0 rad lam a hB
  have hR : InitialPointRings b x a := h0 b x ι R' π' wt' E₀ K0 rad lam a hB
  have fd := hB.need.A.fd
  have h8 := InitialPointModules.pPhi b x a hB hR
  obtain ⟨I, hPhi, hInt⟩ := h8
  exact ⟨I, hPhi, InitialPointModules.qCm b fd, InitialPointModules.qKer b fd hR.ker, InitialPointModules.qDim b x lam a fd I hInt⟩
end ChangeOfWeight.InitialPointExistence

end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.InitialPointExistence

theorem sdAtHolds (hNr : ChangeOfWeight.T.FixNear) (hGo : ChangeOfWeight.T.FixGalOf) : T.SdAt := by
  intro hR _ l _ E L _ _ q D Q J S r Λp b x ι R' π' wt' E₀ K0 rad lam a hB z hz hO hgen
  obtain ⟨i, α, hα, -, hq0, hqe, hα0, hαq, hαe, -⟩ := hR b x ι R' π' wt' E₀ K0 rad lam a hB
  have hN := hB.need
  have hck := hN.A.ck
  have h46 : 4 * x.bb ≤ (x.Kn + 6) * x.bb := Nat.mul_le_mul_right _ (by omega)
  have fo := hN.H.fo lam a x.c (by omega) hck.2
  have hcm : x.cm ≤ x.c := by unfold Cx.cm; omega
  obtain ⟨⟨hrig, hsp, hreg, hseed⟩, hwden, hrη, hrT⟩ := hN.G.ball b.ξs (near_mono hcm hB.near)
  have hlin : Lin b z := LatticeTopCoefficient.linOf b x hz
  have htop : ∀ (γ : ℕ → G) (e : ℕ), Rank.r ≤ e → (∀ n, γ n ∈ b.GaloisSubsetSequence n) → ∀ z' : Tr b →+* Ql l,
      z' (b.𝒜.Th γ e) = if e = Rank.r then 1 else 0 := by
    intro γ e he hγ z'
    rw [LatticeTopCoefficient.thTop b x hN γ e he hγ]; split_ifs <;> simp
  have hroot : ∀ c (e : Fin Rank.r), z (b.𝒜.Th (b.𝒜.γg i c) e) =
      (∏ s, (Polynomial.X - Polynomial.C (α c s))).coeff e := by
    intro c e
    have e1 : z (b.𝒜.Th (b.𝒜.γg i c) e) = ((b.ξs (cfZ b (b.𝒜.γg i c) e) : OE E) : Ql l) :=
      hz.lk.1 _ (b.𝒜.γg_mem i c) e
    rw [e1]; exact hα c e
  have hε₁ := hNr E Rank.r q 1 D b.U (fun _ => 1) Q b.GaloisSubsetSequence b.A.R b.LocalRingAtRank.IwahoriTorusMonoid b.LocalRingAtRank.IwahoriDoubleCoset₃ (ClassicalWeightIndex b.LM.Emb Rank.r r) b.Vμ
    (fun μ => b.JA (b.Aμ μ)) (fun _ _ _ => True) (fun _ => 0) (InitialSetting b x lam a) b.𝒜 (lam, a, true) z i α
    (fun γ e he hγ z' _ => htop γ e he hγ z') hroot hq0 hqe hα0 hαq hαe hlin (hN.H.dlp (lam, a, true) _ hgen)
  have hrη' : ∀ i' b', ‖z (b.𝒜.𝔇.alg l (b.𝒜.η i' b'))‖ ≤ b.𝒜.rad x.ε₀ := by
    intro i' b'
    have e2 : z (b.𝒜.𝔇.alg l (b.𝒜.η i' b')) = ((b.ξs (b.Z.η i' b') : OE E) : Ql l) :=
      LatticeTopCoefficient.etaGen (InitialSetting b x lam a) z b.ξs hz.lk.2 i' b' (fo.sη i' b')
    rw [e2]; exact hrη i' b'
  have hrT' : ∀ (γ : ℕ → G), (∀ n, γ n ∈ b.GaloisSubsetSequence n) → ∀ e < Rank.r,
      ‖z (b.𝒜.Th γ e) - b.𝒜.th₀ γ e‖ ≤ b.𝒜.rad x.ε₀ := by
    intro γ hγ e he
    have e1 : z (b.𝒜.Th γ e) = ((b.ξs (cfZ b γ e) : OE E) : Ql l) := hz.lk.1 γ hγ ⟨e, he⟩
    rw [e1]; exact hrT γ hγ e he
  have hgal := hGo E Rank.r q 1 D b.U (fun _ => 1) Q b.GaloisSubsetSequence b.A.R b.LocalRingAtRank.IwahoriTorusMonoid b.LocalRingAtRank.IwahoriDoubleCoset₃ (ClassicalWeightIndex b.LM.Emb Rank.r r) b.Vμ
    (fun μ => b.JA (b.Aμ μ)) (fun _ _ _ => True) (fun _ => 0) (InitialSetting b x lam a) b.𝒜 (lam, a, true) x.ε₀ z
    (fun p => z ((InitialSetting b x lam a).α b.GaloisSubsetSequence p)) (by rw [hN.H.g1]; rfl) (fun p => rfl) (fun i' b' => (fo.sη i' b').2)
    fo.εpos fo.εlt ChangeOfWeight.latIsoHolds (hN.H.box (lam, a, true) rfl hB.bd).symm hN.H.datumShortExactIff
    (ChangeOfWeight.anchored_killing_holds b.A.R b.LocalRingAtRank.IwahoriTorusMonoid b.LocalRingAtRank.IwahoriDoubleCoset₃ b.U b.𝒜.𝔇 l Fact.out b.𝒜.t b.𝒜.u b.𝒜.𝒦₀ (Or.inr b.𝒜.anchor₀)).2.1
    (LatticeTopCoefficient.latSelf l _) hlin (fun γ e he hγ z' _ => (htop γ e he hγ z').trans (hN.H.top γ e hγ he).symm)
    hrη' hrT' hε₁
  exact
    { near := hB.near, lk := hz.lk, zO := hO, rig := hrig, spans := hsp, reg := hreg, seed := hseed,
      frobeniusDensity₆ := hwden, tan := hB.tan, gne := by show z 1 ≠ 0; rw [map_one]; exact one_ne_zero, gal := hgal }

end ChangeOfWeight.InitialPointExistence
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open FramedDeformation.GlobalPatchedRing ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

noncomputable section
namespace ChangeOfWeight.InitialPointExistence

theorem sdRootHolds : ChangeOfWeight.InitialPointExistence.T.SdRoot := by
  intro _ l _ E L _ _ q D Q J S r Λp b x ι R' π' wt' E₀ K0 rad lam a hB
  obtain ⟨i, he1, he2, he3⟩ := hB.el
  have hLF : Gal L ≤ Gal D.F := by rw [hB.hD.2.1]; exact ChangeOfWeight.RootListBlocks.gal_le_gal_realSubfield₂ L
  have hgc : ∀ σ : G, σ * b.g₀ i * σ⁻¹ ∈ Gal L := fun σ => hB.okH.tr.2.2 i σ
  choose α hα using fun c : Fin b.𝒜.dL => ChangeOfWeight.RootListBlocks.exRoots (gen R' (b.σk c * b.g₀ i * (b.σk c)⁻¹)).val
  have hq := (hB.okH.qL i).2
  have hroot : ∀ c s, (gen R' (b.σk c * b.g₀ i * (b.σk c)⁻¹)).val.charpoly.IsRoot (α c s) :=
    fun c s => ChangeOfWeight.RootListBlocks.rootOf _ _ (hα c) s
  refine ⟨i, α, ?_, he3, ChangeOfWeight.RootListBlocks.qNe hq, fun e h1 _ => ChangeOfWeight.RootListBlocks.qPow hq he1 e h1, ?_, ?_, ?_, ?_⟩
  · intro c e
    show (OPt.pt b.ξs : b.Z.R.R →+* Ql l) (cfZ b (b.𝒜.γg i c) e) = _
    rw [hα c, cfZ, ChangeOfWeight.RootListBlocks.gamEq b hB.okH hLF i c, ← Polynomial.coeff_map, ← Matrix.charpoly_map,
      ChangeOfWeight.RootListBlocks.blkEq b R' hB.xs.1 hB.blk hLF _ (hgc _)]
  · intro c s h0
    have h := (he2 (b.σk c) (b.σk c) _ _ (hroot c s) (hroot c s)).1
    rw [h0, mul_zero] at h
    exact h rfl
  · intro c s s'
    exact ChangeOfWeight.RootListBlocks.qRat hq (he2 (b.σk c) (b.σk c) _ _ (hroot c s) (hroot c s')).2.1
  · intro c s s' e he
    refine ChangeOfWeight.RootListBlocks.qZpow hq ((he2 (b.σk c) (b.σk (b.𝒜.cc c)) _ _ (hroot c s) (hroot (b.𝒜.cc c) s')).2.2 e ?_)
    intro h
    rw [h] at he
    exact b.𝒜.𝓔_pure _ he
  · intro σ u v hu hv
    rw [patchedFirstBlock, ChangeOfWeight.RootListBlocks.blkEq b R' hB.xs.1 hB.blk hLF _ (hgc σ)] at hu hv
    exact (he2 σ σ u v hu hv).2.1

end ChangeOfWeight.InitialPointExistence
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

noncomputable section
namespace ChangeOfWeight.OccurrenceAtPoint
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}

theorem occurs_at (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp) {ι : Ql l ≃+* ℂ} {R' : Rep Rank.r (Ol l)}
    {π' : AutomorphicRepresentationsGL.Cusp L (Fin Rank.r)} {wt' : (L →+* ℂ) → Fin Rank.r → ℤ} {E₀ K0 : Fld} {rad : ℝ → ℝ} {lam : Dom b}
    (hB : InitialPointExistence.InitialPointHypotheses b x ι R' π' wt' E₀ K0 rad lam) (a : Fin r → ℕ) (rs : InitialPointExistence.InitialPointRings b x a) (hTC : NormFunctor.TorsionSystemsToEigenclasses) (hTF : NormFunctor.TopFin) (hGA : NormFunctor.GalAe)
    (hm : 0 < Rank.r) {d : ℕ}
    (Wm : levelArithmeticSubgroup l (iwahoriLevelAbove l J) →* Matrix (Fin d) (Fin d) (OE E)) (ρC : Representation ℂ (ArithmeticGroupCohomology.GLq L Rank.r) (Fin d → ℂ))
    (hwt : AutomorphicCohomology.IsWt wt' ρC) (hlat : LatOf ι ρC Wm)
    (a₀ : (Level.triv (OE E) (levelAwayFromPrime l (iwahoriLevelAbove l J))).Act (MvPolynomial (IxS Rank.r S) (OE E)))
    (hsys : IsSys a₀ (sphericalHeckeMultiset Rank.r S))
    (aC : (Level.triv ℂ (ArithmeticGroupCohomology.prodGL (iwahoriLevelAbove l J))).Act (MvPolynomial (IxS Rank.r S) ℂ)) (hsC : IsSys aC (sphericalHeckeMultiset Rank.r S))
    (hsph : ∀ y : IxS Rank.r S, AutomorphicCohomology.ActsAsSphericalHeckeOperator aC y.1.1 (y.2.val + 1) (X y)) (I₀ : Ideal (Tr b))
    (h1 : IsFiniteKilledBy (InitialPointExistence.InitialSetting b x lam a).𝒜.𝒦 I₀ ((InitialPointExistence.InitialSetting b x lam a).Phi (maximalIdeal b.A.R)
        (ModuleCat.of b.kS.A.R (b.kS.A.R ⧸ RingHom.ker (InitialPointExistence.aug b))))) (h2 : QuotientIntegralAwayFrom (InitialPointExistence.InitialSetting b x lam a).ιS I₀ l)
    (h3 : ∀ s ∈ RingHom.ker (InitialPointExistence.aug b), Kills (InitialPointExistence.InitialSetting b x lam a).𝒜.𝒦 ((InitialPointExistence.InitialSetting b x lam a).ιS s)
      ((InitialPointExistence.InitialSetting b x lam a).Phi (maximalIdeal b.A.R) (ModuleCat.of b.kS.A.R (b.kS.A.R ⧸ RingHom.ker (InitialPointExistence.aug b)))))
    (h4 : KillerComparison (InitialPointExistence.InitialSetting b x lam a).𝒜.𝒦
      ((InitialPointExistence.InitialSetting b x lam a).Phi (maximalIdeal b.A.R) (ModuleCat.of b.kS.A.R (b.kS.A.R ⧸ RingHom.ker (InitialPointExistence.aug b))))
      ((InitialPointExistence.InitialSetting b x lam a).ιS.comp (algebraMap (OE E) b.kS.A.R)) a₀ (arithmeticSubgroupEmbedding l (iwahoriLevelAbove l J)) Wm b.U
      (fun n => MvPolynomial (b.𝒬.I n ⊕ Fin q × Fin Rank.r) (OE E)) (fun n => (rename (StandardFibreOccurrence.dn b hB.okL n)).toRingHom)
      (piConstPolynomial (OE E) fun n => b.𝒬.I n ⊕ Fin q × Fin Rank.r) (upP b.𝒜.𝔇 l b.W.φ (StandardFibreOccurrence.bt b))) :
    ∃ θ' : IxS Rank.r S → OE E, (∀ y, IsHeckeEigenvalueOfRep R' y.1.1 (y.2.val + 1) (θ' y)) ∧ ∃ z : Tr b →+* Ql l,
      (InitialPointExistence.InitialSetting b x lam a).OccursInFibreSupport ((InitialPointExistence.InitialSetting b x lam a).Phi (maximalIdeal b.A.R)) (RingHom.ker (InitialPointExistence.aug b)) (AutomorphicCohomology.cohomologyBottomDegree L Rank.r)
        (AutomorphicCohomology.lz L Rank.r) z ∧ (∀ s, z ((InitialPointExistence.InitialSetting b x lam a).ιS s) = ((InitialPointExistence.aug b s : OE E) : Ql l)) ∧
      ∀ bb : ∀ n, MvPolynomial (b.𝒬.I n ⊕ Fin q × Fin Rank.r) (OE E),
        Tendsto (fun n => ((aeval θ' ((rename (StandardFibreOccurrence.dn b hB.okL n)).toRingHom (bb n)) : OE E) : Ql l)) (b.U : Filter ℕ)
          (nhds (z (upP b.𝒜.𝔇 l b.W.φ (StandardFibreOccurrence.bt b) bb))) :=
  KillingAfterLocalization.occurrenceImplication_holds NormFunctor.C.seedG_holds AutomorphicCohomology.a2i_holds hTC hTF NormFunctor.C.endG_holds₂ AutomorphicCohomology.a2o_holds hGA (InitialPointExistence.InitialSetting b x lam a)
    ((InitialPointExistence.InitialSetting b x lam a).Phi (maximalIdeal b.A.R)) (InitialPointExistence.aug b) I₀ L ι wt' π' (iwahoriLevelAbove l J) S R' E₀ b.L₁ b.cP d (Fin d → ℂ)
    ρC Wm a₀ aC (fun n => MvPolynomial (b.𝒬.I n ⊕ Fin q × Fin Rank.r) (OE E))
    (fun n => (rename (StandardFibreOccurrence.dn b hB.okL n)).toRingHom) (piConstPolynomial (OE E) fun n => b.𝒬.I n ⊕ Fin q × Fin Rank.r)
    (upP b.𝒜.𝔇 l b.W.φ (StandardFibreOccurrence.bt b)) hm hB.need.A.fd (BaseCaseSideConditions.seedAt_iwahori_level b x hB) hwt hlat hsys hsC hsph hB.okL.psi
    (BaseCaseSideConditions.gen_entries_mem_OE b x hB) hB.span h1 h2 h3 h4 (BaseCaseSideConditions.eventually_rename_eq_X b hB.okL hm)

end ChangeOfWeight.OccurrenceAtPoint
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

noncomputable section
namespace ChangeOfWeight.InitialOccurrenceLink
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}

theorem exists_spherical_eigensystem_action (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp) {ι : Ql l ≃+* ℂ} {R' : Rep Rank.r (Ol l)}
    {π' : AutomorphicRepresentationsGL.Cusp L (Fin Rank.r)} {wt' : (L →+* ℂ) → Fin Rank.r → ℤ} {E₀ K0 : Fld} {rad : ℝ → ℝ} {lam : Dom b}
    (hB : InitialPointExistence.InitialPointHypotheses b x ι R' π' wt' E₀ K0 rad lam) (hm : 0 < Rank.r) :
    (∃ a₀ : (Level.triv (OE E) (levelAwayFromPrime l (iwahoriLevelAbove l J))).Act (MvPolynomial (IxS Rank.r S) (OE E)), IsSys a₀ (sphericalHeckeMultiset Rank.r S)) ∧
    ∃ aC : (Level.triv ℂ (ArithmeticGroupCohomology.prodGL (iwahoriLevelAbove l J))).Act (MvPolynomial (IxS Rank.r S) ℂ), IsSys aC (sphericalHeckeMultiset Rank.r S) ∧
      ∀ y : IxS Rank.r S, AutomorphicCohomology.ActsAsSphericalHeckeOperator aC y.1.1 (y.2.val + 1) (X y) :=
  have hS := NormFunctor.C.sysExM L Rank.r l ι hm (iwahoriLevelAbove l J) S hB.okL.good.2
  ⟨hS.1 (OE E), hS.2⟩

def Res (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp) (R' : Rep Rank.r (Ol l)) {E₀ : Fld} (hL : b.TaylorWilesLevelConditions E₀) (lam : Dom b)
    (a : Fin r → ℕ) : Prop :=
  ∃ θ' : IxS Rank.r S → OE E, (∀ y, IsHeckeEigenvalueOfRep R' y.1.1 (y.2.val + 1) (θ' y)) ∧ ∃ z : Tr b →+* Ql l,
      (InitialPointExistence.InitialSetting b x lam a).OccursInFibreSupport ((InitialPointExistence.InitialSetting b x lam a).Phi (maximalIdeal b.A.R)) (RingHom.ker (InitialPointExistence.aug b)) (AutomorphicCohomology.cohomologyBottomDegree L Rank.r)
        (AutomorphicCohomology.lz L Rank.r) z ∧ (∀ s, z ((InitialPointExistence.InitialSetting b x lam a).ιS s) = ((InitialPointExistence.aug b s : OE E) : Ql l)) ∧
      ∀ bb : ∀ n, MvPolynomial (b.𝒬.I n ⊕ Fin q × Fin Rank.r) (OE E),
        Tendsto (fun n => ((aeval θ' ((rename (StandardFibreOccurrence.dn b hL n)).toRingHom (bb n)) : OE E) : Ql l)) (b.U : Filter ℕ)
          (nhds (z (upP b.𝒜.𝔇 l b.W.φ (StandardFibreOccurrence.bt b) bb)))

theorem res_of (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp) {ι : Ql l ≃+* ℂ} {R' : Rep Rank.r (Ol l)}
    {π' : AutomorphicRepresentationsGL.Cusp L (Fin Rank.r)} {wt' : (L →+* ℂ) → Fin Rank.r → ℤ} {E₀ K0 : Fld} {rad : ℝ → ℝ} {lam : Dom b}
    (hB : InitialPointExistence.InitialPointHypotheses b x ι R' π' wt' E₀ K0 rad lam) (a : Fin r → ℕ) (rs : InitialPointExistence.InitialPointRings b x a) (lt : InitialPointExistence.IsIwahoriLatticeFibre b ι wt' lam a)
    (hTC : NormFunctor.TorsionSystemsToEigenclasses) (hTF : NormFunctor.TopFin) (hGA : NormFunctor.GalAe) : Res b x R' hB.okL lam a := by
  have hm : 0 < Rank.r := lt_of_lt_of_le Nat.zero_lt_two hB.two
  have hS := exists_spherical_eigensystem_action b x hB hm
  obtain ⟨⟨a₀, hsys⟩, aC, hsC, hsph⟩ := hS
  obtain ⟨d, Wm, ρC, M₀, eV, f, hwt, hlat, hred, hF, hf, heV, hact⟩ := lt
  have hf := StandardFibreOccurrence.fib_at b x hB rs hTF hm Wm f M₀ eV a₀ hsys hf heV hF hact hred
  obtain ⟨⟨I₀, h1, h2⟩, h3, h4⟩ := hf
  exact OccurrenceAtPoint.occurs_at b x hB a rs hTC hTF hGA hm Wm ρC hwt hlat a₀ hsys aC hsC hsph I₀ h1 h2 h3 h4

theorem lk2 (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp) (lam : Dom b) (a : Fin r → ℕ) (z : Tr b →+* Ql l)
    (h : ∀ s, z ((InitialPointExistence.InitialSetting b x lam a).ιS s) = ((InitialPointExistence.aug b s : OE E) : Ql l)) :
    ∀ s, z ((PlainSetting b x).𝒜.𝔇.alg l ((PlainSetting b x).sA s)) = OPt.pt b.ξs ((PlainSetting b x).sZ s) := fun s => h s

end ChangeOfWeight.InitialOccurrenceLink

namespace ChangeOfWeight.InitialPointExistence.T
theorem seedOccurrence_of_link (hTC : NormFunctor.TorsionSystemsToEigenclasses) (hTF : NormFunctor.TopFin) (hGA : NormFunctor.GalAe) (hLk : StandardFibreOccurrence.InitialPointLimitLink) : SeedOccurrence := by
  intro hR hLt _ l _ E L _ _ q D Q J S r Λp b x ι R' π' wt' E₀ K0 rad lam a hB
  have rs := hR b x ι R' π' wt' E₀ K0 rad lam a hB
  have h := InitialOccurrenceLink.res_of b x hB a rs (hLt b x ι R' π' wt' E₀ K0 rad lam a hB rs) hTC hTF hGA
  obtain ⟨θ', ht, z, o1, o2, o3⟩ := h
  exact ⟨z, o1, hLk b x ι R' π' wt' E₀ K0 rad lam hB θ' ht z o3, InitialOccurrenceLink.lk2 b x lam a z o2⟩
end ChangeOfWeight.InitialPointExistence.T
end
end
section

namespace ChangeOfWeight.InitialPointExistence.T
theorem seedOccurrence_holds (hTC : NormFunctor.TorsionSystemsToEigenclasses) (hTF : NormFunctor.TopFin) (hGA : NormFunctor.GalAe) : SeedOccurrence :=
  seedOccurrence_of_link hTC hTF hGA OccurrenceInductionStep.link
end ChangeOfWeight.InitialPointExistence.T

end
section

open scoped Matrix
open PadicHodge

noncomputable section
namespace SemistableCompatibility
namespace SemistableDual
variable {p : ℕ} [Fact p.Prime]

theorem exists_semistable_dual₂ {m : ℕ} {H : Subgroup (Γ p)} (hop : IsOpen (H : Set (Γ p))) (x₂ : LRep p m) (h : SSt H x₂) :
    ∃ y : LRep p m, SSt H y ∧ ∀ g ∈ H, ((x₂ g)⁻¹).valᵀ = (y g).val := by
  obtain ⟨y, hy, hxy⟩ := ChangeOfWeight.LoAdM.dualSSt H H hop x₂ h 1 (fun g hg => by simpa using hg)
    (fun g => (x₂ g).val) 1 (fun g _ => by simp)
  refine ⟨y, hy, fun g hg => ?_⟩
  rw [← hxy g hg, Matrix.coe_units_inv]

end SemistableDual
end SemistableCompatibility

namespace ChangeOfWeight.InitialPointExistence
open ChangeOfWeight.FlagConjugationIdentification

theorem identSHolds (p : ℕ) [Fact p.Prime] : ChangeOfWeight.InitialPointExistence.T.IdentS p := by
  intro m H f T π ρ ρ₂ x₁ x₂ w₁ a hop hEmb hβ hSpt hβ₂ hSSt2 hne h0 hL
  obtain ⟨β, hβ⟩ := hβ
  obtain ⟨β₂, hβ₂⟩ := hβ₂
  obtain ⟨y₂, hy₂, hxy⟩ := SemistableCompatibility.SemistableDual.exists_semistable_dual₂ hop x₂ hSSt2
  obtain ⟨E', hE', ρ₁, ρ', β₁, β', h1, h2, wt, wt', hR1, hR', -, hlim⟩ := hL
  obtain ⟨E₀, hE₀, hB⟩ := SemistableCompatibility.FiniteExtContainingConjugates.exists_big hop
  have hle : E' ≤ E' ⊔ E₀ := le_sup_left
  have hBig : PeriodModule.Big H (E' ⊔ E₀) := ConjugateRefinedLimit.big_mono le_sup_right hB
  obtain ⟨M₀, hM₀, hI⟩ := SemistableCompatibility.BlockE.idFin p (E' ⊔ E₀) H f m m T π hBig hEmb
  have hc1 : ∀ g ∈ H, toL (ConjugateRefinedLimit.extendCoeffGL hle ρ₁) g = (β₁⁻¹ * β) * x₁ g * (β₁⁻¹ * β)⁻¹ := fun g hg =>
    Units.ext (by
      rw [Units.val_mul, Units.val_mul]
      exact ConjugateRefinedLimit.eq_conj_of_common_intertwiner (ρ g) _ _ β₁ β (h1 g hg) (hβ g hg))
  have hc2 : ∀ g ∈ H, toL (ConjugateRefinedLimit.extendCoeffGL hle ρ') g = (β'⁻¹ * β₂) * y₂ g * (β'⁻¹ * β₂)⁻¹ := fun g hg =>
    Units.ext (by
      rw [Units.val_mul, Units.val_mul]
      exact ConjugateRefinedLimit.eq_conj_of_common_intertwiner (ρ₂ g) _ _ β' β₂ (h2 g hg) (by rw [← hxy g hg]; exact hβ₂ g hg))
  obtain ⟨Z, hZ⟩ := hI (fun h => (ConjugateRefinedLimit.extendCoeffGL hle ρ₁ h).val) (fun h => (ConjugateRefinedLimit.extendCoeffGL hle ρ' h).val)
    (toL (ConjugateRefinedLimit.extendCoeffGL hle ρ₁)) (toL (ConjugateRefinedLimit.extendCoeffGL hle ρ')) a (ConjugateRefinedLimit.isRep_extendCoeffGL hle hR1)
    (ConjugateRefinedLimit.isRep_extendCoeffGL hle hR') (fun g _ => rfl) (fun g _ => rfl) (semistable_conj_of_isOpen hop _ hc1 hSpt) (semistable_conj_of_isOpen hop _ hc2 hy₂)
    h0 hne
  obtain ⟨j, hj, n, M, w, s, A', hM, hws, -, -, hLP, hA'⟩ := hlim M₀ hM₀ Z
  have hLP' : Classicality.LimPts H f T π m M (PeriodModule.twistedBlockSum n j (fun h => (ConjugateRefinedLimit.extendCoeffGL hle ρ₁ h).val)
      fun h => (ConjugateRefinedLimit.extendCoeffGL hle ρ' h).val) w s A' :=
    NonPolarizableAndCovers.RootsOfUnityFieldCounting.limPts_congr hLP rfl (fun g _ => by
      rw [ConjugateRefinedLimit.twistedBlock_eq_smul_fromBlocks, ConjugateRefinedLimit.twistedBlock_eq_smul_fromBlocks, ConjugateRefinedLimit.extendCoeffGL_map_val, ConjugateRefinedLimit.extendCoeffGL_map_val]) (fun _ _ => rfl)
  have hq : ((p : Qp p) ^ f) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨hFc, hχc⟩ := PeriodModule.LimitUntwisting.cyc_pow (PhiModuleTheory.T.deRhamBasis_laws p) (PeriodModule.cycFAll p) E' hop f n
  have hY : ∀ g ∈ H, (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks
      ((ConjugateRefinedLimit.extendCoeffGL hle ρ₁ g).val) 0 0 (PeriodModule.cyclotomicTwist₂ j (fun h => (ConjugateRefinedLimit.extendCoeffGL hle ρ' h).val) g))).map
      (OE (E' ⊔ E₀)).val = ((epsL g ^ n : (Qp p)ˣ) : Qp p) •
      PeriodModule.twistedBlockSum n j (fun h => (ConjugateRefinedLimit.extendCoeffGL hle ρ₁ h).val) (fun h => (ConjugateRefinedLimit.extendCoeffGL hle ρ' h).val) g :=
    fun g _ => by
      unfold PeriodModule.twistedBlockSum
      rw [PeriodModule.CrystallinePartialProducts.cyclotomicTwist_map_val, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
        one_smul]
  have hL1 := PeriodModule.LimitUntwisting.limPts_shift_weights_of_smul (PhiModuleTheory.T.deRhamBasis_laws p) (EichlerShimuraIwahori.laws_holds p) (Nat.le_add_right _ _) n _
    (zpow_ne_zero _ (inv_ne_zero hq)) _ (fun g _ => hχc g) hFc hY hLP'
  have hL2 := UnitLiftTwistLimit.limPts_A (B := a) hL1 (fun i hi1 hi2 => by
    rw [hA' i hi1 hi2, ← mul_assoc, ← mul_pow, ← mul_zpow, inv_mul_cancel₀ hq, one_zpow, one_pow, one_mul]) h0
  have hF := hZ j hj M (fun δ l => w δ l - n) s hM
    (fun δ δ' hk => ⟨by simp only [(hws δ δ' hk).1], (hws δ δ' hk).2⟩) hL2
  have hF' := hasWeilDeligneFlag_of_conj hop _ hc1 hF
  refine ⟨fun l => a (l.val + 1) / a l.val, ?_, fun l => div_ne_zero (hne _ l.2) (hne _ l.2.le),
    fun i hi => (prod_ratio_telescope a hne h0 i hi).symm⟩
  unfold SemistableCompatibility.IsStableFlagFrobeniusEigenvalues
  convert hF' using 2 with i
  exact prod_ratio_telescope a hne h0 i.val (Nat.lt_succ_iff.1 i.2)

end ChangeOfWeight.InitialPointExistence
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace SemistableCompatibility
namespace BlockConjugateDual

theorem toBlocks22_eq_conj_toBlocks11 {m : ℕ} {A : Type} [CommRing A] {pol : Prop} {L : Fld} {H : Subgroup G} {a : G → A}
    {r : G → FramedDeformation.BlockMatrix₃ m A} (h : FramedDeformation.IsBlockInducedHom pol L H a r) {c g : G} (hc : c ∈ H) (hcL : c ∉ Gal L) (hg : g ∈ H)
    (hcg : c⁻¹ * g * c ∈ Gal L) :
    (r g).toBlocks₂₂ = (r c).toBlocks₂₁ * (r (c⁻¹ * g * c)).toBlocks₁₁ * (r c⁻¹).toBlocks₁₂ ∧
      (r c).toBlocks₂₁ * (r c⁻¹).toBlocks₁₂ = 1 ∧ (r c⁻¹).toBlocks₁₂ * (r c).toBlocks₂₁ = 1 := by
  have hci : c⁻¹ ∈ H := H.inv_mem hc
  have hciL : c⁻¹ ∉ Gal L := fun h' => hcL (by simpa using (Gal L).inv_mem h')
  have hh : c⁻¹ * g * c ∈ H := H.mul_mem (H.mul_mem hci hg) hc
  have e1 : r (c * c⁻¹) = r c * r c⁻¹ := h.hom c hc _ hci
  have e2 : r (c⁻¹ * c) = r c⁻¹ * r c := h.hom _ hci c hc
  rw [mul_inv_cancel, h.one] at e1
  rw [inv_mul_cancel, h.one] at e2
  have eg : r g = r c * r (c⁻¹ * g * c) * r c⁻¹ := by
    rw [← h.hom c hc _ hh, ← h.hom _ (H.mul_mem hc hh) _ hci]
    congr 1; group
  obtain ⟨c11, c22⟩ := h.od c hc hcL
  obtain ⟨d11, d22⟩ := h.od _ hci hciL
  obtain ⟨x12, x21⟩ := h.ev _ hh hcg
  have fc : r c = Matrix.fromBlocks 0 (r c).toBlocks₁₂ (r c).toBlocks₂₁ 0 := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (r c)]
    rw [c11, c22]
  have fd : r c⁻¹ = Matrix.fromBlocks 0 (r c⁻¹).toBlocks₁₂ (r c⁻¹).toBlocks₂₁ 0 := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (r c⁻¹)]
    rw [d11, d22]
  have fx : r (c⁻¹ * g * c) = Matrix.fromBlocks (r (c⁻¹ * g * c)).toBlocks₁₁ 0 0 (r (c⁻¹ * g * c)).toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (r (c⁻¹ * g * c))]
    rw [x12, x21]
  have o11 : (1 : FramedDeformation.BlockMatrix₃ m A).toBlocks₁₁ = 1 := by ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  have o22 : (1 : FramedDeformation.BlockMatrix₃ m A).toBlocks₂₂ = 1 := by ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
  refine ⟨?_, ?_, ?_⟩
  · have e := congrArg Matrix.toBlocks₂₂ eg
    rw [fx] at e
    conv_rhs at e => rw [fc, fd]
    simpa [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₂₂, Matrix.mul_assoc] using e
  · have := congrArg Matrix.toBlocks₂₂ e1
    rw [fc, fd, Matrix.fromBlocks_multiply] at this
    simpa [Matrix.toBlocks_fromBlocks₂₂, o22] using this.symm
  · have := congrArg Matrix.toBlocks₁₁ e2
    rw [fc, fd, Matrix.fromBlocks_multiply] at this
    simpa [Matrix.toBlocks_fromBlocks₁₁, o11] using this.symm

section
variable {l m : ℕ} [Fact l.Prime] {E : Cf l}

theorem toBlocks11_map {A B : Type} (M : FramedDeformation.BlockMatrix₃ m A) (y : A → B) : M.toBlocks₁₁.map y = (M.map y).toBlocks₁₁ := rfl
theorem toBlocks22_map {A B : Type} (M : FramedDeformation.BlockMatrix₃ m A) (y : A → B) : M.toBlocks₂₂.map y = (M.map y).toBlocks₂₂ := rfl
theorem matrix_map_coe_mul {n : Type} [Fintype n] [DecidableEq n] (M N : Matrix n n (OE E)) :
    (M * N).map ((↑) : OE E → Ql l) = M.map (↑) * N.map (↑) := Matrix.map_mul (f := (OE E).subtype)
theorem matrix_map_coe_one {n : Type} [Fintype n] [DecidableEq n] : (1 : Matrix n n (OE E)).map ((↑) : OE E → Ql l) = 1 :=
  Matrix.map_one _ rfl rfl

theorem res_mem (D : FramedDeformation.GlobalLiftingData l E m) (c : G) (hcc : c * c = 1) (hn : ∀ g ∈ Gal D.L, c * g * c⁻¹ ∈ Gal D.L)
    (j : Qb →+* Ql l) (P : Ideal Zb) {γ : PadicHodge.Γ l} (hγ : γ ∈ PadicHodge.localGaloisComap j D.L P) :
    PadicHodge.res j γ ∈ Gal D.L ∧ PadicHodge.res (j.comp (c : Qb →+* Qb)) γ ∈ Gal D.L := by
  have h1 : PadicHodge.res j γ ∈ Gal D.L := hγ.2
  have hc : c⁻¹ = c := inv_eq_of_mul_eq_one_right hcc
  refine ⟨h1, ?_⟩
  rw [RestrictionConjugate.res_conj, hc]
  have := hn _ h1
  rwa [hc] at this

theorem blockAt (D : FramedDeformation.GlobalLiftingData l E m) (hD : D.Ok) (gle : Gal D.L ≤ Gal D.F) (c : G) (hcF : c ∈ Gal D.F)
    (hcL : c ∉ Gal D.L) (hcc : c * c = 1) (hn : ∀ g ∈ Gal D.L, c * g * c⁻¹ ∈ Gal D.L) (R' : Rep m (Ol l))
    (hblk : ∀ g ∈ Gal D.L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val)
    (y : D.R₀.R →+* Ql l)
    (hpts : ∀ (P : D.T), ∀ g ∈ AutomorphyLiftingStatement.loc D.F P.1, (D.ρ (Sum.inl P) g).map y = (D.R' g).map ((↑) : OE E → Ql l))
    (P : D.T) (j : Qb →+* Ql l) (s : Bool) :
    ∃ B : GL (Fin m) (Ql l), ∀ γ ∈ PadicHodge.localGaloisComap j D.L P.1,
      (if s then (D.ρ (Sum.inl P) (PadicHodge.res j γ)).toBlocks₁₁ else (D.ρ (Sum.inl P) (PadicHodge.res j γ)).toBlocks₂₂).map y =
        B.val * (gen R' (PadicHodge.res (if s then j else j.comp (c : Qb →+* Qb)) γ)).val * B⁻¹.val := by
  have hc : c⁻¹ = c := inv_eq_of_mul_eq_one_right hcc
  have gh := hD.lift.gh
  have hloc : ∀ γ ∈ PadicHodge.localGaloisComap j D.L P.1, PadicHodge.res j γ ∈ AutomorphyLiftingStatement.loc D.F P.1 := fun γ hγ => ⟨hγ.1, gle hγ.2⟩
  cases s
  · have h1 : c⁻¹ * 1 * c ∈ Gal D.L := by rw [mul_one, inv_mul_cancel]; exact (Gal D.L).one_mem
    obtain ⟨-, e1, e2⟩ := toBlocks22_eq_conj_toBlocks11 gh hcF hcL (Gal D.F).one_mem h1
    let B : GL (Fin m) (Ql l) := ⟨(D.R' c).toBlocks₂₁.map ((↑) : OE E → Ql l), (D.R' c⁻¹).toBlocks₁₂.map ((↑) : OE E → Ql l),
      by rw [← matrix_map_coe_mul, e1, matrix_map_coe_one], by rw [← matrix_map_coe_mul, e2, matrix_map_coe_one]⟩
    refine ⟨B, fun γ hγ => ?_⟩
    obtain ⟨hL1, hL2⟩ := res_mem D c hcc hn j P.1 hγ
    have hcg : c⁻¹ * PadicHodge.res j γ * c ∈ Gal D.L := by rw [hc]; simpa [hc] using hn _ hL1
    obtain ⟨e, -, -⟩ := toBlocks22_eq_conj_toBlocks11 gh hcF hcL (gle hL1) hcg
    rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, toBlocks22_map, hpts P _ (hloc γ hγ), ← toBlocks22_map, e,
      RestrictionConjugate.res_conj, ← hblk _ hcg, matrix_map_coe_mul, matrix_map_coe_mul]
    rfl
  · refine ⟨1, fun γ hγ => ?_⟩
    rw [if_pos rfl, if_pos rfl, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one, toBlocks11_map,
      hpts P _ (hloc γ hγ), ← toBlocks11_map, hblk _ hγ.2]
end

section
variable {l m : ℕ} [Fact l.Prime]

theorem onePlaceB (E' : Cf l) (H : Subgroup (PadicHodge.Γ l)) (ρ : PadicHodge.Γ l → Matrix (Fin m) (Fin m) (Ql l)) (x : PadicHodge.LRep l m)
    (hI : ∀ γ ∈ H, ∀ s t, (x γ).val s t ∈ LocalLiftingRing.OE E') (B : GL (Fin m) (Ql l))
    (hc : ∀ γ ∈ H, ρ γ = B.val * (x γ).val * B⁻¹.val) (hD : PadicHodge.DeR H x) :
    ∃ (ρ₁ : PadicHodge.Γ l → GL (Fin m) (PadicHodge.OE E')) (β : GL (Fin m) (PadicHodge.Qp l)),
      (∀ γ ∈ H, ρ γ * β.val = β.val * (ρ₁ γ).val.map (PadicHodge.OE E').val) ∧
      PeriodModule.Rp H (fun h => (ρ₁ h).val) ∧ ∀ δ, ∃ wt, PhiModuleTheory.T.DBs (PadicHodge.toL ρ₁) δ wt := by
  obtain ⟨hr, hdb⟩ := ((PhiModuleTheory.T.deRhamBasis_laws l).dR m H x).1 hD
  have hI' : PeriodModule.LocalRepContinuity.HasIntegralEntriesOn E' H x := fun h hh s t => LocalLiftingRing.mem_coefficientRing_iff.1 (hI h hh s t)
  refine ⟨PeriodModule.LocalRepContinuity.glOf E' H _ hI' hr.2.1, B, fun γ hγ => ?_, PeriodModule.LocalRepContinuity.isContinuousRep_integralRep hr hI', fun δ => ?_⟩
  · have h2 := congrArg Units.val (PeriodModule.LocalRepContinuity.coe_integralRep_eq hI' hr.2.1 hγ)
    rw [hc γ hγ, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    congr 1
    exact h2.symm
  · obtain ⟨w, hw⟩ := hdb δ
    exact ⟨w, ChangeOfWeight.ConjugateRefinedLimit.dbs_of_eq_on_open_subgroup hr.1 (fun g hg => PeriodModule.LocalRepContinuity.coe_integralRep_eq hI' hr.2.1 hg) hw⟩

theorem mul_eq_mul_of_eq_conj (M : Matrix (Fin m) (Fin m) (Ql l)) (B X : GL (Fin m) (Ql l)) (h : M = B.val * X.val * B⁻¹.val) :
    M * B.val = B.val * X.val := by
  rw [h, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

def tInv (B : GL (Fin m) (Ql l)) : GL (Fin m) (Ql l) :=
  ⟨(B⁻¹.val)ᵀ, B.valᵀ, by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩

theorem inv_transpose_mul_eq_of_eq_conj (M : Matrix (Fin m) (Fin m) (Ql l)) (B X : GL (Fin m) (Ql l)) (h : M = B.val * X.val * B⁻¹.val) :
    M⁻¹ᵀ * (tInv B).val = (tInv B).val * (X⁻¹).valᵀ := by
  have e : M = (B * X * B⁻¹ : GL (Fin m) (Ql l)).val := by rw [h]; rfl
  have e2 : M⁻¹ = (B * X⁻¹ * B⁻¹ : GL (Fin m) (Ql l)).val := by
    rw [e, ← Matrix.coe_units_inv]; congr 1; group
  rw [e2]
  show (B.val * X⁻¹.val * B⁻¹.val)ᵀ * (B⁻¹.val)ᵀ = (B⁻¹.val)ᵀ * (X⁻¹).valᵀ
  rw [← Matrix.transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
    Matrix.transpose_mul]
end

end BlockConjugateDual
end SemistableCompatibility
end
end
section

open scoped Classical Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open AutomorphicRepresentationsGL (Cusp)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe CyclotomicTowerGroup)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps ChangeOfWeight.InitialPointExistence

set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility
namespace UltrafilterSupportCondition

variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  {b : WeightChangeBaseData E L D Q J S r Λp} {x : Cx D Λp} {ι : Ql l ≃+* ℂ} {R' : Rep Rank.r (Ol l)} {π' : Cusp L (Fin Rank.r)}
  {wt' : (L →+* ℂ) → Fin Rank.r → ℤ} {E₀ K0 : Fld} {rad : ℝ → ℝ} {lam : Dom b}



section
open ChangeOfWeight
theorem ultra_gen (hAK : ChangeOfWeight.T.AnchoredAnnihilation) {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ}
    (𝔇 : PatchedFunctor A Δ Tp U) (l : ℕ) [Fact l.Prime] (𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule A Δ)) (V : ProfiniteCoefficientModule A Δ)
    (z : 𝔇.Tr l →+* Ql l) (hK : IsAnchoredToPlainComplexes 𝔇 l 𝒦) (hS : 𝒦.Sup (RingHom.ker z) V) (f : ∀ n, 𝔇.H n)
    (hf : ∀ᶠ n in (U : Filter ℕ), f n = 0) : z (algebraMap _ (𝔇.Tr l) f) = 0 := by
  have h := (hAK A Δ Tp U 𝔇 l (Fact.out) 1 0 𝒦 (Or.inr hK)).1 V f fun W =>
    hf.mono fun n hn j v => by rw [hn, zero_smul]
  exact EichlerShimuraIwahori.NonvanishingValueProduct.mem_of_sup 𝒦 V _ hS _ h

theorem eta_gen {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {A Δ Tp : Type}
    [CommRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp] (F : ChangeOfWeight.FixedWeightSetting E m q k D U A Δ Tp) {ex : Fin k → ℕ}
    {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {δ : ℕ} {c₀ : G} {a : (ℕ → G) → OE E} {ε₀ : ℝ} (hO : F.Ok ex Q Dn δ c₀ a ε₀)
    (z : F.𝒜.𝔇.Tr l →+* Ql l) (ξ : OPt F.Z.R) (hz : F.HeckeGaloisLinkedPlain Dn z (OPt.pt ξ)) (i : Fin q) (j : Fin k) :
    z (F.𝒜.𝔇.alg l (F.𝒜.η i j)) = OPt.pt ξ (F.Z.η i j) := by
  rw [← (hO.sη i j).2, ← (hO.sη i j).1]
  exact hz.2 _

theorem ultrafilterLimit_unique {l : ℕ} [Fact l.Prime] {E : Cf l} {U : Ultrafilter ℕ} {u : ℕ → OE E} {s s' : OE E}
    (h : IsUltrafilterLimit U u s) (h' : IsUltrafilterLimit U u s') : (s : Ql l) = s' :=
  tendsto_nhds_unique h h'
end

theorem lin_gen {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {A Δ Tp : Type}
    [CommRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp] (F : ChangeOfWeight.FixedWeightSetting E m q k D U A Δ Tp) (Dn : ℕ → Set G)
    (z : F.𝒜.𝔇.Tr l →+* Ql l) (ξ : OPt F.Z.R) (hz : F.HeckeGaloisLinkedPlain Dn z (OPt.pt ξ)) (o : OE E) :
    z (F.𝒜.𝔇.alg l (algebraMap (OE E) A o)) = (o : Ql l) := by
  have h := hz.2 (algebraMap (OE E) F.S.R o)
  rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes] at h
  exact h

theorem fixedWeight_setting_valid (hB : InitialPointHypotheses b x ι R' π' wt' E₀ K0 rad lam) (a : Fin r → ℕ) :
    ((PlainSetting b x).upd (b.Vμ (lam, a, true)) D.J x.c x.dF 1).Ok (fun _ => 1) Q b.GaloisSubsetSequence x.δ x.c₀ b.aG x.ε₀ := by
  have hk := hB.need.A.ck
  refine hB.need.H.fo lam a x.c ?_ hk.2
  have : 4 * x.bb ≤ (x.Kn + 6) * x.bb := Nat.mul_le_mul_right _ (by omega)
  omega

theorem lin_of (z : Tr b →+* Ql l) (hz : (PlainSetting b x).HeckeGaloisLinkedPlain b.GaloisSubsetSequence z (OPt.pt b.ξs)) : Lin b z := by
  intro o
  exact lin_gen (PlainSetting b x) b.GaloisSubsetSequence z b.ξs hz o

theorem galoisInput_of_initialPoint (hAK : ChangeOfWeight.T.AnchoredAnnihilation) (hU : T.SdU) (hR : T.SdRoot) (hB : InitialPointHypotheses b x ι R' π' wt' E₀ K0 rad lam)
    (a : Fin r → ℕ) (z : Tr b →+* Ql l) (hz : SdPt b x lam a z) :
    BaseGaloisPointRelation b z (((OPt.pt b.ξs).comp b.Z.f : D.R₀.R →ₐ[OE E] Ql l) : D.R₀.R →+* Ql l) := by
  obtain ⟨i, α, -, hdep, -, -, -, -, -, hch⟩ := hR b x ι R' π' wt' E₀ K0 rad lam a hB
  have hu := hU b x ι R' π' wt' E₀ K0 rad lam a hB z hz
  have hO := fixedWeight_setting_valid hB a
  refine hB.galoisCondition (OPt.pt b.ξs) z i (lin_of z hz.lk) ?_ hdep hch ?_ ?_ ?_ fun t => (hu.2 t).1
  · intro f hf
    exact ultra_gen hAK b.𝒜.𝔇 l b.𝒜.𝒦₀ _ z (fun M j => b.𝒜.anchor₀ M j) hz.sup f hf
  · intro γ hγ e he
    exact hz.lk.1 γ hγ ⟨e, he⟩
  · intro j a'
    refine ⟨eta_gen _ hO z b.ξs hz.lk j a', ?_⟩
    rw [show (OPt.pt b.ξs) (b.Z.η j a') = ((b.ξs (b.Z.η j a') : OE E) : Ql l) from rfl, hB.xs.2]
    simpa using hO.εpos.le
  · intro γ hγ s t s' hs
    rw [show (OPt.pt b.ξs) (b.Z.r γ s t) = ((b.ξs (b.Z.r γ s t) : OE E) : Ql l) from rfl,
      ultrafilterLimit_unique (hB.xs.1 γ hγ s t) hs, sub_self, norm_zero]
    exact hO.εpos.le

end UltrafilterSupportCondition
end SemistableCompatibility
end
end
section

open scoped Classical Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open AutomorphicRepresentationsGL (Cusp)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe CyclotomicTowerGroup)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps ChangeOfWeight.InitialPointExistence

set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility
namespace InitialPointGaloisLocal

variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  {b : WeightChangeBaseData E L D Q J S r Λp} {x : Cx D Λp} {ι : Ql l ≃+* ℂ} {R' : Rep Rank.r (Ol l)} {π' : Cusp L (Fin Rank.r)}
  {wt' : (L →+* ℂ) → Fin Rank.r → ℤ} {E₀ K0 : Fld} {rad : ℝ → ℝ} {lam : Dom b}

abbrev seedPt (b : WeightChangeBaseData E L D Q J S r Λp) : D.R₀.R →+* Ql l :=
  (((OPt.pt b.ξs).comp b.Z.f : D.R₀.R →ₐ[OE E] Ql l) : D.R₀.R →+* Ql l)

theorem pts_y (hB : InitialPointHypotheses b x ι R' π' wt' E₀ K0 rad lam) (P : D.T) (g : G) (hg : g ∈ AutomorphyLiftingStatement.loc D.F P.1) :
    (D.ρ (Sum.inl P) g).map (seedPt b) = (D.R' g).map ((↑) : OE E → Ql l) := by
  rw [← hB.pts (Sum.inl P) g hg, Matrix.map_map]
  rfl

theorem subgroup_eq_locH_and_ind (hPd : ∀ v, PadicHodge.Ind (b.Pd.j v) (b.Pd.P v)) (v : b.Pd.V) :
    b.Pd.H v = PadicHodge.localGaloisComap (b.Pd.j v) D.L (b.Gl.PT v).1 ∧ PadicHodge.Ind (b.Pd.j v) (b.Gl.PT v).1 := by
  refine ⟨?_, by rw [← b.Gl.hP v]; exact hPd v⟩
  show PadicHodge.localGaloisComap _ b.Pd.k (b.Pd.P v) = _
  rw [b.Gl.hP v, b.Gl.hk, b.Gl.hL]

theorem mem_gal_iff_conj_mem {c : G} (hcc : c * c = 1) (hn : ∀ g ∈ Gal D.L, c * g * c⁻¹ ∈ Gal D.L) (g : G) :
    g ∈ Gal D.L ↔ c⁻¹ * g * c ∈ Gal D.L := by
  have hc : c⁻¹ = c := inv_eq_of_mul_eq_one_right hcc
  constructor
  · intro h
    have := hn g h
    rw [hc] at this ⊢
    exact this
  · intro h
    have := hn _ h
    rw [hc] at this
    have e : c * (c * g * c) * c = g := by
      rw [← mul_assoc, ← mul_assoc, hcc, one_mul, mul_assoc, hcc, mul_one]
    rwa [e] at this

theorem place (hB : InitialPointHypotheses b x ι R' π' wt' E₀ K0 rad lam) (a : Fin r → ℕ) (v : b.Pd.V) (s : Bool) :
    ∃ (jS : Qb →+* Ql l) (PS : Ideal Zb) (B : GL (Fin Rank.r) (Ql l)),
      PadicHodge.Ind jS PS ∧ PadicHodge.localGaloisComap jS L PS = b.Pd.H v ∧
      (∀ γ ∈ b.Pd.H v, ∀ s' t, (PadicHodge.localPullbackRep jS R' γ).val s' t ∈ LocalLiftingRing.OE E) ∧
      ∀ γ ∈ b.Pd.H v, (if s then (D.ρ (Sum.inl (b.Gl.PT v)) (PadicHodge.res (b.Pd.j v) γ)).toBlocks₁₁
        else (D.ρ (Sum.inl (b.Gl.PT v)) (PadicHodge.res (b.Pd.j v) γ)).toBlocks₂₂).map (seedPt b) =
          B.val * (PadicHodge.localPullbackRep jS R' γ).val * B⁻¹.val := by
  have hO := UltrafilterSupportCondition.fixedWeight_setting_valid hB a
  have := hB.need.A.fd
  have hPd := hB.okP.ok
  obtain ⟨-, hcF, hcL, hcc, hn⟩ := hB.okP.cx
  have hL : D.L = L := hB.hD.1
  have hblk : ∀ g ∈ Gal D.L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val :=
    fun g hg => hB.blk g (hL ▸ hg)
  obtain ⟨hH, hInd⟩ := subgroup_eq_locH_and_ind hPd.ind v
  obtain ⟨B, hBk⟩ := BlockConjugateDual.blockAt D hO.dok hO.gle b.cx hcF hcL hcc hn R' hblk (seedPt b) (pts_y hB)
    (b.Gl.PT v) (b.Pd.j v) s
  have hent : ∀ (j' : Qb →+* Ql l) (γ : PadicHodge.Γ l), PadicHodge.res j' γ ∈ Gal D.L → ∀ s' t,
      (PadicHodge.localPullbackRep j' R' γ).val s' t ∈ LocalLiftingRing.OE E := by
    intro j' γ hγ s' t
    show (gen R' (PadicHodge.res j' γ)).val s' t ∈ LocalLiftingRing.OE E
    rw [← hblk _ hγ, Matrix.map_apply]
    exact ((D.R' (PadicHodge.res j' γ)).toBlocks₁₁ s' t).2
  cases s
  · refine ⟨(b.Pd.j v).comp (b.cx : Qb →+* Qb), b.cx⁻¹ • (b.Gl.PT v).1, B, RestrictionConjugate.ind_conj _ _ _ hInd, ?_,
      fun γ hγ => hent _ γ (BlockConjugateDual.res_mem D b.cx hcc hn _ _ (hH ▸ hγ)).2, fun γ hγ => ?_⟩
    · have h2 := RestrictionConjugate.localSubgroup_comp_inv_smul (mem_gal_iff_conj_mem hcc hn) (b.Pd.j v) (b.Gl.PT v).1
      rw [hL] at h2
      rw [h2, hH, hL]
    · have := hBk γ (hH ▸ hγ)
      rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true] at this
      rw [if_neg Bool.false_ne_true]
      exact this
  · refine ⟨b.Pd.j v, (b.Gl.PT v).1, B, hInd, by rw [hH, hL], fun γ hγ =>
      hent _ γ (BlockConjugateDual.res_mem D b.cx hcc hn _ _ (hH ▸ hγ)).1, fun γ hγ => ?_⟩
    have := hBk γ (hH ▸ hγ)
    rw [if_pos rfl, if_pos rfl] at this
    rw [if_pos rfl]
    exact this

end InitialPointGaloisLocal
end SemistableCompatibility
end
end
section

open scoped Classical Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open AutomorphicRepresentationsGL (Cusp)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe CyclotomicTowerGroup)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps ChangeOfWeight.InitialPointExistence

set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility
namespace EigenvalueNonvanishing

theorem aU_ne_zero₂ {p m : ℕ} [Fact p.Prime] {R Em Tp : Type} [CommRing R] (Pd : ChangeOfWeight.PlacesOverPData p m R Em Tp)
    (lam : Em → Fin m → ℤ) (u : Tp → PadicHodge.Qp p) (v : Pd.V) (hu : ∀ t, u t ≠ 0) (hπ : ∀ δ ∈ Pd.T v, Pd.π v δ ≠ 0)
    (i : ℕ) : Pd.aU lam u v i ≠ 0 := by
  have hp : ((p : ℕ) : PadicHodge.Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  unfold ChangeOfWeight.PlacesOverPData.aU
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hp)) (hu _))
    (Finset.prod_ne_zero_iff.2 fun δ hδ => zpow_ne_zero _ (hπ δ hδ))

theorem aU_zero_eq_one {p m : ℕ} [Fact p.Prime] {R Em Tp : Type} [CommRing R] (Pd : ChangeOfWeight.PlacesOverPData p m R Em Tp)
    (lam : Em → Fin m → ℤ) (u : Tp → PadicHodge.Qp p) (v : Pd.V) (h1 : u (Pd.tU v 0) = 1) : Pd.aU lam u v 0 = 1 := by
  simp [ChangeOfWeight.PlacesOverPData.aU, h1, PeriodModule.partialWeightSum]

theorem norm_l (l : ℕ) [Fact l.Prime] : ‖(l : Ql l)‖ < 1 := by
  have e : ((l : ℚ_[l]) : PadicAlgCl l) = (l : Ql l) := by
    rw [map_natCast]
  rw [← e, PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem l_mem {l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {P : Ideal Zb} (h : PadicHodge.Ind j P) : (l : Zb) ∈ P := by
  rw [h]
  have e : j (((l : Zb) : Qb)) = (l : Ql l) := by simp
  rw [e]
  exact norm_l l

end EigenvalueNonvanishing
end SemistableCompatibility

namespace ChangeOfWeight.InitialPointExistence

theorem sdIdentHolds (hAK : ChangeOfWeight.T.AnchoredAnnihilation) : T.SdIdent := by
  intro hU hR hI _ l _ E L _ _ q D Q J S r Λp b x ι R' π' wt' E₀ K0 rad lam a hB z hz
  have hgal := SemistableCompatibility.UltrafilterSupportCondition.galoisInput_of_initialPoint hAK hU hR hB a z hz
  have hu := hU b x ι R' π' wt' E₀ K0 rad lam a hB z hz
  have hlin := SemistableCompatibility.UltrafilterSupportCondition.lin_of z hz.lk
  have := hB.need.A.fd
  have hPd := hB.okP.ok
  choose jS PS B hInd hloc hent hconj using fun v s => SemistableCompatibility.InitialPointGaloisLocal.place hB a v s
  have hS : ∀ v s, PadicHodge.SSt (b.Pd.H v) (PadicHodge.localPullbackRep (jS v s) R') ∧ ∀ α, SemistableCompatibility.IsStableFlagFrobeniusEigenvalues (b.Pd.H v) (b.Pd.f v)
      (PadicHodge.localPullbackRep (jS v s) R') α → (∀ i, α i ∈ E) ∧ (¬ x.iw → ∀ i i', α i ≠ (l : Ql l) ^ b.Pd.f v * α i') := by
    intro v s
    have h := hB.seedP (PS v s) (jS v s) (b.Pd.f v) (PadicHodge.Ind.max (hInd v s)) (SemistableCompatibility.EigenvalueNonvanishing.l_mem (hInd v s))
      (hInd v s) (by rw [hloc v s]; exact (hPd.emb v).rd)
    rw [hloc v s] at h
    exact h
  have hdR : b.Pd.DeR (SemistableCompatibility.InitialPointGaloisLocal.seedPt b) := by
    intro v
    obtain ⟨ρ₁, β, h1, h2, h3⟩ := SemistableCompatibility.BlockConjugateDual.onePlaceB E (b.Pd.H v)
      (fun γ => (b.Pd.ρ v (PadicHodge.res (b.Pd.j v) γ)).map (SemistableCompatibility.InitialPointGaloisLocal.seedPt b)) (PadicHodge.localPullbackRep (jS v (b.Gl.b v)) R')
      (hent v _) (B v (b.Gl.b v)) (fun γ hγ => by rw [b.Gl.hρ]; exact hconj v _ γ hγ)
      ((SemistableCompatibility.A.lawN l).dR _ _ _ (hS v _).1)
    exact ⟨E, inferInstance, ρ₁, β, h1, h2, h3⟩
  choose cj hcj using b.Gl.pair
  obtain ⟨⟨w, -, hLim⟩, -⟩ := hB.need.G.plain_limit (lam, a, true) z (SemistableCompatibility.InitialPointGaloisLocal.seedPt b) cj hlin hz.sup
    (fun v => ⟨hcj v |>.1, hcj v |>.2⟩) hgal hdR
  have hα : ∀ v, ∃ α : Fin Rank.r → Ql l, SemistableCompatibility.IsStableFlagFrobeniusEigenvalues (b.Pd.H v) (b.Pd.f v) (PadicHodge.localPullbackRep (jS v (b.Gl.b v)) R') α ∧
      (∀ i, α i ≠ 0) ∧ ∀ i ≤ Rank.r, b.Pd.aU lam.1 (fun t => z (b.𝒜.𝔇.utT l t)) v i =
        ∏ k : Fin Rank.r, if k.val < i then α k else 1 := by
    intro v
    refine hI l Rank.r (b.Pd.H v) (b.Pd.f v) (b.Pd.T v) (b.Pd.π v) _ _ (PadicHodge.localPullbackRep (jS v (b.Gl.b v)) R')
      (PadicHodge.localPullbackRep (jS v (!b.Gl.b v)) R') (b.Pd.hw w v) _ (hPd.emb v).op (hPd.emb v)
      ⟨B v (b.Gl.b v), fun h hh => SemistableCompatibility.BlockConjugateDual.mul_eq_mul_of_eq_conj _ _ _ ?_⟩ (hS v _).1
      ⟨SemistableCompatibility.BlockConjugateDual.tInv (B v (!b.Gl.b v)), fun h hh => SemistableCompatibility.BlockConjugateDual.inv_transpose_mul_eq_of_eq_conj _ _ _ ?_⟩ (hS v _).1
      (fun i _ => SemistableCompatibility.EigenvalueNonvanishing.aU_ne_zero₂ _ _ _ v (fun t => (hu.2 t).1) (hB.okP.pi v) i)
      (SemistableCompatibility.EigenvalueNonvanishing.aU_zero_eq_one _ _ _ v (hu.1.1 v)) (hLim v)
    · rw [b.Gl.hρ]
      exact hconj v _ h hh
    · rw [b.Gl.hρ, (hcj v).1, (hcj v).2]
      exact hconj v _ h hh
  choose α hadm hne hprod using hα
  refine ⟨α, ⟨hu.1, fun v i hi => (hprod v i hi).trans rfl⟩, fun v i => ⟨((hS v _).2 _ (hadm v)).1 i, hne v i⟩,
    fun hiw v i i' => ((hS v _).2 _ (hadm v)).2 hiw i i'⟩

end ChangeOfWeight.InitialPointExistence

end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing
open IwahoriModel (Rank)

noncomputable section
namespace ChangeOfWeight.InitialPointExistence
theorem sdGenHolds : T.SdGen := by
  intro _ l _ E L _ _ q D Q J S r Λp b x ι R' π' wt' E₀ K0 rad lam a hB z hO hn
  obtain ⟨α, hOrd, hαE, hgen⟩ := hO
  have hπ : ∀ v, ∀ δ ∈ b.Pd.T v, b.Pd.π v δ ∈ E.toSubfield := fun v δ hδ => by
    rw [b.Cp.π v δ hδ]; exact ((b.LocalRingAtRank.τ (b.Pd.em v δ) b.LocalRingAtRank.ϖp : b.O') : E).2
  have hmem := fun t => SemistableCompatibility.RefinedEigenvalueRatios.mem_of b.Pd E.toSubfield hOrd (fun v i => (hαE v i).2) (fun v i => (hαE v i).1) hπ t
  refine ⟨fun t => ⟨⟨_, LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hmem t, hn t⟩⟩, rfl⟩, ?_⟩
  by_cases hiw : x.iw
  · exact Or.inl hiw
  right
  intro v δ hδ
  obtain ⟨v', rfl⟩ := b.Cp.pv.surjective v
  dsimp only
  have hcls : ∀ k ≤ Rank.r, b.LocalRingAtRank.cls (δ k) = b.Pd.tU v' k := fun k hk => by
    obtain ⟨δ', h1, h2⟩ := b.Cp.tU v' k hk
    rw [h1, SemistableCompatibility.LocalResidueCardinality.phi_inj b.W.D (Subtype.ext ((hδ k hk).trans h2.symm))]
  let _ : Fintype b.LocalRingAtRank.Emb := b.LocalRingAtRank.ft
  have hprod : ∀ k : ℕ, (∏ e ∈ Finset.univ.filter (fun e => b.W.LA.pl (b.W.D.em e) = b.Cp.pv v'),
      (((b.LocalRingAtRank.τ e b.LocalRingAtRank.ϖp : b.O') : E) : Ql l) ^ (∑ a ∈ Finset.univ.filter (fun a : Fin Rank.r => a.val < k), lam.1 e a.rev)) =
      ∏ δ ∈ b.Pd.T v', b.Pd.π v' δ ^ PeriodModule.partialWeightSum (fun a : Fin Rank.r => lam.1 (b.Pd.em v' δ) a.rev) k := fun k => by
    symm
    apply Finset.prod_nbij (b.Pd.em v')
    · intro d hd; simpa using (b.Cp.em v').mapsTo hd
    · exact (b.Cp.em v').injOn
    · intro e he; simpa using (b.Cp.em v').surjOn (by simpa using he)
    · intro d hd; rw [b.Cp.π v' d hd, PeriodModule.partialWeightSum, Finset.sum_filter]
  simp only [hprod]
  have hq : (Ideal.absNorm (b.W.pa (b.Cp.pv v')).asIdeal : Ql l) = (l : Ql l) ^ b.Pd.f v' := by
    rw [← SemistableCompatibility.LocalResidueCardinality.card_eq_absNorm b.W.loc, b.Cp.q v']; push_cast; rfl
  have hr := SemistableCompatibility.RefinedEigenvalueRatios.ratio2 b.Pd hOrd (fun v i => (hαE v i).2) v' (fun k => b.LocalRingAtRank.cls (δ k)) hcls
  refine ⟨?_, ?_⟩
  · intro k hk
    convert hr.1 k hk using 3
  intro a1 ha1 a2 ha2 hne heq
  apply hgen hiw v' ⟨a1, ha1⟩ ⟨a2, ha2⟩
  exact SemistableCompatibility.RefinedEigenvalueRatios.last _ _ _ _ _ _ _ _ _ _ hq (hr.2 a1 ha1) (hr.2 a2 ha2) heq
end ChangeOfWeight.InitialPointExistence
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace NormFunctor
namespace NormProximity
open ChangeOfWeight Polynomial

theorem ne_near {K : Type} [NormedField K] (x y : K) (κ d : ℝ) (hy : κ ≤ ‖y‖) (hxy : ‖x - y‖ ≤ d)
    (hd : d < κ) : x ≠ 0 := by
  intro hx
  rw [hx, zero_sub, norm_neg] at hxy
  linarith

theorem norm_mul_sub' {K : Type} [NormedField K] (a b a' b' : K) :
    ‖a * b - a' * b'‖ ≤ ‖a‖ * ‖b - b'‖ + ‖a - a'‖ * ‖b'‖ := by
  have : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
  rw [this, ← norm_mul, ← norm_mul]
  exact norm_add_le _ _

end NormProximity

namespace C

theorem fixNearM : ChangeOfWeight.T.FixNear := by
  intro l _ E m q k D U ex Q Dn A Δ Tp _ _ _ _ _ Wt V J Ref x₀ F 𝒜' μ₀ z₀ i α α'' hth hz0 hq0 hqe hα0 hαq hαe
    hO₀ hdl
  obtain ⟨κ1, hκ1, h1'⟩ := SupportAnnihilatorApproximation.fin_pos (fun cs : Fin 𝒜'.dL × Fin m => ‖α cs.1 cs.2‖)
    (fun cs => norm_pos_iff.mpr (hα0 cs.1 cs.2))
  obtain ⟨κ2, hκ2, h2'⟩ := SupportAnnihilatorApproximation.fin_pos
    (fun cs : Fin 𝒜'.dL × Fin m × Fin m => ‖α cs.1 cs.2.1 - 𝒜'.qL i * α cs.1 cs.2.2‖)
    (fun cs => norm_pos_iff.mpr (sub_ne_zero.mpr (hαq cs.1 cs.2.1 cs.2.2)))
  obtain ⟨κ3, hκ3, h3'⟩ := SupportAnnihilatorApproximation.fin_pos
    (fun cs : Fin 𝒜'.dL × Fin m × Fin m × {e // e ∈ 𝒜'.𝓔 μ₀} =>
      ‖α cs.1 cs.2.1 * α (𝒜'.cc cs.1) cs.2.2.1 - 𝒜'.qL i ^ (cs.2.2.2 : ℤ)‖)
    (fun cs => norm_pos_iff.mpr (sub_ne_zero.mpr (hαe cs.1 cs.2.1 cs.2.2.1 cs.2.2.2.1 cs.2.2.2.2)))
  set κ := min κ1 (min κ2 κ3) with hκdef
  have hκ : 0 < κ := lt_min hκ1 (lt_min hκ2 hκ3)
  have h1 : ∀ c s, κ ≤ ‖α c s‖ := fun c s => (min_le_left _ _).trans (h1' (c, s))
  have h2 : ∀ c s s', κ ≤ ‖α c s - 𝒜'.qL i * α c s'‖ := fun c s s' =>
    ((min_le_right _ _).trans (min_le_left _ _)).trans (h2' (c, s, s'))
  have h3 : ∀ c s s', ∀ e ∈ 𝒜'.𝓔 μ₀, κ ≤ ‖α c s * α (𝒜'.cc c) s' - 𝒜'.qL i ^ e‖ := fun c s s' e he =>
    ((min_le_right _ _).trans (min_le_right _ _)).trans (h3' (c, s, s', ⟨e, he⟩))
  choose R hR1 hRα hRc using fun c => RootContinuity.roots_cont m (α c)
  set Rall := ∑ c, R c with hRall
  have hRle : ∀ c, R c ≤ Rall := fun c =>
    Finset.single_le_sum (f := R) (fun c _ => zero_le_one.trans (hR1 c)) (Finset.mem_univ c)
  have hR0 : 0 ≤ Rall := Finset.sum_nonneg fun c _ => zero_le_one.trans (hR1 c)
  set qn := ‖𝒜'.qL i‖ with hqn
  have hqn0 : 0 ≤ qn := norm_nonneg _
  set θ := κ / (2 * (1 + qn + 2 * Rall)) with hθdef
  have hden : 0 < 2 * (1 + qn + 2 * Rall) := by positivity
  have hθ : 0 < θ := div_pos hκ hden
  have hθκ : θ * (1 + qn + 2 * Rall) < κ := by
    rw [hθdef, div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith
  choose ε hε hεc using fun c => hRc c θ hθ
  obtain ⟨ε₀, hε₀, hε₀le⟩ := SupportAnnihilatorApproximation.fin_pos ε hε
  obtain ⟨δ, hδ, hδP⟩ := SupportAnnihilatorApproximation.poly_near (𝒜'.dlP μ₀) (fun s => z₀ (𝒜'.𝔇.utT l s)) hdl
  refine ⟨min ε₀ δ, lt_min hε₀ hδ, ?_⟩
  intro z hsup hO hnear
  have hnear₀ : ∀ p, ‖z (α'' p) - z₀ (α'' p)‖ ≤ ε₀ := fun p => (hnear p).trans (min_le_left _ _)
  refine ⟨⟨i, ?_⟩, ?_⟩
  · obtain ⟨j, hj⟩ := SupportAnnihilatorApproximation.ann_of_sup 𝒜'.𝒦₀ z F.V hsup
    set b : Fin 𝒜'.dL → Fin m → Ql l := fun c e => z (𝒜'.Th (𝒜'.γg i c) e) with hb
    choose αz hαz using fun c => RootContinuity.split_fin m (b c)
    have hclose : ∀ c, ∀ e : Fin m,
        ‖(∏ s, (Polynomial.X - Polynomial.C (α c s))).coeff e -
          (∏ s, (Polynomial.X - Polynomial.C (αz c s))).coeff e‖ ≤ ε c := by
      intro c e
      rw [← hz0 c e, hαz, RootContinuity.monicOfLowerCoeffs_coeff, norm_sub_rev]
      have h := hnear₀ (MvPolynomial.X (Sum.inl (⟨𝒜'.γg i c, 𝒜'.γg_mem i c⟩, e)))
      rw [show α'' (MvPolynomial.X (Sum.inl (⟨𝒜'.γg i c, 𝒜'.γg_mem i c⟩, e))) = 𝒜'.Th (𝒜'.γg i c) e from by
        simp [α'']] at h
      exact h.trans (hε₀le c)
    have hz := fun c s => hεc c (αz c) (hclose c) s
    apply 𝒜'.gnz i μ₀ z αz ⟨F.V, j, hj⟩ hO _ hq0 hqe
    · intro c s
      obtain ⟨_, t, ht⟩ := hz c s
      exact NormProximity.ne_near _ _ κ θ (h1 c t) ht.le (by nlinarith)
    · intro c s s'
      obtain ⟨_, t, ht⟩ := hz c s
      obtain ⟨_, t', ht'⟩ := hz c s'
      rw [Ne, ← sub_eq_zero]
      refine NormProximity.ne_near _ _ κ (θ * (1 + qn)) (h2 c t t') ?_ (by nlinarith)
      have : αz c s - 𝒜'.qL i * αz c s' - (α c t - 𝒜'.qL i * α c t') =
          (αz c s - α c t) - 𝒜'.qL i * (αz c s' - α c t') := by ring
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      nlinarith
    · intro c s s' e he
      obtain ⟨hbs, t, ht⟩ := hz c s
      obtain ⟨_, t', ht'⟩ := hz (𝒜'.cc c) s'
      rw [Ne, ← sub_eq_zero]
      refine NormProximity.ne_near _ _ κ (θ * (2 * Rall)) (h3 c t t' e he) ?_ (by nlinarith)
      rw [sub_sub_sub_cancel_right]
      refine (NormProximity.norm_mul_sub' _ _ _ _).trans ?_
      have hα' := hRα (𝒜'.cc c) t'
      have hRc' := hRle (𝒜'.cc c)
      have hRc := hRle c
      nlinarith [norm_nonneg (αz c s), norm_nonneg (α (𝒜'.cc c) t'), norm_nonneg (αz c s - α c t),
        norm_nonneg (αz (𝒜'.cc c) s' - α (𝒜'.cc c) t')]
    · intro c e he
      rw [hαz c]
      rcases Nat.lt_or_ge e m with h | h
      · exact (RootContinuity.monicOfLowerCoeffs_coeff m (b c) ⟨e, h⟩).symm
      · have hem : e = m := le_antisymm he h
        subst hem
        have := hth (𝒜'.γg i c) e le_rfl (𝒜'.γg_mem i c) z hO
        rw [this, if_pos rfl]
        have := RootContinuity.prod_coeff_top e (αz c)
        rw [hαz c] at this
        exact this.symm
  · refine hδP (fun s => z (𝒜'.𝔇.utT l s)) fun s => ?_
    have h := hnear (MvPolynomial.X (Sum.inr s))
    rw [show α'' (MvPolynomial.X (Sum.inr s)) = 𝒜'.𝔇.utT l s from by simp [α'']] at h
    exact h.trans (min_le_right _ _)

end C
end NormFunctor
end
end
section

namespace ChangeOfWeight.InitialPointExistence
theorem seedCore_lat (hTC : NormFunctor.TorsionSystemsToEigenclasses) (hTF : NormFunctor.TopFin) (hGA : NormFunctor.GalAe) (hL : T.SdLat) : T.SeedCore :=
  T.seedCore_of sdRingHolds hL sdPhiHolds (T.seedOccurrence_holds hTC hTF hGA) sdSupHolds
    initialPointHeckeIntegral_holds sdRootHolds identSHolds (sdIdentHolds anchored_killing_holds) sdGenHolds
    (sdAtHolds NormFunctor.C.fixNearM NormFunctor.C.fixGalOfM)
theorem seedOfB_lat (hTC : NormFunctor.TorsionSystemsToEigenclasses) (hTF : NormFunctor.TopFin) (hGA : NormFunctor.GalAe) (hL : T.SdLat) : ChangeOfWeight.T.SeedOfB :=
  seedOfB_of (seedCore_lat hTC hTF hGA hL) wtSeedHolds
end ChangeOfWeight.InitialPointExistence
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps ChangeOfWeight.InitialPointExistence

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.InitialPointExistence

theorem sdLatHolds : ChangeOfWeight.InitialPointExistence.T.SdLat := by
  intro _ l _ E L _ _ q D Q J S r Λp b x ι R' π' wt' E₀ K0 rad lam a hB hR
  letI := b.kA.lr
  have hN := hB.need.A
  have hpt := hR.pt
  obtain ⟨f, hf, hker⟩ := hpt
  have hr := hN.ram
  obtain ⟨e, w, he, hw, -⟩ := hr
  have hfin := hR.fin
  have hno := b.kA.noeth
  have hJl : ∀ w ∈ UnitaryTraceFormula.ovP L l, PatchingLocalRings.iwahoriLevelAbove l J w = AutomorphicRepresentationsGL.Iw w Rank.r := fun w hw => if_pos hw
  have hG := IwahoriLatticeRestriction.latGen (A := b.A.R) b.W hJl
    (fun w => if w ∈ UnitaryTraceFormula.ovP L l then SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r) else PatchingLocalRings.iwahoriLevelAbove l J w) (fun w hw => if_pos hw)
    (IwahoriLatticeRestriction.gam_le l (PatchingLocalRings.iwahoriLevelAbove l J) hJl) b.s b.ϖ' b.hL b.eb ι lam.1 lam.2 wt' (b.Vμ (lam, a, true))
    (Iμ b x a true) ((RingHom.ker (aug b)).map b.sA) f hker (hN.std (lam, a, true)) ⟨e, w, he, hw⟩ hB.okP.eb
    (fun e i => (hB.wt e i).trans (congrArg (lam.1 e) (Fin.ext rfl))) hN.alg
  obtain ⟨d, Wm, ρC, M₀, eV, h1, h2, h3, h4, h5, h6⟩ := hG
  exact ⟨d, Wm, ρC, M₀, eV, f, h1, h2, h3, h4, hf, h5, h6⟩

end ChangeOfWeight.InitialPointExistence
end
end
section

namespace ChangeOfWeight.InitialPointExistence
theorem seedOfBHolds (hGA : NormFunctor.GalAe) : ChangeOfWeight.T.SeedOfB :=
  seedOfB_lat IntegralDuality.topC_holds IntegralDuality.topFin_holds hGA sdLatHolds
end ChangeOfWeight.InitialPointExistence
end
