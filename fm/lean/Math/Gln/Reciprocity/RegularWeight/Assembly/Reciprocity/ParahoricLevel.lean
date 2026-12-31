import Gln.Reciprocity.RegularWeight.HeckeAlgebras.KernelOperators.IwahoriHyperspecialLevels

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ prodGL)
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps ChangeOfWeight.WeightDictionary

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly.ParahoricLevelEnd
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp)

set_option maxHeartbeats 1600000 in
theorem endIn_of (ϖ : OE E) (bb N : ℕ) (A₀ : CompleteNoetherianLocalAlgebra E) (t : A₀.R) (jΛ : Λp.R →ₐ[OE E] A₀.R ⧸ FramedDeformation.spanAlgebraMapPow ϖ N A₀.R)
    (ι : Ql l ≃+* ℂ) (R : Rep Rank.r (Ol l)) (ν : HodgeTateWeightFamily l) (E₀ : Fld) (cP : ℕ) (V : ProfiniteCoefficientModule b.A.R b.LocalRingAtRank.IwahoriTorusMonoid) (ge : Tr b)
    (fd : FiniteDimensional ℚ_[l] E) (hr : 0 < Rank.r) {J' : LvJ L Rank.r} (hgood : IsHyperspecialOutsideLevel l J' S)
    {K' : Subgroup (b.W.LA.G b.LocalRingAtRank.m)} (Tw : letI := b.kA.lr; CharpolyCoefficientIndex.AuxiliaryLevelData b.W J' K') {d : ℕ}
    (Wm : levelArithmeticSubgroup l J' →* Matrix (Fin d) (Fin d) (OE E)) (ρC : Representation ℂ (GLq L Rank.r) (Fin d → ℂ))
    (wt : (L →+* ℂ) → Fin Rank.r → ℤ) (V₂ : ProfiniteCoefficientModule (PS E (q + r + 1)) Tw.P.Δ)
    (hIsWt : AutomorphicCohomology.IsWt wt ρC) (hLat : LatOf ι ρC Wm) (hHT : T.WeightMatchesHodgeTate ι L (AutomorphyLifting.E.hf Rank.r) ν wt)
    (aL : (Level.triv (OE E) (levelAwayFromPrime l J')).Act (MvPolynomial (IxS Rank.r S) (OE E))) (hsL : IsSys aL (sphericalHeckeMultiset Rank.r S))
    (aC : (Level.triv ℂ (prodGL J')).Act (MvPolynomial (IxS Rank.r S) ℂ)) (hsC : IsSys aC (sphericalHeckeMultiset Rank.r S))
    (hsph : ∀ x : IxS Rank.r S, AutomorphicCohomology.ActsAsSphericalHeckeOperator aC x.1.1 (x.2.val + 1) (X x))
    (I₀ : Ideal (Tr b)) (hFI : IsFiniteKilledBy b.𝒜.𝒦₀ I₀ V) (hIP : ChangeOfWeight.QuotientIntegralAwayFrom (b.𝒜.𝔇.alg l) I₀ l) (hDens : T.LinearPointsDense) (hU : IsUnit (l : Tr b))
    (hKil : letI := b.kA.lr; ∀ (j : ℕ) (z : Tr b →+* Ql l), Lin b z →
      (∀ f : Tr b, (∀ v : b.𝒜.𝒦₀.K j V, f • v = 0) → z f = 0) → z ge ≠ 0 →
      CharpolyCoefficientIndex.KillsPatchedAnnihilator Tw V₂ (z.comp (CharpolyCoefficientIndex.thR b.W)))
    (hOcc : letI := b.kA.lr; ∀ z : Tr b →+* Ql l, CharpolyCoefficientIndex.KillsPatchedAnnihilator Tw V₂ (z.comp (CharpolyCoefficientIndex.thR b.W)) → Lin b z →
      (∀ i k, z (b.𝒜.𝔇.alg l (b.𝒜.η i k)) = 0) →
      ∃ (j : ℕ) (θ : MvPolynomial (IxS Rank.r S) (OE E) →+* Ql l), (∀ o, θ (C o) = o) ∧
        (∀ f, (∀ k, AnnihilatesLatticeCohomology aL (arithmeticSubgroupEmbedding l J') Wm (IntegersModMaximalPow E k) j f) → θ f = 0) ∧
        ∀ (i : IxS Rank.r S) (c : ∀ n, b.𝒬.I n) (x : ∀ n, b.𝒬.WeylInvariantLevelRing (maximalIdeal (PS E (q + r + 1))) n),
          (∀ᶠ n in (b.U : Filter ℕ), b.ix n (c n) = (i.1.1, i.2.val + 1, true) ∧ x n = b.𝒬.tW _ n (X (c n))) →
          θ (X i) = z (CharpolyCoefficientIndex.thR b.W x))
    (hFr : letI := b.kA.lr; ∀ i : IxS Rank.r S, i.1.1 ∈ heckeComparisonPlaces₂ l cP E₀ L →
      ∃ (c : ∀ n, b.𝒬.I n) (x : ∀ n, b.𝒬.WeylInvariantLevelRing (maximalIdeal (PS E (q + r + 1))) n),
        (∀ᶠ n in (b.U : Filter ℕ), b.ix n (c n) = (i.1.1, i.2.val + 1, true) ∧ x n = b.𝒬.tW _ n (X (c n))) ∧
        (i.2.val = 0 → ∀ z : Tr b →+* Ql l, (b.F ϖ bb N A₀ t jΛ).HeckeGaloisLinkedPlain b.GaloisSubsetSequence z (OPt.pt b.ξR) → ∀ P φ, TameTaylorWilesSystems.Ov i.1.1 P →
          IsFrob L P φ → (gen R φ⁻¹).val.trace = z (CharpolyCoefficientIndex.thR b.W x))) :
    WeightChangeData.EndIn (b.F ϖ bb N A₀ t jΛ) b.GaloisSubsetSequence V ge b.ξR L ι R ν J' S E₀ cP := by
  letI := b.kA.lr
  refine DensityAnnihilation.endIn_gen (b.F ϖ bb N A₀ t jΛ) b.GaloisSubsetSequence V ge b.ξR L ι R ν J' S E₀ cP hr wt ρC Wm aL aC hgood fd hLat hsL
    hsC hsph hIsWt hHT hDens I₀ hU hFI hIP (RW := ∀ n, b.𝒬.WeylInvariantLevelRing (maximalIdeal (PS E (q + r + 1))) n)
    (fun x => CharpolyCoefficientIndex.thR b.W x) (HeckeAnnihilator.AnnT Tw V₂)
    (fun i x => ∃ c : ∀ n, b.𝒬.I n,
      ∀ᶠ n in (b.U : Filter ℕ), b.ix n (c n) = (i.1.1, i.2.val + 1, true) ∧ x n = b.𝒬.tW _ n (X (c n))) 0 ?_ ?_ ?_
  · intro j z h1 h2 h3
    exact (HeckeAnnihilator.killsPatchedAnnihilator_iff Tw V₂ z).1 (hKil j z h1 h2 h3)
  · intro z h1 h2 h3
    obtain ⟨j, θ, a1, a2, a3⟩ := hOcc z ((HeckeAnnihilator.killsPatchedAnnihilator_iff Tw V₂ z).2 h1) h2 h3
    exact ⟨j, θ, a1, a2, fun i x hx => hx.elim fun c hc => a3 i c x hc⟩
  · intro i hi
    obtain ⟨c, x, a1, a2⟩ := hFr i hi
    exact ⟨x, ⟨c, a1⟩, a2⟩

end
end ReciprocityAssembly.ParahoricLevelEnd
