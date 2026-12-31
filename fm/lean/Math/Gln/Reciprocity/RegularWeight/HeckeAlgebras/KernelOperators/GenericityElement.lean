import Gln.Reciprocity.RegularWeight.HeckeAlgebras.KernelOperators.IwahoriHyperspecialLevels
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.UltraproductPowers
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Gln.Reciprocity.RegularWeight.Families.Patching.UltraproductAnnihilation
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing MvPolynomial
open IwahoriModel (Rank)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

noncomputable section
namespace ChangeOfWeight
namespace GenericityElement
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : FramedDeformation.GlobalLiftingData l E Rank.r} {Q : ℕ → FramedDeformation.TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp)

def geOf (iw : Prop) (dl : MvPolynomial b.LocalRingAtRank.IwahoriDoubleCoset₃ (OE E)) : Tr b :=
  if iw then 1 else eval₂ ((b.𝒜.𝔇.alg l).comp (algebraMap (OE E) b.A.R)) (b.𝒜.𝔇.utT l) dl

set_option maxHeartbeats 1000000 in
theorem geOf_z (iw : Prop) (dl : MvPolynomial b.LocalRingAtRank.IwahoriDoubleCoset₃ (OE E)) (z : Tr b →+* Ql l) (hz : Lin b z) (h : ¬ iw) :
    z (geOf b iw dl) = eval₂ (algebraMap (OE E) (Ql l)) (fun t => z (b.𝒜.𝔇.utT l t)) dl := by
  rw [geOf, if_neg h]
  exact IwahoriOrHyperspecialLevel.map_mvPolynomial_eval_eq_eval_algebraMap z ((b.𝒜.𝔇.alg l).comp (algebraMap (OE E) b.A.R)) (fun o => hz o) _ _

set_option maxHeartbeats 1000000 in
theorem geOf_ne (iw : Prop) (lam : b.LocalRingAtRank.Emb → Fin b.LocalRingAtRank.m → ℤ) (dl : MvPolynomial b.LocalRingAtRank.IwahoriDoubleCoset₃ (OE E))
    (hdl : letI := b.kA.lr; ∀ val : b.LocalRingAtRank.IwahoriDoubleCoset₃ → Ql l, eval₂ (algebraMap (OE E) (Ql l)) val dl ≠ 0 ↔ IsGenericOperatorValues b.W lam val)
    (z : Tr b →+* Ql l) (hz : Lin b z) (hg : letI := b.kA.lr; iw ∨ IsGenericOperatorValues b.W lam fun t => z (b.𝒜.𝔇.utT l t)) :
    z (geOf b iw dl) ≠ 0 := by
  by_cases h : iw
  · rw [geOf, if_pos h, map_one]
    exact one_ne_zero
  · rw [geOf_z b iw dl z hz h]
    exact (hdl _).2 (hg.resolve_left h)

set_option maxHeartbeats 1000000 in
theorem exists_finI_and_intP_of_finite (fd : FiniteDimensional ℚ_[l] E) (M : ProfiniteCoefficientModule b.A.R b.LocalRingAtRank.IwahoriTorusMonoid) (hM : Module.Finite b.A.R M.X) :
    ∃ I₀ : Ideal (Tr b), IsFiniteKilledBy b.𝒜.𝒦₀ I₀ M ∧ ChangeOfWeight.QuotientIntegralAwayFrom (b.𝒜.𝔇.alg l) I₀ l := by
  haveI : IsNoetherianRing b.A.R := b.kA.noeth
  have hfin : Finite (b.A.R ⧸ maximalIdeal b.A.R) := by
    have := PolarisedDeformation.ca2.fin_pow fd b.A 1
    rwa [pow_one] at this
  obtain ⟨I₀, hFI, hIP⟩ := coefficientFiniteIdeal_holds fin0Holds plainLimit_finite_holds anchored_killing_holds b.A.R b.LocalRingAtRank.IwahoriTorusMonoid b.LocalRingAtRank.IwahoriDoubleCoset₃ b.U b.𝒜.𝔇 l
    Fact.out hfin b.A.complete b.A.R (RingHom.id _) b.𝒜.𝒦₀ M b.𝒜.anchor₀ hM
    (fun x => ⟨x, fun v => by rw [RingHom.id_apply, sub_self, zero_smul]⟩)
  rw [RingHom.comp_id] at hIP
  exact ⟨I₀, hFI, hIP⟩

end
end GenericityElement
end ChangeOfWeight
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ prodGL)
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps ChangeOfWeight.WeightDictionary

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight
namespace GenericityBaseCase
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp)

set_option maxHeartbeats 1600000 in
theorem base (hDens : T.LinearPointsDense) (hLink : T.WtLink) (hOcc : T.EndOccurrenceAtEtaZero) (hNak : T.PatchedNakayama) (hCmp : T.CmpOf) (hO0 : T.PatchedFibreOccurrence)
    (hOU : T.SupportToBaseSystem) (hTop : NormFunctor.TopFin) (hDlp : CharpolyCoefficientIndex.DlpEx) (hWL : CharpolyCoefficientIndex.WtLat) (hKH : CharpolyCoefficientIndex.KillingIwahoriToHyperspecial) (hKI : CharpolyCoefficientIndex.KillingIwahoriToIwahori)
    (hIH : T.IwahoriHyperspecialComparison) (hSE : T.StdExt) (hSL : T.StdLat)
    (ϖ : OE E) (bb N : ℕ) (A₀ : CompleteNoetherianLocalAlgebra E) (t : A₀.R) (jΛ : Λp.R →ₐ[OE E] A₀.R ⧸ FramedDeformation.spanAlgebraMapPow ϖ N A₀.R)
    (ι : Ql l ≃+* ℂ) (R : Rep Rank.r (Ol l)) (ν : HodgeTateWeightFamily l) (E₀ : Fld) (iw : Prop) (B₀ : ℕ) (R' : Rep Rank.r (Ol l))
    (rad : ℝ → ℝ) (K0 : Fld) (fd : FiniteDimensional ℚ_[l] E) (lv : b.TaylorWilesLevelConditions E₀) (lo : b.OkA ϖ iw B₀) (pl : b.PatchedComplexLaws ϖ)
    (hk : b.HeckeIdealLaws iw R' rad K0) (hinv : HodgeTateGaloisInvariant L ν)
    (hlev : ∀ {X : Type} (A B : X), (J = PatchingLocalRings.iwahoriLevelAbove l J ∧ (if iw then A else B) = A) ∨
      (J = ReciprocityAssembly.A.hyperspecialAtResidueCharLevel l (PatchingLocalRings.iwahoriLevelAbove l J) ∧ (if iw then A else B) = B))
    (aL : (Level.triv (OE E) (levelAwayFromPrime l J)).Act (MvPolynomial (IxS Rank.r S) (OE E))) (hsL : IsSys aL (sphericalHeckeMultiset Rank.r S))
    (aC : (Level.triv ℂ (prodGL J)).Act (MvPolynomial (IxS Rank.r S) ℂ)) (hsC : IsSys aC (sphericalHeckeMultiset Rank.r S))
    (hsph : ∀ x : IxS Rank.r S, AutomorphicCohomology.ActsAsSphericalHeckeOperator aC x.1.1 (x.2.val + 1) (X x))
    (lam : Dom b) (a : Fin r → ℕ) (hw : HasHodgeTateWeightsAt b lam ν)
    (hFr : letI := b.kA.lr; ∀ i : IxS Rank.r S, i.1.1 ∈ heckeComparisonPlaces₂ l b.cP E₀ L →
      ∃ (c : ∀ n, b.𝒬.I n) (x : ∀ n, b.𝒬.WeylInvariantLevelRing (maximalIdeal (PS E (q + r + 1))) n),
        (∀ᶠ n in (b.U : Filter ℕ), b.ix n (c n) = (i.1.1, i.2.val + 1, true) ∧ x n = b.𝒬.tW _ n (X (c n))) ∧
        (i.2.val = 0 → ∀ z : Tr b →+* Ql l, (b.F ϖ bb N A₀ t jΛ).HeckeGaloisLinkedPlain b.GaloisSubsetSequence z (OPt.pt b.ξR) → ∀ P φ, TameTaylorWilesSystems.Ov i.1.1 P →
          IsFrob L P φ → (gen R φ⁻¹).val.trace = z (CharpolyCoefficientIndex.thR b.W x))) :
    letI := b.kA.lr
    ∃ ge : Tr b, (∀ z : Tr b →+* Ql l, Lin b z → (iw ∨ IsGenericOperatorValues b.W lam.1 fun t => z (b.𝒜.𝔇.utT l t)) → z ge ≠ 0) ∧
      WeightChangeData.EndIn (b.F ϖ bb N A₀ t jΛ) b.GaloisSubsetSequence (b.Vμ (lam, a, true)) ge b.ξR L ι R ν J S E₀ b.cP := by
  have hr : 0 < Rank.r := Rank.pos
  obtain ⟨dl, hdl⟩ := @hDlp _ l _ E L _ _ q b.U b.Λ b.𝒬 (PatchingLocalRings.iwahoriLevelAbove l J) (q + r + 1) b.kA.lr b.O' b.lO b.aO
    b.LocalRingAtRank b.𝒜.𝔇 b.W lam.1
  obtain ⟨Tw⟩ := @TwinDatumConstruction.nonempty_twD_of_twin _ l _ E L _ _ q b.U b.Λ b.𝒬 (PatchingLocalRings.iwahoriLevelAbove l J) (q + r + 1) b.kA.lr b.O' b.LocalRingAtRank b.𝒜.𝔇 b.W
    _ _ _ _ hk.twin
  obtain ⟨d, Wm, ρC, wt, V₂, hIsWt, hLat, hLatV, hLnk, hwt⟩ :=
    FinitenessAndLattice.lat_of b hWL hSE hSL ι ϖ iw B₀ fd lo pl hlev Tw lam a
  have hHT := hLink b ι ϖ lam ν wt pl hinv hw hwt
  have hVf := @FinitenessAndLattice.fin_of _ l _ E L _ _ q b.U b.Λ b.𝒬 (PatchingLocalRings.iwahoriLevelAbove l J) (q + r + 1) b.kA.lr b.O' b.lO b.aO b.LocalRingAtRank b.𝒜.𝔇
    b.W J _ Tw lam.1 (b.Vμ (lam, a, true)) V₂ _ d Wm hLnk hLatV
  obtain ⟨I₀, hFI, hIP⟩ := GenericityElement.exists_finI_and_intP_of_finite b fd (b.Vμ (lam, a, true)) hVf
  refine ⟨GenericityElement.geOf b iw dl, fun z hz hg => GenericityElement.geOf_ne b iw lam.1 dl hdl z hz hg, ?_⟩
  refine HeckeAnnihilator.endIn_of b ϖ bb N A₀ t jΛ ι R ν E₀ b.cP (b.Vμ (lam, a, true)) (GenericityElement.geOf b iw dl) fd hr lv.good.1
    Tw Wm ρC wt V₂ hIsWt hLat hHT aL hsL aC hsC hsph I₀ hFI hIP hDens (SupportAndUnits.unit_l b.𝒜.𝔇 l) ?_ ?_ hFr
  · intro j z h1 h2 h3
    refine @AnnihilationCriterion.killsPatchedAnnihilator_of_iwahori_or_generic _ l _ E L _ _ q b.U b.Λ b.𝒬 (PatchingLocalRings.iwahoriLevelAbove l J) (q + r + 1) b.kA.lr b.O' b.lO b.aO b.LocalRingAtRank b.𝒜.𝔇
      hKH hKI hIH b.W J iw Tw lam.1 lam.2 (b.Vμ (lam, a, true)) V₂ hLnk b.𝒜.𝒦₀ b.𝒜.anchor₀ j z fd hr hk.idl lo.alg
      h2 h1 ?_
    by_cases h : iw
    · exact Or.inl h
    · rw [GenericityElement.geOf_z b iw dl z h1 h] at h3
      exact Or.inr ((hdl _).1 h3)
  · intro z h1 h2 h3
    exact hOcc hNak hCmp hO0 hOU hTop b ι E₀ ϖ iw B₀ R' rad K0 Tw a d Wm V₂ aL z fd lv lo hk hsL hLatV h1 h2 h3

end
end GenericityBaseCase
end ChangeOfWeight
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ prodGL)
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps ChangeOfWeight.WeightDictionary

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight
namespace T

set_option maxHeartbeats 1600000 in
theorem endAtBOf_holds : ChangeOfWeight.T.EndAtBOf := by
  intro hDens hLink hOcc hFr hNak hCmp hO0 hOU hTop hSys hDlp hWL hKH hKI hIH hSE hSL
  intro L _ _ n₀ mC l _ ι E I r b hb lam a hw
  letI := I.rk
  obtain ⟨hAL, aC, hsC, hsph⟩ := hSys L (n₀ * mC) l ι I.rk.pos I.J I.S hb.lv.good.1
  obtain ⟨aL, hsL⟩ := hAL (OE E)
  exact @GenericityBaseCase.base I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b hDens hLink hOcc hNak hCmp hO0 hOU hTop hDlp hWL
    hKH hKI hIH hSE hSL I.ϖ I.b I.N I.A I.t I.j ι I.R I.ν I.E₀ I.iw I.A₀ I.R' (I.rad I.δ₀) I.K0 I.top.ok.fd
    hb.lv hb.lo hb.pl hb.hk I.inv.1 (fun A B => IwahoriOrHyperspecialLevel.lev_or I A B) aL hsL aC hsC hsph lam a hw (hFr I b hb)

end T
end ChangeOfWeight

end
end
