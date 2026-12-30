import Gln.Reciprocity.RegularWeight.Families.InitialPoint.CompleteLocalRings
import Gln.Reciprocity.RegularWeight.Families.Patching.ActionThroughSubring
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Gln.Reciprocity.RegularWeight.Families.Patching.MonomialReduction
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.StandardReduction
import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.LatticeFiniteness
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.UltraproductPowers
import Gln.Reciprocity.RegularWeight.Families.Patching.UltraproductAnnihilation
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)

noncomputable section
namespace ChangeOfWeight.StandardFibreOccurrence

theorem finAt_ge [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L]
    (ι : Ql l ≃+* ℂ) (hTF : NormFunctor.TopFin) (J' : LvJ L Rank.r) (S : Finset (AdelicSymplecticBasics.Pl L)) {d : ℕ}
    (Wm : levelArithmeticSubgroup l J' →* Matrix (Fin d) (Fin d) (OE E)) (hm : 0 < Rank.r) (good : IsHyperspecialOutsideLevel l J' S)
    (fd : FiniteDimensional ℚ_[l] E) :
    ∀ D' ≥ Rank.r ^ 2 * Module.finrank ℚ L, FinAt E (arithmeticSubgroupEmbedding l J') Wm (levelAwayFromPrime l J') D' := by
  intro D' hD j
  have h := hTF L Rank.r l ι hm J' S E d Wm (levelAwayFromPrime l J') good fd le_rfl ⟨J', good.lev, le_rfl⟩ j
  refine ⟨h.1, fun hj => h.2 (lt_of_le_of_lt ?_ hj)⟩
  have h1 := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank L
  have h2 : Fintype.card (AutomorphicRepresentationsGL.CP L) = NumberField.InfinitePlace.nrComplexPlaces L := by
    unfold NumberField.InfinitePlace.nrComplexPlaces; convert rfl
  have h3 : Fintype.card (AutomorphicRepresentationsGL.CP L) ≤ Module.finrank ℚ L := by omega
  calc Fintype.card (AutomorphicRepresentationsGL.CP L) * Rank.r ^ 2 - 1 ≤ Fintype.card (AutomorphicRepresentationsGL.CP L) * Rank.r ^ 2 := Nat.sub_le _ _
    _ ≤ Module.finrank ℚ L * Rank.r ^ 2 := Nat.mul_le_mul_right _ h3
    _ = Rank.r ^ 2 * Module.finrank ℚ L := mul_comm _ _
    _ ≤ D' := hD

theorem killerComparison_concrete [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
    {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ}
    [iL : IsLocalRing (PS E hA)] [iN : IsNoetherianRing (PS E hA)] {O' : Subring E} {LB : LocalDataAtP O'}
    {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U} (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (S : Finset (AdelicSymplecticBasics.Pl L))
    (ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool) {d : ℕ} (Wm : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E))
    (f : PS E hA →ₐ[OE E] OE E) (V : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) (eV : V.X ≃+ (Fin d → OE E))
    (a₀ : (Level.triv (OE E) (levelAwayFromPrime l J)).Act (MvPolynomial (IxS Rank.r S) (OE E)))
    (β : ∀ n, MvPolynomial (𝒬.I n ⊕ Fin q × Fin Rank.r) (OE E) →+* 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n)
    (dn : ∀ n, 𝒬.I n ⊕ Fin q × Fin Rank.r → IxS Rank.r S) (𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid))
    (hfd : FiniteDimensional ℚ_[l] E) (hm : 0 < Rank.r) (hU : (U : Filter ℕ) ≤ atTop) (good : IsHyperspecialOutsideLevel l J S)
    (generalLinearData : GeneralLinearGlobalData 𝒬 J ix) (hsys : IsSys a₀ (sphericalHeckeMultiset Rank.r S))
    (hfin : ∀ D ≥ Rank.r ^ 2 * Module.finrank ℚ L, FinAt E (arithmeticSubgroupEmbedding l J) Wm (levelAwayFromPrime l J) D)
    (hfη : ∀ a, f (W.η a) = 0) (heV : ∀ x v, eV (x • v) = f x • eV v)
    (hF : ∀ i, V.F i = maximalIdeal (PS E hA) ^ i • ⊤)
    (hact : ∀ (γ : levelArithmeticSubgroup l J) (h : W.j (rationalToAdelicGL₅ L Rank.r γ) ∈ W.P.Δ) x, eV (V.act (W.e ⟨_, h⟩) x) = (Wm γ).mulVec (eV x))
    (hβ : ∀ n, (∀ o, InvariantRing.val _ _ (β n (C o)) = 𝒬.o _ n (algebraMap (OE E) (PS E hA) o)) ∧
      (∀ a, β n (X (Sum.inl a)) = 𝒬.tW _ n (X a) ∧
        ix n a = ((dn n (Sum.inl a)).1.1, (dn n (Sum.inl a)).2.val + 1, true)) ∧
      ∀ v : Fin q × Fin Rank.r, 𝒬.IsElementarySymmetricInvariant _ n v.1 (v.2.val + 1) (β n (X (Sum.inr v))) ∧
        (dn n (Sum.inr v)).1.1 = Λ.w n v.1 ∧ (dn n (Sum.inr v)).2 = v.2)
    (fin : Finite (PS E hA ⧸ maximalIdeal (PS E hA))) (cpl : IsAdicComplete (maximalIdeal (PS E hA)) (PS E hA))
    (anc : IsAnchoredToPlainComplexes 𝔇 l 𝒦) :
    KillerComparison 𝒦 V ((𝔇.alg l).comp (algebraMap (OE E) (PS E hA))) a₀ (arithmeticSubgroupEmbedding l J) Wm U
      (fun n => MvPolynomial (𝒬.I n ⊕ Fin q × Fin Rank.r) (OE E)) (fun n => (rename (dn n)).toRingHom)
      (piConstPolynomial (OE E) fun n => 𝒬.I n ⊕ Fin q × Fin Rank.r) (upP 𝔇 l W.φ β) :=
  KillingAfterLocalization.cmpOfHolds occurrence_base_holds plainLimit_finite_holds l E L Rank.r q d hA U Λ 𝒬 J S ix W.η W.Pk _ _ _ W.j W.P W.e 𝔇 W.φ W.ε Wm f V eV
    a₀ β dn 𝒦 hfd hm hU good generalLinearData W.generalLinearAtP₂ W.pat hsys hfin hfη heV hF hact hβ fin cpl anc

end ChangeOfWeight.StandardFibreOccurrence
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
namespace ChangeOfWeight.StandardFibreOccurrence
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}

theorem fη (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp) {ι : Ql l ≃+* ℂ} {R' : Rep Rank.r (Ol l)}
    {π' : AutomorphicRepresentationsGL.Cusp L (Fin Rank.r)} {wt' : (L →+* ℂ) → Fin Rank.r → ℤ} {E₀ K0 : Fld} {rad : ℝ → ℝ} {lam : Dom b}
    (hB : InitialPointExistence.InitialPointHypotheses b x ι R' π' wt' E₀ K0 rad lam) (f : b.A.R →ₐ[OE E] OE E) (hf : f.comp b.sA = InitialPointExistence.aug b) (i : Fin q) :
    f (b.W.η i) = 0 :=
  (congrArg f ((hB.okH.eta i).1.trans (hB.okA.sA i).symm)).trans
    ((congrArg (fun g : b.kS.A.R →ₐ[OE E] OE E => g (MvPowerSeries.X i)) hf).trans
      ((congrArg b.ξs (hB.sZ i)).trans (hB.xs.2 i 0)))

theorem cmp_at (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp) {ι : Ql l ≃+* ℂ} {R' : Rep Rank.r (Ol l)}
    {π' : AutomorphicRepresentationsGL.Cusp L (Fin Rank.r)} {wt' : (L →+* ℂ) → Fin Rank.r → ℤ} {E₀ K0 : Fld} {rad : ℝ → ℝ} {lam : Dom b}
    (hB : InitialPointExistence.InitialPointHypotheses b x ι R' π' wt' E₀ K0 rad lam) (hTF : NormFunctor.TopFin) (hm : 0 < Rank.r) {d : ℕ}
    (Wm : levelArithmeticSubgroup l (iwahoriLevelAbove l J) →* Matrix (Fin d) (Fin d) (OE E)) (f : b.A.R →ₐ[OE E] OE E)
    (M₀ : ProfiniteCoefficientModule b.A.R b.LocalRingAtRank.IwahoriTorusMonoid) (eV : M₀.X ≃+ (Fin d → OE E))
    (a₀ : (Level.triv (OE E) (levelAwayFromPrime l (iwahoriLevelAbove l J))).Act (MvPolynomial (IxS Rank.r S) (OE E)))
    (hsys : IsSys a₀ (sphericalHeckeMultiset Rank.r S)) (hf : f.comp b.sA = InitialPointExistence.aug b) (heV : ∀ y v, eV (y • v) = f y • eV v)
    (hF : ∀ i, M₀.F i = maximalIdeal b.A.R ^ i • ⊤)
    (hact : letI := b.kA.lr
      ∀ (γ : levelArithmeticSubgroup l (iwahoriLevelAbove l J)) (h : b.W.j (ArithmeticGroupCohomology.rationalToAdelicGL₅ L Rank.r γ) ∈ b.W.P.Δ) v,
        eV (M₀.act (b.W.e ⟨_, h⟩) v) = (Wm γ).mulVec (eV v))
    (fin : Finite (b.A.R ⧸ maximalIdeal b.A.R)) :
    KillerComparison b.𝒜.𝒦₀ M₀ ((b.𝒜.𝔇.alg l).comp (algebraMap (OE E) b.A.R)) a₀ (arithmeticSubgroupEmbedding l (iwahoriLevelAbove l J)) Wm b.U
      (fun n => MvPolynomial (b.𝒬.I n ⊕ Fin q × Fin Rank.r) (OE E)) (fun n => (rename (dn b hB.okL n)).toRingHom)
      (piConstPolynomial (OE E) fun n => b.𝒬.I n ⊕ Fin q × Fin Rank.r) (upP b.𝒜.𝔇 l b.W.φ (bt b)) :=
  killerComparison_concrete (iL := b.kA.lr) (iN := b.kA.noeth) b.W S b.ix Wm f M₀ eV a₀ (bt b) (dn b hB.okL) b.𝒜.𝒦₀ hB.need.A.fd hm
    hB.okL.free hB.okL.good.2 hB.okL.generalLinearData.1 hsys (finAt_ge ι hTF (iwahoriLevelAbove l J) S Wm hm hB.okL.good.2 hB.need.A.fd)
    (fη b x hB f hf) heV hF hact (fun n => isE_bt_X_inr_and_dn_eq b hB.okL hB.okH n) fin b.kA.complete b.𝒜.anchor₀

end ChangeOfWeight.StandardFibreOccurrence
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
namespace ChangeOfWeight.StandardFibreOccurrence
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}

open ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn ChangeOfWeight.LoCm ChangeOfWeight.MinorMonomialLattice PhiModuleTheory.D in
theorem std_at (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp) (lam : Dom b) (a : Fin r → ℕ) (hN : Need b x)
    (rs : InitialPointExistence.InitialPointRings b x a) :
    Module.Finite b.A.R (b.Vμ (lam, a, true)).X ∧
      ∀ y : b.A.R, ∃ s : b.kS.A.R, ∀ v : (b.Vμ (lam, a, true)).X, (y - b.sA s) • v = 0 := by
  have := b.hL.pid
  letI : Fintype b.LocalRingAtRank.Emb := b.LocalRingAtRank.ft
  obtain ⟨n, hn⟩ := ChangeOfWeight.StandardClassicalModule.basis_ex b.LocalRingAtRank b.s lam.1 Finset.univ
  have h := KillingAfterLocalization.stdPhiHolds E b.O' b.LocalRingAtRank b.s b.ϖ' b.hL lam.1 lam.2 b.A.R (Iμ b x a true) (b.Vμ (lam, a, true)) n
    b.kS.A.R (b.sA : b.kS.A.R →+* b.A.R) hn (hN.A.std (lam, a, true)) rs.bij
  exact ⟨h.1, h.2.1⟩

theorem fib_at (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp) {ι : Ql l ≃+* ℂ} {R' : Rep Rank.r (Ol l)}
    {π' : AutomorphicRepresentationsGL.Cusp L (Fin Rank.r)} {wt' : (L →+* ℂ) → Fin Rank.r → ℤ} {E₀ K0 : Fld} {rad : ℝ → ℝ} {lam : Dom b}
    {a : Fin r → ℕ} (hB : InitialPointExistence.InitialPointHypotheses b x ι R' π' wt' E₀ K0 rad lam) (rs : InitialPointExistence.InitialPointRings b x a) (hTF : NormFunctor.TopFin)
    (hm : 0 < Rank.r) {d : ℕ}
    (Wm : levelArithmeticSubgroup l (iwahoriLevelAbove l J) →* Matrix (Fin d) (Fin d) (OE E)) (f : b.A.R →ₐ[OE E] OE E)
    (M₀ : ProfiniteCoefficientModule b.A.R b.LocalRingAtRank.IwahoriTorusMonoid) (eV : M₀.X ≃+ (Fin d → OE E))
    (a₀ : (Level.triv (OE E) (levelAwayFromPrime l (iwahoriLevelAbove l J))).Act (MvPolynomial (IxS Rank.r S) (OE E)))
    (hsys : IsSys a₀ (sphericalHeckeMultiset Rank.r S)) (hf : f.comp b.sA = InitialPointExistence.aug b) (heV : ∀ y v, eV (y • v) = f y • eV v)
    (hF : ∀ i, M₀.F i = maximalIdeal b.A.R ^ i • ⊤)
    (hact : letI := b.kA.lr
      ∀ (γ : levelArithmeticSubgroup l (iwahoriLevelAbove l J)) (h : b.W.j (ArithmeticGroupCohomology.rationalToAdelicGL₅ L Rank.r γ) ∈ b.W.P.Δ) v,
        eV (M₀.act (b.W.e ⟨_, h⟩) v) = (Wm γ).mulVec (eV v))
    (hred : RedBy ((RingHom.ker (InitialPointExistence.aug b)).map b.sA) (b.Vμ (lam, a, true)) M₀) :
    (∃ I₀, IsFiniteKilledBy (InitialPointExistence.InitialSetting b x lam a).𝒜.𝒦 I₀ ((InitialPointExistence.InitialSetting b x lam a).Phi (maximalIdeal b.A.R)
        (ModuleCat.of b.kS.A.R (b.kS.A.R ⧸ RingHom.ker (InitialPointExistence.aug b)))) ∧ QuotientIntegralAwayFrom (InitialPointExistence.InitialSetting b x lam a).ιS I₀ l) ∧
    (∀ s ∈ RingHom.ker (InitialPointExistence.aug b), Kills (InitialPointExistence.InitialSetting b x lam a).𝒜.𝒦 ((InitialPointExistence.InitialSetting b x lam a).ιS s)
      ((InitialPointExistence.InitialSetting b x lam a).Phi (maximalIdeal b.A.R) (ModuleCat.of b.kS.A.R (b.kS.A.R ⧸ RingHom.ker (InitialPointExistence.aug b))))) ∧
    KillerComparison (InitialPointExistence.InitialSetting b x lam a).𝒜.𝒦
      ((InitialPointExistence.InitialSetting b x lam a).Phi (maximalIdeal b.A.R) (ModuleCat.of b.kS.A.R (b.kS.A.R ⧸ RingHom.ker (InitialPointExistence.aug b))))
      ((InitialPointExistence.InitialSetting b x lam a).ιS.comp (algebraMap (OE E) b.kS.A.R)) a₀ (arithmeticSubgroupEmbedding l (iwahoriLevelAbove l J)) Wm b.U
      (fun n => MvPolynomial (b.𝒬.I n ⊕ Fin q × Fin Rank.r) (OE E)) (fun n => (rename (dn b hB.okL n)).toRingHom)
      (piConstPolynomial (OE E) fun n => b.𝒬.I n ⊕ Fin q × Fin Rank.r) (upP b.𝒜.𝔇 l b.W.φ (bt b)) :=
  have st := std_at b x lam a hB.need rs
  have _ : IsNoetherianRing b.A.R := b.kA.noeth
  KillingAfterLocalization.cmpFibHolds tensor_quotient_finite_holds coefficientFiniteIdeal_holds fin0Holds plainLimit_finite_holds anchored_killing_holds (InitialPointExistence.InitialSetting b x lam a) (InitialPointExistence.aug b) M₀ a₀
    (arithmeticSubgroupEmbedding l (iwahoriLevelAbove l J)) Wm (fun n => MvPolynomial (b.𝒬.I n ⊕ Fin q × Fin Rank.r) (OE E))
    (fun n => (rename (dn b hB.okL n)).toRingHom) (piConstPolynomial (OE E) fun n => b.𝒬.I n ⊕ Fin q × Fin Rank.r)
    (upP b.𝒜.𝔇 l b.W.φ (bt b)) b.𝒜.anchor₀ (fun a c d h => (hB.okH.k0.2.1 a c d).2 h) rs.fin b.kA.complete st.1 st.2
    hred hF (cmp_at b x hB hTF hm Wm f M₀ eV a₀ hsys hf heV hF hact rs.fin)

end ChangeOfWeight.StandardFibreOccurrence
end
end
