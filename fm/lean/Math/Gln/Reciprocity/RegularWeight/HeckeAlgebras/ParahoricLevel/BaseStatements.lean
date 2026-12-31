import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.FrobeniusFlagRoots
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.EndpointStatements
import Gln.Reciprocity.RegularWeight.Families.WeightChange.StepData
import Gln.Reciprocity.RegularWeight.Statements.ChangeOfWeight.DatumExistence
import Gln.Reciprocity.RegularWeight.Families.GenericRoots.ClassicalWeightFiniteness
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.PermutationPath
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.TaylorWilesPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.Main
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ prodGL)
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
open ChangeOfWeight ChangeOfWeight.T ChangeOfWeight.WeightDictionary ChangeOfWeight.WeightChangeData
noncomputable section
namespace SemistableCompatibility.ParahoricLifting
section
variable {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}
def RwOf (L : Fld) [NumberField L] {N : ℕ} (row : Ideal Zb → SymplecticTransfer.Blocks N) (rw : AdelicSymplecticBasics.Pl L → SymplecticTransfer.Blocks N) : Prop :=
  ∀ w P, TameTaylorWilesSystems.Ov w P → rw w = row P
def StepsInRowOrder (I : PatchingInputRecord L n₀ mC l ι E) {r : ℕ} (b : I.Base r)
    (T : StD (n₀ := n₀) (mC := mC) (@WeightChangeBaseData.Pd I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b) E I.Ks)
    (rw : AdelicSymplecticBasics.Pl L → SymplecticTransfer.Blocks (n₀ * mC)) : Prop :=
  letI := I.rk; letI := b.kA.lr
  ∀ v, RowAt (rw (b.W.pa (b.Cp.pv v))) (T.S v)
end
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
def AtAny (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp) (R : WeightChangeLocalGaloisData b) : Prop :=
  ∀ (e : Fin 2) (c' : ℕ) (ξ : OPt b.Z.R) (z : Tr b →+* Ql l), x.cm ≤ c' → ξ.comp b.Z.f = (R.dg e).comp R.ιR →
    (PlainSetting b x).Near x.p₀ c' ξ → (PlainSetting b x).HeckeGaloisLinkedPlain b.GaloisSubsetSequence z (OPt.pt ξ) → (∀ t, z (b.𝒜.𝔇.utT l t) ∈ E) →
    b.𝒜.𝒦₀.Sup (RingHom.ker z) (R.EndCoefficientVariant e) →
    ((PlainSetting b x).upd (R.EndCoefficientVariant e) D.J c' x.dF 1).At (fun _ => 1) Q b.GaloisSubsetSequence x.c₀ x.hc b.aG x.ε₀ z ξ x.p₀
end
namespace T
def EndpointOccurrence : Prop := PatchedNakayama → CmpOf → PatchedFibreOccurrence → SupportToBaseSystem → NormFunctor.TopFin → ∀ [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld}
  [NumberField L] [IsCMField L] {q : ℕ} {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r}
  {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E} (b : WeightChangeBaseData E L D Q J S r Λp) (ι : Ql l ≃+* ℂ) (E₀ : Fld) (ϖ : OE E)
  (iw : Prop) (A₀ : ℕ) (R' : Rep Rank.r (Ol l)) (rad : ℝ → ℝ) (K0 : Fld) (J' : LvJ L Rank.r) (K' : letI := b.kA.lr; Subgroup (b.W.LA.G Rank.r))
  (T : letI := b.kA.lr; CharpolyCoefficientIndex.AuxiliaryLevelData b.W J' K') (a : Fin r → ℕ) (d : ℕ)
  (Wm : levelArithmeticSubgroup l J' →* Matrix (Fin d) (Fin d) (OE E)) (V₂ : ProfiniteCoefficientModule (PS E (q + r + 1)) T.P.Δ)
  (a₀ : (Level.triv (OE E) (levelAwayFromPrime l J')).Act (MvPolynomial (IxS Rank.r S) (OE E))) (z : Tr b →+* Ql l),
  letI := b.kA.lr
  FiniteDimensional ℚ_[l] E → b.TaylorWilesLevelConditions E₀ → b.OkA ϖ iw A₀ → b.HeckeIdealLaws iw R' rad K0 →
  IsHyperspecialOutsideLevel l J' S → (∀ w ∉ UnitaryTraceFormula.ovP L l, J' w = J w) → Twin b.W b.𝒬b b.ιb J' K' → IsSys a₀ (sphericalHeckeMultiset Rank.r S) →
  CharpolyCoefficientIndex.IsReducedLattice T (patchingVariableIdeal q r b.sc a true) Wm V₂ → CharpolyCoefficientIndex.KillsPatchedAnnihilator T V₂ (z.comp (CharpolyCoefficientIndex.thR b.W)) → Lin b z →
  (∀ i k, z (b.𝒜.𝔇.alg l (b.𝒜.η i k)) = 0) →
  ∃ (j : ℕ) (θ : MvPolynomial (IxS Rank.r S) (OE E) →+* Ql l), (∀ o, θ (C o) = o) ∧
    (∀ f, (∀ k, AnnihilatesLatticeCohomology a₀ (arithmeticSubgroupEmbedding l J') Wm (IntegersModMaximalPow E k) j f) → θ f = 0) ∧
    ∀ (i : IxS Rank.r S) (c : ∀ n, b.𝒬.I n) (x : ∀ n, b.𝒬.WeylInvariantLevelRing (maximalIdeal (PS E (q + r + 1))) n),
      (∀ᶠ n in (b.U : Filter ℕ), b.ix n (c n) = (i.1.1, i.2.val + 1, true) ∧ x n = b.𝒬.tW _ n (X (c n))) →
      θ (X i) = z (CharpolyCoefficientIndex.thR b.W x)
def EndAtP : Prop := ∀ {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}
  (I : PatchingInputRecord L n₀ mC l ι E) {r : ℕ} (b : I.Base r) (rw : AdelicSymplecticBasics.Pl L → SymplecticTransfer.Blocks (n₀ * mC)), I.iw → I.PatchingBaseLaws b →
  letI := I.rk; letI := b.kA.lr
  ∀ (lam : Dom b) (a : Fin r → ℕ), HasHodgeTateWeightsAt b lam I.ν →
  ∃ ge : Tr b, (∀ z : Tr b →+* Ql l, Lin b z →
      IsBlockGeneric b.W (fun v => rw (b.W.pa v)) lam.1 (fun t => z (b.𝒜.𝔇.utT l t)) → z ge ≠ 0) ∧
    WeightChangeData.EndIn (I.F b) b.GaloisSubsetSequence (b.Vμ (lam, a, true)) ge b.ξR L ι I.R I.ν (parahoricLevelOver l I.J rw) I.S I.E₀ b.cP
def StDExR : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (n₀ mC l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E : Cf l)
  (I : PatchingInputRecord L n₀ mC l ι E) (row : Ideal Zb → SymplecticTransfer.Blocks (n₀ * mC)) (rw : AdelicSymplecticBasics.Pl L → SymplecticTransfer.Blocks (n₀ * mC)),
  RowInv L row → RwOf L row rw → StepsR I.D I.ϖ I.c I.Ks I.yk I.ν I.ν' row →
  ∃ (e : ℕ) (j₀ : I.D.T → Bool → Qb →+* Ql l), (∃ w : (OE E)ˣ, (l : OE E) = I.ϖ ^ e * w) ∧
    (∀ (P : I.D.T) s, (l : Zb) ∈ P.1 → PadicHodge.Ind (j₀ P s) P.1) ∧ ∀ (r : ℕ) (b : I.Base r), I.Std b e → letI := I.rk
      (∀ v, b.Pd.j v = j₀ (b.eV v).1.1 (b.eV v).2) → ∃ T, WeightChangeCompatibility I b T e ∧ StepsInRowOrder I b T rw
def ReadyR : Prop := ∀ (n₀ mC l : ℕ) [Fact l.Prime] (δ₁ δ₀ : ℝ), 0 < δ₁ → 0 < δ₀ → ∃ ε₁ > (0 : ℝ),
  ∀ (L : Fld) [NumberField L] [IsCMField L] (ι : Ql l ≃+* ℂ) (E : Cf l) (I : PatchingInputRecord L n₀ mC l ι E)
    (row : Ideal Zb → SymplecticTransfer.Blocks (n₀ * mC)) (rw : AdelicSymplecticBasics.Pl L → SymplecticTransfer.Blocks (n₀ * mC)),
  RowInv L row → RwOf L row rw → StepsR I.D I.ϖ I.c I.Ks I.yk I.ν I.ν' row →
  I.δ₁ = δ₁ → I.δ₀ = δ₀ → I.ε₀ ≤ ε₁ → ∃ Y : Dat I, Y.Ready ∧ StepsInRowOrder I Y.b Y.T rw
def RowOrderedGenericUValues : Prop := ∀ {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}
  (I : PatchingInputRecord L n₀ mC l ι E) (Y : Dat I) (rw : AdelicSymplecticBasics.Pl L → SymplecticTransfer.Blocks (n₀ * mC)), Y.Ready → StepsInRowOrder I Y.b Y.T rw →
  letI := I.rk; letI := Y.b.kA.lr
  ∀ (k : Fin I.Ks) (l₀ : Fin Y.r) (R : WeightChangeLocalGaloisData Y.b), k.val + 1 = I.Ks → IsWeightChangeRing I Y.b Y.x Y.T k l₀ R →
  ∃ uR : Y.b.LocalRingAtRank.IwahoriDoubleCoset₃ → Ql l, Relation.ReflTransGen (Y.b.Pd.IsAdjacentSwap (R.lam 1).1) (R.uE 1) uR ∧
    IsBlockGeneric Y.b.W (fun v => rw (Y.b.W.pa v)) (R.lam 1).1 uR ∧ ∀ t, uR t ∈ E
def SwapsPreserveGood : Prop := WeightChangeSteps.T.ForAllWeightChangeBases fun b x => ∀ (lam : Dom b) (a : Fin _ → ℕ),
  (PlainSetting b x).MovesPreserveGood (b.Vμ (lam, a, true)) (b.Pd.IsAdjacentSwap lam.1) x.δ
def EndpointsAtIwahoriLevel : Prop := WeightChangeSteps.T.ForAllWeightChangeBases fun b x => x.iw → ∀ (R : WeightChangeLocalGaloisData b) k, k ≤ x.Kn → R.Ok x k → AtAny b x R
end T
end SemistableCompatibility.ParahoricLifting
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight ChangeOfWeight.T

set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.RowHypothesesVerification

theorem readyR_of (hSm : WeightDescent₂.T.SmallEx) (hP : PreEx) (hS : SemistableCompatibility.ParahoricLifting.T.StDExR) (hB : BaseEx) (hA : NeedAOf) (hH : NeedHOf) (hG : NeedGOf)
    (hE : NeedEOf) : SemistableCompatibility.ParahoricLifting.T.ReadyR := by
  intro n₀ mC l _ δ₁ δ₀ h₁ h₀
  by_cases hm : 0 < n₀ * mC
  swap
  · exact ⟨1, one_pos, fun L _ _ ι E I _ _ _ _ _ _ _ _ => absurd (lt_trans Nat.zero_lt_one I.one_lt) hm⟩
  obtain ⟨εS, hεS, hS'⟩ := hSm l (n₀ * mC) δ₁ δ₀ hm h₁ h₀
  obtain ⟨εA, hεA, hA'⟩ := hA n₀ mC l δ₁ δ₀ h₁ h₀
  obtain ⟨εH, hεH, hH'⟩ := hH n₀ mC l δ₁ δ₀ h₁ h₀
  obtain ⟨εG, hεG, hG'⟩ := hG n₀ mC l δ₁ δ₀ h₁ h₀
  obtain ⟨εE, hεE, hE'⟩ := hE n₀ mC l δ₁ δ₀ h₁ h₀
  obtain ⟨K₀, hK₀, hKδ⟩ := ReciprocityAssembly.NormRankBound.exK l h₀
  refine ⟨min (min (min εA εH) (min εG εE)) (min εS (‖((l : ℕ) : Ql l)‖ ^ K₀)),
    lt_min (lt_min (lt_min hεA hεH) (lt_min hεG hεE)) (lt_min hεS (pow_pos (ReciprocityAssembly.NormRankBound.norm_prime_pos₂ l) _)), ?_⟩
  intro L _ _ ι E I row rw hinv hrw hst hδ₁ hδ₀ hε
  letI := I.rk
  have e0 : I.ε₀ ≤ min (min εA εH) (min εG εE) := hε.trans (min_le_left _ _)
  have e1 : I.ε₀ ≤ min εS (‖((l : ℕ) : Ql l)‖ ^ K₀) := hε.trans (min_le_right _ _)
  have eA : I.ε₀ ≤ εA := e0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have eH : I.ε₀ ≤ εH := e0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have eG : I.ε₀ ≤ εG := e0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have eE : I.ε₀ ≤ εE := e0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have eS : I.ε₀ ≤ εS := e1.trans (min_le_left _ _)
  have eK : I.ε₀ ≤ ‖((l : ℕ) : Ql l)‖ ^ K₀ := e1.trans (min_le_right _ _)
  have hsm : WeightDescent₂.Small I := by
    have h := hS' I.ε₀ I.ε₀pos eS
    rw [← hδ₁, ← hδ₀] at h
    exact h
  obtain ⟨nA, hnA⟩ := hA' L ι E I hδ₁ hδ₀ eA
  obtain ⟨nH, hnH⟩ := hH' L ι E I hδ₁ hδ₀ eH
  obtain ⟨nG, hnG⟩ := hG' L ι E I hδ₁ hδ₀ eG
  obtain ⟨nE, hnE⟩ := hE' L ι E I hδ₁ hδ₀ eE
  obtain ⟨cP, L₁, gd, gs, hpre⟩ := hP L n₀ mC l ι E I
  obtain ⟨e, j₀, hram, hind, hT⟩ := hS L n₀ mC l ι E I row rw hinv hrw hst
  have hfix : ∀ g ∈ ({gd, gs} : Set G), (∀ σ : G, σ * g * σ⁻¹ ∈ Gal L ⊓ Gal I.K0) ∧
      ∀ k, 0 < k → k ≤ n₀ * mC → ‖((l : ℕ) : Ql l)‖ ^ (cP + 1) < ‖AutomorphyLiftingStatement.eps l g ^ (2 * k) - 1‖ := fun g hg =>
    ⟨(hpre.fix g hg).1, fun k hk hk' => (hpre.fix g hg).2 k hk (hk'.trans (ReciprocityAssembly.NormRankBound.rk_le _))⟩
  have hKδ' : ‖((l : ℕ) : Ql l)‖ ^ K₀ < I.δ₀ := by rw [hδ₀]; exact hKδ
  have hε1 : I.ε₀ < 1 := lt_of_le_of_lt eK (pow_lt_one₀ (norm_nonneg _) (ReciprocityAssembly.NormRankBound.norm_prime_lt_one₄ l) (by omega))
  obtain ⟨b, hok, hslow, hs, hsc, hcx, hε₀, hcP, hL₁, hj, hgd, hgs, -⟩ :=
    hB L n₀ mC l ι E I 2 (I.c + 4 + e) (I.ϖ ^ (I.c + 2))
      (fun k => max (max (nA k) (nH k)) (max (nG k) (nE k))) j₀ K₀ cP L₁ gd gs (by omega)
      (ReciprocityAssembly.NormRankBound.scLt I) hind hK₀ hε1 eK hKδ' hpre.c₀ hpre.psi hfix
  have hpre' : I.Pre b.cP b.L₁ gd gs := by rw [hcP, hL₁]; exact hpre
  have hstd : I.Std b e := ⟨hok, le_rfl, hram, ⟨hs.ge, hsc, hcx, hε₀⟩, ⟨gd, gs, hpre', hgd, hgs⟩⟩
  obtain ⟨T, hT', hR⟩ := hT 2 b hstd hj
  have hc : ∀ g ∈ Gal I.D.L, b.cx * g * b.cx⁻¹ ∈ Gal I.D.L := by
    rw [hcx]; exact ReciprocityAssembly.NormRankBound.hcI I
  have sA := hnA 2 b e hc hstd (Classicality.T.SlowGrowthMonotone.slow_mono (fun k => (le_max_left _ _).trans (le_max_left _ _)) hslow)
  have sH := hnH 2 b e hc hstd (Classicality.T.SlowGrowthMonotone.slow_mono (fun k => (le_max_right _ _).trans (le_max_left _ _)) hslow)
  have sG := hnG 2 b e hc hstd (Classicality.T.SlowGrowthMonotone.slow_mono (fun k => (le_max_left _ _).trans (le_max_right _ _)) hslow)
  have sE := hnE 2 b e hc hstd (Classicality.T.SlowGrowthMonotone.slow_mono (fun k => (le_max_right _ _).trans (le_max_right _ _)) hslow)
  exact ⟨⟨2, b, e, hc, T⟩, ⟨hstd, hsm, ⟨sA, sH, sG sA sH⟩, hT', sE sA sH⟩, hR⟩

end SemistableCompatibility.RowHypothesesVerification
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData)
open ChangeOfWeight ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps ChangeOfWeight.WeightChangeData

noncomputable section
namespace SemistableCompatibility.RowSwapEigenvalues

theorem swap_ne {p : ℕ} [Fact p.Prime] {N : ℕ} {q : PadicHodge.Qp p} {x y : Fin N → PadicHodge.Qp p} (h : SemistableCompatibility.SwapPath q x y)
    (hx : ∀ i, x i ≠ 0) : ∀ i, y i ≠ 0 := by
  induction h with
  | refl => exact hx
  | tail _ hs ih =>
    obtain ⟨i, j, -, rfl, -⟩ := hs
    exact fun a => ih _

theorem bet_ne_zero {p : ℕ} [Fact p.Prime] {n₀ m c : ℕ} {St : SemistableCompatibility.WeightChangeStepData p n₀ m} {H : Subgroup (PadicHodge.Γ p)}
    {C : Fin n₀ → PadicHodge.LRep p m} (h : St.Ok H C c) (a : Fin (n₀ * m)) : St.twistedFrobeniusEigenvalue 1 a ≠ 0 := by
  have h1 : St.bθ (St.blk a) ≠ 0 := (h.th (St.blk a)).1.2.2.1
  have h2 := (h.et (n₀ * m) le_rfl).2.2.1
  have h3 := Finset.prod_ne_zero_iff.1 h2 a (Finset.mem_univ a)
  rw [if_pos a.isLt] at h3
  unfold SemistableCompatibility.WeightChangeStepData.twistedFrobeniusEigenvalue
  exact mul_ne_zero h3 (pow_ne_zero _ h1)

theorem swap_mem {p : ℕ} [Fact p.Prime] {N : ℕ} {q : PadicHodge.Qp p} {x y : Fin N → PadicHodge.Qp p} (h : SemistableCompatibility.SwapPath q x y) :
    ∀ a, ∃ c, y a = x c := by
  induction h with
  | refl => exact fun a => ⟨a, rfl⟩
  | tail _ hs ih =>
    obtain ⟨i, j, -, rfl, -⟩ := hs
    exact fun a => ih _

theorem rowOrderedGenericUValues_holds : SemistableCompatibility.ParahoricLifting.T.RowOrderedGenericUValues := by
  intro L _ _ n₀ mC l _ ι E I Y rw hY hrow
  letI := I.rk
  intro k l₀ R hk hRD
  have hok := hY.std.ok
  have hRA : ∀ v, ∃ ρ : Fin (n₀ * mC) → Ql l, SemistableCompatibility.SwapPath ((l : Ql l) ^ Y.b.Pd.f v)
      (fun a => (Y.T.S v k).twistedFrobeniusEigenvalue 1 a ^ Y.b.Pd.f v) (fun a => ρ a ^ Y.b.Pd.f v) ∧
      ∀ a c, a ≠ c → (rw (Y.b.W.pa (Y.b.Cp.pv v))).blk a = (rw (Y.b.W.pa (Y.b.Cp.pv v))).blk c →
        ρ a ^ Y.b.Pd.f v ≠ (l : Ql l) ^ Y.b.Pd.f v * ρ c ^ Y.b.Pd.f v := fun v => by
    have h := hrow v k hk
    obtain ⟨ρ, hρ⟩ := h
    exact ⟨ρ, hρ _ (SemistableCompatibility.ParahoricGenericity.f_pos Y.b v)⟩
  choose ρ hρ1 hρ2 using hRA
  have hα : ∀ v a, (Y.T.S v k).twistedFrobeniusEigenvalue 1 a ^ Y.b.Pd.f v ≠ 0 := fun v a =>
    pow_ne_zero _ (bet_ne_zero ((hY.ring.plc v).1.ok k) a)
  have hα' : ∀ v a, ρ v a ^ Y.b.Pd.f v ≠ 0 := fun v => swap_ne (hρ1 v) (hα v)
  have hO := (hRD.2.2 1).2
  obtain ⟨uR, huR⟩ := ChangeOfWeight.EigenvalueSwapOrdering.ord_exists (Pd := Y.b.Pd) (lam := (R.lam 1).1)
    (α := fun v a => ρ v a ^ Y.b.Pd.f v) hok.pl.pi hok.pl.ex.1 hok.pl.ex.2 (fun _ => 1)
  have hπ : ∀ v, ∀ δ ∈ Y.b.Pd.T v, Y.b.Pd.π v δ ∈ E.toSubfield := fun v δ hδ => by
    rw [Y.b.Cp.π v δ hδ]; exact ((Y.b.LocalRingAtRank.τ (Y.b.Pd.em v δ) Y.b.LocalRingAtRank.ϖp : Y.b.O') : E).2
  have huE : ∀ t, R.uE 1 t ∈ E.toSubfield := fun t => (LocalLiftingRing.mem_coefficientRing_iff.1 (R.dg 1 (R.bR t)).2).1
  have hS : ∀ v a, (Y.T.S v k).twistedFrobeniusEigenvalue 1 a ^ Y.b.Pd.f v ∈ E.toSubfield := fun v a => by
    have hr := (SemistableCompatibility.RefinedEigenvalueRatios.ratio2 Y.b.Pd hO hα v (fun j => Y.b.Pd.tU v j) (fun _ _ => rfl)).2 a.val a.isLt
    have hP : ∀ j : ℕ, (∏ d ∈ Y.b.Pd.T v, Y.b.Pd.π v d ^ PeriodModule.partialWeightSum (fun c : Fin (n₀ * mC) => (R.lam 1).1 (Y.b.Pd.em v d) c.rev) j)
        ∈ E.toSubfield := fun j => prod_mem fun d hd => zpow_mem (hπ v d hd) _
    have h2 := div_mem (mul_mem (pow_mem (pow_mem (natCast_mem E.toSubfield l) (Y.b.Pd.f v)) a.val)
      (mul_mem (huE (Y.b.Pd.tU v (a.val + 1))) (hP (a.val + 1)))) (mul_mem (huE (Y.b.Pd.tU v a.val)) (hP a.val))
    convert h2 using 1
    exact hr.symm
  have hρE : ∀ v a, ρ v a ^ Y.b.Pd.f v ∈ E.toSubfield := fun v a => by
    obtain ⟨c, hc⟩ := swap_mem (hρ1 v) a
    beta_reduce at hc
    have h3 := hS v c
    rw [← hc] at h3
    exact h3
  exact ⟨uR, ChangeOfWeight.swapPath_holds l _ _ _ _ Y.b.Pd _ _ _ _ _ hok.pl.pi hok.pl.tU hok.pl.ex.1 hok.pl.ex.2 hα hρ1 hO huR,
    SemistableCompatibility.ParahoricGenericity.isBlockGeneric_of_no_ratio_eq Y.b (fun v => rw (Y.b.W.pa v)) _ _ _ huR hα' (fun v a c hac hb => hρ2 v a c hac hb),
    fun t => SemistableCompatibility.RefinedEigenvalueRatios.mem_of Y.b.Pd E.toSubfield huR hα' hρE hπ t⟩

end SemistableCompatibility.RowSwapEigenvalues
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation NumberField
open AutomorphicRepresentationsGL (Cusp)
open NormFunctor

set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.RowParahoricFixedVectors
open SemistableCompatibility.ParahoricLifting

def blocksAtPlace (L : Fld) [NumberField L] {N : ℕ} (row : Ideal Zb → SymplecticTransfer.Blocks N) (w : AdelicSymplecticBasics.Pl L) : SymplecticTransfer.Blocks N :=
  if h : ∃ P, TameTaylorWilesSystems.Ov w P then row h.choose else row ⊥

theorem rwOf_blocksAtPlace (L : Fld) [NumberField L] {N : ℕ} (row : Ideal Zb → SymplecticTransfer.Blocks N) (hI : SemistableCompatibility.RowInv L row) :
    RwOf L row (blocksAtPlace L row) := by
  intro w P hov
  have h : ∃ P, TameTaylorWilesSystems.Ov w P := ⟨P, hov⟩
  unfold blocksAtPlace
  rw [dif_pos h]
  have hs := TameTaylorWilesSystems.TaylorWilesLevels.same_of_over h.choose_spec hov
  obtain ⟨g, hg, e⟩ := hs
  rw [e, hI g hg]

theorem ov_pt_place (L : Fld) [NumberField L] (P : Ideal Zb) (hP : P.IsMaximal) : TameTaylorWilesSystems.Ov (PolarisedDeformation.pt L P hP).v P :=
  ⟨hP, rfl⟩

theorem pt_mem_ovP (L : Fld) [NumberField L] (l : ℕ) (P : Ideal Zb) (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) :
    (PolarisedDeformation.pt L P hP).v ∈ UnitaryTraceFormula.ovP L l :=
  (UnitarySimilitudeShimura.Cg.nat_over (⟨P, hP, rfl⟩ : UnitarySimilitudeShimura.Over L (PolarisedDeformation.pt L P hP).v) l).2 hl

theorem fixJ_of_fixJ_parahoricLevelOver {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}
    (I : ChangeOfWeight.PatchingInputRecord L n₀ mC l ι E) (rw : AdelicSymplecticBasics.Pl L → SymplecticTransfer.Blocks (n₀ * mC)) (hiw : I.iw) (π : Cusp L (Fin (n₀ * mC)))
    (h : HasLocalFixedVectors π (parahoricLevelOver l I.J rw)) : HasLocalFixedVectors π I.J := by
  intro w
  obtain ⟨y, hy, f⟩ := h w
  refine ⟨y, hy, fun z hz => f z ?_⟩
  by_cases hw : w ∈ UnitaryTraceFormula.ovP L l
  · have e : I.J w = WeightedShifting.iwahoriOrHyperspecialLevel₂ I.iw (n₀ * mC) w := I.lev w hw
    have e2 : parahoricLevelOver l I.J rw w = AutomorphicTensorProduct.Par w (rw w) := if_pos hw
    rw [e2]
    rw [e] at hz
    unfold WeightedShifting.iwahoriOrHyperspecialLevel₂ at hz
    rw [if_pos hiw] at hz
    exact PolarisedDeformation.kb.iwahori_le_parahoric₃ w (rw w) hz
  · have e2 : parahoricLevelOver l I.J rw w = I.J w := if_neg hw
    rw [e2]
    exact hz

theorem par_of {L : Fld} [NumberField L] {m l : ℕ} (J : LvJ L m) (row : Ideal Zb → SymplecticTransfer.Blocks m)
    (rw : AdelicSymplecticBasics.Pl L → SymplecticTransfer.Blocks m) (hrw : RwOf L row rw) (π : Cusp L (Fin m)) (h : HasLocalFixedVectors π (parahoricLevelOver l J rw)) :
    ∀ (P : Ideal Zb) (hP : P.IsMaximal), (l : Zb) ∈ P →
      AutomorphicRepresentationsGL.Fixes (π.loc (PolarisedDeformation.pt L P hP).v) (AutomorphicTensorProduct.Par _ (row P)) := by
  intro P hP hl
  obtain ⟨y, hy, f⟩ := h (PolarisedDeformation.pt L P hP).v
  refine ⟨y, hy, fun z hz => f z ?_⟩
  have e2 : parahoricLevelOver l J rw (PolarisedDeformation.pt L P hP).v = AutomorphicTensorProduct.Par _ (rw (PolarisedDeformation.pt L P hP).v) := if_pos (pt_mem_ovP L l P hP hl)
  rw [e2, hrw _ P (ov_pt_place L P hP)]
  exact hz

end SemistableCompatibility.RowParahoricFixedVectors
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
namespace SemistableCompatibility.CoefficientRingExistence

theorem ringExL (h₀ : ChangeOfWeight.WeightChangeSteps.T.TauGal) (h1 : ChangeOfWeight.WeightChangeSteps.T.WeightsAndDirectionsExist) (h2 : ChangeOfWeight.WeightChangeSteps.T.RingOf) (h3 : ChangeOfWeight.WeightChangeSteps.T.RingsOf)
    {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}
    (I : ChangeOfWeight.PatchingInputRecord L n₀ mC l ι E) (r : ℕ) (b : I.Base r) (e δ : ℕ) (c₀ : G) hc (ε₀ : ℝ)
    (T : StD (n₀ := n₀) (mC := mC) (@WeightChangeBaseData.Pd I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b) E I.Ks)
    (hA : letI := I.rk; RingAndLocalBaseConditions b (chainNumbersOf I e δ c₀ hc ε₀)) (hR : WeightChangeCompatibility I b T e) :
    letI := I.rk
    ∃ R : Fin ((chainNumbersOf I e δ c₀ hc ε₀).Kn + 1) → WeightChangeLocalGaloisData b, Rings (chainNumbersOf I e δ c₀ hc ε₀) R ∧ (R 0).a = 0 ∧
      ∃ (k' : Fin I.Ks) (l₀ : Fin r), k'.val + 1 = I.Ks ∧ IsWeightChangeRing I b (chainNumbersOf I e δ c₀ hc ε₀) T k' l₀ (R (Fin.last _)) := by
  let _ := I.rk
  have h0 : 0 < r := lt_of_lt_of_le (by omega) hR.two
  obtain ⟨M, hM, hring⟩ := h2 I r b e δ c₀ hc ε₀ T hA hR
  have hp := hR.pos
  have hk : ∀ k : Fin ((chainNumbersOf I e δ c₀ hc ε₀).Kn + 1), k.val < I.Ks := fun k => by
    have := k.2
    change k.val < I.Ks - 1 + 1 at this
    omega
  have ex : ∀ k : Fin ((chainNumbersOf I e δ c₀ hc ε₀).Kn + 1), ∃ R : WeightChangeLocalGaloisData b, R.a = Pi.single (⟨0, h0⟩ : Fin r) k.val ∧
      IsWeightChangeRing I b (chainNumbersOf I e δ c₀ hc ε₀) T ⟨k.val, hk k⟩ ⟨0, h0⟩ R := fun k => by
    obtain ⟨Sv, ν₀, dir, hW⟩ := h1 I r b e δ c₀ hc ε₀ T hA hR (h₀ I r b e δ c₀ hc ε₀ T hA hR) ⟨k.val, hk k⟩ M ⟨0, h0⟩ hM rfl
    exact hring _ _ Sv ν₀ dir _ hW
  choose R hRa hRD using ex
  refine ⟨R, h3 I r b e δ c₀ hc ε₀ T hA hR ⟨0, h0⟩ R fun k k' hk' => ⟨?_, hRa k⟩, ?_,
    ⟨(Fin.last _ : Fin ((chainNumbersOf I e δ c₀ hc ε₀).Kn + 1)).val, hk _⟩, ⟨0, h0⟩, ?_, hRD _⟩
  · have : k' = ⟨k.val, hk k⟩ := Fin.ext hk'
    rw [this]; exact hRD k
  · rw [hRa]; simp
  · show I.Ks - 1 + 1 = I.Ks
    omega

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}

theorem at_ge {b : WeightChangeBaseData E L D Q J S r Λp} {x : Cx D Λp} (R : WeightChangeLocalGaloisData b) (hA : SemistableCompatibility.ParahoricLifting.AtAny b x R) (ge : Tr b)
    (uR : b.LocalRingAtRank.IwahoriDoubleCoset₃ → Ql l) (hUE : ∀ t, uR t ∈ E) (hge : ∀ z : Tr b →+* Ql l, Lin b z → (∀ t, z (b.𝒜.𝔇.utT l t) = uR t) → z ge ≠ 0)
    (ξ : OPt b.Z.R) (z : Tr b →+* Ql l) (hξ : ξ.comp b.Z.f = (R.dg 1).comp R.ιR)
    (hn : (PlainSetting b x).Near x.p₀ x.cm ξ) (hl : (PlainSetting b x).HeckeGaloisLinkedPlain b.GaloisSubsetSequence z (OPt.pt ξ)) (hu : ∀ t, z (b.𝒜.𝔇.utT l t) = uR t)
    (hs : b.𝒜.𝒦₀.Sup (RingHom.ker z) (R.EndCoefficientVariant 1)) :
    ((PlainSetting b x).upd (R.EndCoefficientVariant 1) D.J x.cm x.dF ge).At (fun _ => 1) Q b.GaloisSubsetSequence x.c₀ x.hc b.aG x.ε₀ z ξ x.p₀ := by
  have hEz : ∀ t, z (b.𝒜.𝔇.utT l t) ∈ E := fun t => by rw [hu t]; exact hUE t
  have h := hA 1 x.cm ξ z le_rfl hξ hn hl hEz hs
  have hlin : Lin b z := fun o => by
    have h' := hl.2 (algebraMap (OE E) b.kS.A.R o)
    have e1 : b.sA (algebraMap (OE E) b.kS.A.R o) = algebraMap (OE E) b.A.R o := b.sA.commutes o
    have e2 : OPt.pt ξ (b.sZ (algebraMap (OE E) b.kS.A.R o)) = (o : Ql l) := by
      rw [b.sZ.commutes o]; exact (OPt.pt ξ).commutes o
    exact (congrArg (fun a => z (b.𝒜.𝔇.alg l a)) e1).symm.trans (h'.trans e2)
  obtain ⟨ε, hε, hg⟩ := h.gal
  exact
    { near := h.near, lk := h.lk, zO := h.zO, rig := h.rig, spans := h.spans, reg := h.reg, seed := h.seed,
      frobeniusDensity₆ := h.frobeniusDensity₆, tan := h.tan, gne := hge z hlin hu,
      gal := ⟨ε, hε, fun z' h1 _ h3 h4 => hg z' h1 (by
        show z' 1 ≠ 0
        rw [map_one]; exact one_ne_zero) h3 h4⟩ }
end
end SemistableCompatibility.CoefficientRingExistence
end
end
