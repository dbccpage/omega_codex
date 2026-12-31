import Gln.Reciprocity.RegularWeight.Families.WeightChange.StepData
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.DepthAssociatedPrimes
import Gln.Reciprocity.RegularWeight.Families.Patching.AutomorphicDataStatements
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.EndpointStatements
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.BaseAndSteps
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.FrobeniusTraces
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ prodGL)
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight
namespace WeightDictionary
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp)
def HasHodgeTateWeightsAt (lam : Dom b) (ν : HodgeTateWeightFamily l) : Prop :=
  ∀ v δ, Finset.univ.val.map (b.Pd.hw lam.1 v δ) = ν ((δ : Ql l →+* Ql l).comp (b.Gl.jj v))
def WtIs (ι : Ql l ≃+* ℂ) (lam : Dom b) (wt : (L →+* ℂ) → Fin Rank.r → ℤ) : Prop :=
  ∀ e i, wt ((ι : Ql l →+* ℂ).comp (b.eb e)) i = lam.1 e i
abbrev CompanionBaseAtLevel (iw : Prop) : Type 2 := CharpolyCoefficientIndex.AuxiliaryLevelData b.W J (if iw then b.W.LA.SemilocalIwahoriSubgroup Rank.r else ReciprocityAssembly.A.hyperspecialSubgroup b.W.LA Rank.r)
end
end WeightDictionary
open WeightDictionary
namespace T
def WtLink : Prop := ∀ [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp) (ι : Ql l ≃+* ℂ) (ϖ : OE E) (lam : Dom b) (ν : HodgeTateWeightFamily l) (wt : (L →+* ℂ) → Fin Rank.r → ℤ),
  b.PatchedComplexLaws ϖ → HodgeTateGaloisInvariant L ν → HasHodgeTateWeightsAt b lam ν → WtIs b ι lam wt →
  WeightMatchesHodgeTate ι L (AutomorphyLifting.E.hf Rank.r) ν wt
def WtSeed : Prop := ∀ [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp) (ι : Ql l ≃+* ℂ) (ϖ : OE E) (lam : Dom b) (ν : HodgeTateWeightFamily l) (wt' : (L →+* ℂ) → Fin Rank.r → ℤ)
  (π : AutomorphicRepresentationsGL.Cusp L (Fin Rank.r)), b.PatchedComplexLaws ϖ → HasHodgeTateWeightsAt b lam ν → π.Wt wt' → WeightMatchesHodgeTate ι L (AutomorphyLifting.E.hf Rank.r) ν wt' → WtIs b ι lam wt'
def EndOccurrenceAtEtaZero : Prop := PatchedNakayama → CmpOf → PatchedFibreOccurrence → SupportToBaseSystem → NormFunctor.TopFin → ∀ [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld}
  [NumberField L] [IsCMField L] {q : ℕ} {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r}
  {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E} (b : WeightChangeBaseData E L D Q J S r Λp) (ι : Ql l ≃+* ℂ) (E₀ : Fld) (ϖ : OE E)
  (iw : Prop) (A₀ : ℕ) (R' : Rep Rank.r (Ol l)) (rad : ℝ → ℝ) (K0 : Fld) (T : letI := b.kA.lr; CompanionBaseAtLevel b iw) (a : Fin r → ℕ) (d : ℕ)
  (Wm : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (V₂ : ProfiniteCoefficientModule (PS E (q + r + 1)) T.P.Δ)
  (a₀ : (Level.triv (OE E) (levelAwayFromPrime l J)).Act (MvPolynomial (IxS Rank.r S) (OE E))) (z : Tr b →+* Ql l),
  letI := b.kA.lr
  FiniteDimensional ℚ_[l] E → b.TaylorWilesLevelConditions E₀ → b.OkA ϖ iw A₀ → b.HeckeIdealLaws iw R' rad K0 → IsSys a₀ (sphericalHeckeMultiset Rank.r S) →
  CharpolyCoefficientIndex.IsReducedLattice T (patchingVariableIdeal q r b.sc a true) Wm V₂ → CharpolyCoefficientIndex.KillsPatchedAnnihilator T V₂ (z.comp (CharpolyCoefficientIndex.thR b.W)) → Lin b z →
  (∀ i k, z (b.𝒜.𝔇.alg l (b.𝒜.η i k)) = 0) →
  ∃ (j : ℕ) (θ : MvPolynomial (IxS Rank.r S) (OE E) →+* Ql l), (∀ o, θ (C o) = o) ∧
    (∀ f, (∀ k, AnnihilatesLatticeCohomology a₀ (arithmeticSubgroupEmbedding l J) Wm (IntegersModMaximalPow E k) j f) → θ f = 0) ∧
    ∀ (i : IxS Rank.r S) (c : ∀ n, b.𝒬.I n) (x : ∀ n, b.𝒬.WeylInvariantLevelRing (maximalIdeal (PS E (q + r + 1))) n),
      (∀ᶠ n in (b.U : Filter ℕ), b.ix n (c n) = (i.1.1, i.2.val + 1, true) ∧ x n = b.𝒬.tW _ n (X (c n))) →
      θ (X i) = z (CharpolyCoefficientIndex.thR b.W x)
def FrEnd : Prop := ∀ {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}
  (I : PatchingInputRecord L n₀ mC l ι E) {r : ℕ} (b : I.Base r), I.PatchingBaseLaws b → letI := I.rk; letI := b.kA.lr
  ∀ i : IxS (n₀ * mC) I.S, i.1.1 ∈ heckeComparisonPlaces₂ l b.cP I.E₀ L →
  ∃ (c : ∀ n, b.𝒬.I n) (x : ∀ n, b.𝒬.WeylInvariantLevelRing (maximalIdeal (PS E (I.q + r + 1))) n),
    (∀ᶠ n in (b.U : Filter ℕ), b.ix n (c n) = (i.1.1, i.2.val + 1, true) ∧ x n = b.𝒬.tW _ n (X (c n))) ∧
    (i.2.val = 0 → ∀ z : Tr b →+* Ql l, (I.F b).HeckeGaloisLinkedPlain b.GaloisSubsetSequence z (OPt.pt b.ξR) → ∀ P φ, TameTaylorWilesSystems.Ov i.1.1 P → IsFrob L P φ →
      (gen I.R φ⁻¹).val.trace = z (CharpolyCoefficientIndex.thR b.W x))
def EndAtB : Prop := ∀ {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}
  (I : PatchingInputRecord L n₀ mC l ι E) {r : ℕ} (b : I.Base r), I.PatchingBaseLaws b → letI := I.rk; letI := b.kA.lr
  ∀ (lam : Dom b) (a : Fin r → ℕ), HasHodgeTateWeightsAt b lam I.ν →
  ∃ ge : Tr b, (∀ z : Tr b →+* Ql l, Lin b z → (I.iw ∨ IsGenericOperatorValues b.W lam.1 fun t => z (b.𝒜.𝔇.utT l t)) → z ge ≠ 0) ∧
    WeightChangeData.EndIn (I.F b) b.GaloisSubsetSequence (b.Vμ (lam, a, true)) ge b.ξR L ι I.R I.ν I.J I.S I.E₀ b.cP
def EndAtBOf : Prop := LinearPointsDense → WtLink → EndOccurrenceAtEtaZero → FrEnd → PatchedNakayama → CmpOf → PatchedFibreOccurrence → SupportToBaseSystem → NormFunctor.TopFin → NormFunctor.C.SysEx →
  CharpolyCoefficientIndex.DlpEx → CharpolyCoefficientIndex.WtLat → CharpolyCoefficientIndex.KillingIwahoriToHyperspecial → CharpolyCoefficientIndex.KillingIwahoriToIwahori → IwahoriHyperspecialComparison → StdExt → StdLat → EndAtB
end T
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

noncomputable section
namespace ChangeOfWeight

theorem endOfB_of (h : ChangeOfWeight.T.EndAtB) : ChangeOfWeight.T.EndOfB := by
  intro L _ _ n₀ mC l _ ι E I Y s hY hS
  letI := I.rk
  have hb : I.PatchingBaseLaws Y.b := hY.std.ok
  obtain ⟨ge, hge, hE⟩ := h I Y.b hb ((s (Fin.last _)).R.lam 1) ((s (Fin.last _)).R.av 1) (hS.rings.w₁)
  refine ⟨ge, ?_, hE⟩
  intro z hz hu
  apply hge z hz
  have hg := ((hS.rings.ok (Fin.last _)).gen 1)
  have hf : (fun t => z (Y.b.𝒜.𝔇.utT l t)) = (s (Fin.last _)).R.uE 1 := funext hu
  rw [hf]
  exact hg

end ChangeOfWeight
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ prodGL)
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.WeightIndexLemmas
variable {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}

theorem ev_ne (I : PatchingInputRecord L n₀ mC l ι E) {r : ℕ} (b : I.Base r) (hb : I.PatchingBaseLaws b) (w : AdelicSymplecticBasics.Pl L) :
    letI := I.rk
    ∀ᶠ n in (b.U : Filter ℕ), ∀ j, b.Λ.w n j ≠ w := by
  letI := I.rk
  exact Filter.eventually_all.2 fun j => hb.lv.twp.2.2 j w

theorem mem_rng (I : PatchingInputRecord L n₀ mC l ι E) {r : ℕ} (b : I.Base r) (hb : I.PatchingBaseLaws b) (n : ℕ)
    (i : IxS (n₀ * mC) I.S) :
    letI := I.rk
    i.1.1 ∈ heckeComparisonPlaces₂ l b.cP I.E₀ L → (∀ j, b.Λ.w n j ≠ i.1.1) → ∃ y, (b.Y n).inj y = i := by
  letI := I.rk
  intro hi hn
  exact ((hb.lv.lev n).1.rng i).2 ⟨hi.1, fun j => by rw [(hb.lv.lev n).2.1]; exact (hn j).symm⟩

theorem exists_index_data (I : PatchingInputRecord L n₀ mC l ι E) {r : ℕ} (b : I.Base r) (hb : I.PatchingBaseLaws b) (n : ℕ)
    (i : IxS (n₀ * mC) I.S) :
    letI := I.rk
    i.1.1 ∈ heckeComparisonPlaces₂ l b.cP I.E₀ L → (∀ j, b.Λ.w n j ≠ i.1.1) → ∃ a, b.ix n a = (i.1.1, i.2.val + 1, true) := by
  letI := I.rk
  intro hi hn
  obtain ⟨y, hy⟩ := mem_rng I b hb n i hi hn
  obtain ⟨a, ha⟩ := hb.lv.all n y (by rw [hy]; exact Or.inl hi)
  exact ⟨a, by rw [ha, hy]⟩

theorem ne_I (I : PatchingInputRecord L n₀ mC l ι E) {r : ℕ} (b : I.Base r) (hb : I.PatchingBaseLaws b) (n : ℕ) :
    letI := I.rk
    Nonempty (b.𝒬.I n) := by
  letI := I.rk
  have hm : 0 < n₀ * mC := lt_trans Nat.zero_lt_one I.one_lt
  let Z : Set (AdelicSymplecticBasics.Pl L) := ↑I.S ∪ Set.range (b.Λ.w n)
  have hZ : Z.Finite := I.S.finite_toSet.union (Set.finite_range _)
  obtain ⟨σ, hσ, hσ1, -⟩ := hb.lv.psi.three 1 (Gal L).one_mem
  have hcl := hb.lv.psi.den Z hZ ⟨hσ, hσ1⟩
  have hne : (frobS L (heckeComparisonPlaces₂ l b.cP I.E₀ L \ Z)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, closure_empty] at hcl
    exact hcl
  obtain ⟨γ, w, ⟨hw, hwZ⟩, -⟩ := hne
  have hwS : w ∉ I.S := fun h => hwZ (Or.inl h)
  obtain ⟨a, -⟩ := exists_index_data I b hb n ((⟨w, hwS⟩, ⟨0, hm⟩) : IxS (n₀ * mC) I.S) hw
    (fun j h => hwZ (Or.inr ⟨j, h⟩))
  exact ⟨a⟩

end ChangeOfWeight.WeightIndexLemmas
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ prodGL)
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.WeightIndexLemmas
variable {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}

theorem hom_gen (I : PatchingInputRecord L n₀ mC l ι E) : IsHom (Gal L) (gen I.R) := by
  intro a ha b hb
  show Matrix.GeneralLinearGroup.map _ (I.R (a * b)) = Matrix.GeneralLinearGroup.map _ (I.R a) * Matrix.GeneralLinearGroup.map _ (I.R b)
  rw [I.rep.1 a ha b hb, map_mul]

theorem tr_coe {n : Type} [Fintype n] (M : Matrix n n (OE E)) :
    ((M.trace : OE E) : Ql l) = (M.map ((↑) : OE E → Ql l)).trace := by
  rw [Matrix.trace, Matrix.trace]; exact map_sum (OE E).subtype _ _

theorem blk_tr (I : PatchingInputRecord L n₀ mC l ι E) {g : G} (hg : g ∈ Gal L) :
    (((I.r g).toBlocks₁₁.trace : OE E) : Ql l) = (gen I.R g).val.trace := by
  rw [tr_coe, (I.blk g hg).2]

theorem unr_gen (I : PatchingInputRecord L n₀ mC l ι E) {w : AdelicSymplecticBasics.Pl L} (hw : w ∉ I.S) {P : Ideal Zb} (o : TameTaylorWilesSystems.Ov w P) :
    Unram L P (gen I.R) := by
  intro g hg
  have hF : g ∈ Gal I.D.F := I.top.LF g (by rw [I.top.hL]; exact hg.2)
  have hO : GreenbergWilesCohomology.Out I.D.F I.D.T P := by rw [I.top.hF]; exact (I.out w P o).2 hw
  have h1 : I.r g = 1 := I.top.path.unrR P o.1 hO (fun i => i.elim0) g ⟨hg.1, hF⟩
  have h2 := (I.blk g hg.2).2
  rw [h1] at h2
  ext i j
  have := congrFun (congrFun h2 i) j
  rw [← this]
  simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  split_ifs <;> simp

theorem tr_gen (I : PatchingInputRecord L n₀ mC l ι E) {w : AdelicSymplecticBasics.Pl L} (hw : w ∉ I.S) {P P' : Ideal Zb} {φ γ : G}
    (o : TameTaylorWilesSystems.Ov w P) (o' : TameTaylorWilesSystems.Ov w P') (hφ : IsFrob L P φ) (hγ : IsFrob L P' γ⁻¹) :
    (gen I.R φ⁻¹).val.trace = (gen I.R γ).val.trace := by
  have := tr_frob (hom_gen I) o o' hφ hγ (unr_gen I hw o')
  rwa [inv_inv] at this

end ChangeOfWeight.WeightIndexLemmas
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ prodGL)
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.WeightIndexLemmas
variable {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}

theorem lim_tr (I : PatchingInputRecord L n₀ mC l ι E) {r : ℕ} (b : I.Base r) (hb : I.PatchingBaseLaws b) (γ : ℕ → G) :
    letI := I.rk
    (∀ n, γ n ∈ Gal L) →
    Tendsto (fun n => (gen I.R (γ n)).val.trace) (b.U : Filter ℕ)
      (nhds (((b.ξR ((b.Z.r γ).toBlocks₁₁.trace) : OE E) : Ql l))) := by
  letI := I.rk
  intro hγ
  have hS : FramedDeformation.GlobalPatchedRing.IsSequenceInSubgroup (Gal I.D.F) γ := fun n => I.top.LF _ (by rw [I.top.hL]; exact hγ n)
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin (n₀ * mC)))
    fun a _ => hb.ga.xR.1 γ hS (Sum.inl a) (Sum.inl a)
  convert h using 1
  · funext n
    rw [← blk_tr I (hγ n)]
    exact map_sum (OE E).subtype _ _
  · congr 1
    show ((b.ξR (∑ a, (b.Z.r γ) (Sum.inl a) (Sum.inl a)) : OE E) : Ql l) = _
    rw [map_sum]
    exact map_sum (OE E).subtype _ _

end ChangeOfWeight.WeightIndexLemmas
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ prodGL)
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.WeightIndexLemmas
variable {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}

theorem coef_z (I : PatchingInputRecord L n₀ mC l ι E) {r : ℕ} (b : I.Base r) (γ : ℕ → G) :
    letI := I.rk
    ∀ z : Tr b →+* Ql l, (I.F b).HeckeGaloisLinkedPlain b.GaloisSubsetSequence z (OPt.pt b.ξR) → (∀ n, γ n ∈ b.GaloisSubsetSequence n) →
      z (b.𝒜.Th γ (n₀ * mC - 1)) = -((b.ξR ((b.Z.r γ).toBlocks₁₁.trace) : OE E) : Ql l) := by
  letI := I.rk
  intro z hz hD
  have hm : 0 < n₀ * mC := lt_trans Nat.zero_lt_one I.one_lt
  have hL : z (b.𝒜.Th γ (n₀ * mC - 1)) =
      OPt.pt b.ξR ((b.Z.r γ).toBlocks₁₁.charpoly.coeff (n₀ * mC - 1)) :=
    hz.1 γ hD ⟨n₀ * mC - 1, Nat.sub_lt hm Nat.one_pos⟩
  rw [hL]
  have : Nonempty (Fin (n₀ * mC)) := ⟨⟨0, hm⟩⟩
  have ht : ((b.Z.r γ).toBlocks₁₁.charpoly.coeff (n₀ * mC - 1)) = -(b.Z.r γ).toBlocks₁₁.trace := by
    rw [Matrix.trace_eq_neg_charpoly_coeff, Fintype.card_fin, neg_neg]
    rfl
  rw [ht, map_neg]
  rfl

theorem tr_lim (I : PatchingInputRecord L n₀ mC l ι E) {r : ℕ} (b : I.Base r) (hb : I.PatchingBaseLaws b) (i : IxS (n₀ * mC) I.S)
    (γ : ℕ → G) :
    letI := I.rk
    ∀ c : ∀ n, b.𝒬.I n, (∀ᶠ n in (b.U : Filter ℕ), b.ix n (c n) = (i.1.1, i.2.val + 1, true)) →
      (∀ n, FrI (b.ix n (c n)).1 (γ n)) → ∀ P φ, TameTaylorWilesSystems.Ov i.1.1 P → IsFrob L P φ →
      (gen I.R φ⁻¹).val.trace = ((b.ξR ((b.Z.r γ).toBlocks₁₁.trace) : OE E) : Ql l) := by
  letI := I.rk
  intro c hc hγ P φ hP hφ
  have hGal : ∀ n, γ n ∈ Gal L := fun n => by
    obtain ⟨P', -, hP'⟩ := hγ n
    simpa using (Gal L).inv_mem hP'.1
  have hlim := lim_tr I b hb γ hGal
  have hev : ∀ᶠ n in (b.U : Filter ℕ), (gen I.R φ⁻¹).val.trace = (gen I.R (γ n)).val.trace :=
    hc.mono fun n hn => by
      obtain ⟨P', hP', hfr⟩ := hγ n
      rw [hn] at hP'
      exact tr_gen I i.1.2 hP hP' hφ hfr
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev) hlim

end ChangeOfWeight.WeightIndexLemmas
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ prodGL)
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.WeightIndexLemmas
variable {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}

theorem thR_th (I : PatchingInputRecord L n₀ mC l ι E) {r : ℕ} (b : I.Base r) (hb : I.PatchingBaseLaws b) (γ : ℕ → G) (e : ℕ) :
    letI := I.rk
    letI := b.kA.lr
    CharpolyCoefficientIndex.thR b.W (fun n => b.levelwiseMap n (γ n) e) = b.𝒜.Th γ e := by
  letI := I.rk
  letI := b.kA.lr
  rw [hb.hk.th γ e]
  simp only [CharpolyCoefficientIndex.thR, RingHom.coe_comp, Function.comp_apply]
  rfl

set_option maxHeartbeats 1600000 in
theorem thR_neg (I : PatchingInputRecord L n₀ mC l ι E) {r : ℕ} (b : I.Base r) (hb : I.PatchingBaseLaws b) (γ : ℕ → G) (e : ℕ) :
    letI := I.rk
    letI := b.kA.lr
    CharpolyCoefficientIndex.thR b.W (fun n => -b.levelwiseMap n (γ n) e) = -b.𝒜.Th γ e := by
  letI := I.rk
  letI := b.kA.lr
  have hf : (fun n => -b.levelwiseMap n (γ n) e) = -(fun n => b.levelwiseMap n (γ n) e) := by
    funext n
    exact (Pi.neg_apply _ _).symm
  rw [hf, map_neg, thR_th I b hb γ e]

end ChangeOfWeight.WeightIndexLemmas
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ prodGL)
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight

set_option maxHeartbeats 1600000 in
open ChangeOfWeight.WeightIndexLemmas in
theorem frEndHolds : ChangeOfWeight.T.FrEnd := by
  intro L _ _ n₀ mC l _ ι E I r b hb
  letI := I.rk
  letI := b.kA.lr
  intro i hi
  have hm : 0 < n₀ * mC := lt_trans Nat.zero_lt_one I.one_lt
  have hc : ∀ n, ∃ a : b.𝒬.I n, (∀ j, b.Λ.w n j ≠ i.1.1) → b.ix n a = (i.1.1, i.2.val + 1, true) := by
    intro n
    by_cases h : ∀ j, b.Λ.w n j ≠ i.1.1
    · obtain ⟨a, ha⟩ := exists_index_data I b hb n i hi h
      exact ⟨a, fun _ => ha⟩
    · exact ⟨Classical.choice (ne_I I b hb n), fun h' => absurd h' h⟩
  choose c hc using hc
  choose γ hγ using fun n => hb.hk.thA n (c n)
  have key : ∀ n, (∀ j, b.Λ.w n j ≠ i.1.1) → i.2.val = 0 →
      -b.levelwiseMap n (γ n) (n₀ * mC - 1) = b.𝒬.tW _ n (X (c n)) := by
    intro n hn h0
    obtain ⟨a, ha1, ha2, -, -⟩ := (hγ n).2
    have e2 := ha1 ⟨0, hm⟩
    have e3 : a ⟨0, hm⟩ = c n := (hb.lv.inj n).1 (by rw [e2, hc n hn]; simp [h0])
    have e1 := ha2 ⟨0, hm⟩
    rw [e3] at e1
    simp only [zero_add, pow_one, mul_zero, Nat.zero_div, pow_zero, mul_one, neg_one_mul] at e1
    rw [neg_eq_iff_eq_neg]
    exact e1
  by_cases h0 : i.2.val = 0
  swap
  · refine ⟨c, fun n => b.𝒬.tW _ n (X (c n)), (ev_ne I b hb i.1.1).mono fun n hn => ⟨hc n hn, rfl⟩,
      fun h => absurd h h0⟩
  refine ⟨c, fun n => -b.levelwiseMap n (γ n) (n₀ * mC - 1), (ev_ne I b hb i.1.1).mono fun n hn => ⟨hc n hn, key n hn h0⟩, ?_⟩
  intro _ z hz P φ hP hφ
  rw [thR_neg I b hb γ (n₀ * mC - 1), map_neg]
  have hD : ∀ n, γ n ∈ b.GaloisSubsetSequence n := fun n => Or.inr ⟨c n, (hγ n).1⟩
  rw [coef_z I b γ z hz hD, neg_neg]
  exact tr_lim I b hb i γ c ((ev_ne I b hb i.1.1).mono fun n hn => hc n hn) (fun n => (hγ n).1) P φ hP hφ

end ChangeOfWeight
end
end
