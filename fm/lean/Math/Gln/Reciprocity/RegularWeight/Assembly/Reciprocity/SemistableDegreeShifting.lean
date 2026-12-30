import Gln.Reciprocity.RegularWeight.PadicGroups.ParahoricVectors.LevelChoice
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.UnitaryBaseChange
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.GenericityOfLifts
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.ChangeOfParahoricLevel
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.Statement
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.SymmetricPowerPurity
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.DegreeShiftingStatement
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.FrobeniusFlagRoots
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.DeRhamLifting
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.IsomorphismInvariance
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.Genericity
import Gln.Functoriality.SmallRank.NumberFields.CMFields.CMChainDegree
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.GenericTuples
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.SemistableLifting
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.Main
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.GenericElementForTuples
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.WeightSpaces
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SplittingModule
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.GenericityStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.Swaps
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.StableEigenlines
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.PeriodMatrixLaws
import Gln.Reciprocity.RegularWeight.Families.LocalDatum.ResidueDegree
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.LocalDataOverP
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.ComponentEigenvectors
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.PadicPowersOfUnits
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.WeilGroupLifting
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.RepeatedBlocks
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.Substatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.Untensoring
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.CharacterWeights
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.StabiliserLemmas
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.BiquadraticExtension
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.AvoidedField
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.WeightBounds
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.GridArithmetic
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.InducedData
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.AutomorphyFromChangeOfWeight
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.FullLocalGlobal
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.PotentialSemistability
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.Genericity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.Main
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.ConjugateLocalModels
section

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open FramedDeformation (CyclotomicTowerGroup)
set_option linter.unusedVariables false

noncomputable section
namespace SemistableCompatibility.IwahoriInnerWeight
open NormFunctor
open NormFunctor.GaleRyserInequalities NormFunctor.IwahoriParahoricFixedVectors NormFunctor.UnipotentInertiaParameter NormFunctor.MonodromyRankSemisimple NormFunctor.WeilDeligneMonodromyRank

theorem inner_weight_iwahori (h3 : NormFunctor.C.DegreeShiftingAllWeightsFromSublevel) (h5 : RegularReciprocity.LocalGlobal₂.LocalGlobalSemisimple₂) {p n : ℕ} [Fact p.Prime]
    (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (μ' : HodgeTateWeightFamily p) (R' : Rep n (Ol p)) (P₀ : Ideal Zb)
    (hP₀ : P₀.IsMaximal) (hp : (p : Zb) ∉ P₀) (l₀ : ℕ) (hl₀ : l₀.Prime) (hl₀P : (l₀ : Zb) ∈ P₀) (Z₀ : Fld)
    (hZ : ∀ σ ∈ WeilDeligneTheory.LocalInertiaGroup K P₀, σ ∈ Gal Z₀ → IsNilpotent ((gen R' σ).val - 1)) (n1 : 1 < n) (mu : DeRhamReciprocity.ContainsTwoPRootsOfUnity p K)
    (repK : IsRep (Gal K) R') (gnr : DeRhamReciprocity.IsPotentiallyGenericAt K P₀ R') (lo hi : ℕ → ℤ) (rad : ℕ → ℝ → ℝ → ℝ)
    (hD : ∀ (L : Fld) [NumberField L] [IsCMField L] (ι : Ql p ≃+* ℂ) (J : LvJ L n) (S : Finset (Pl L)) (E₀ : Fld)
      (R' : Rep n (Ol p)) (a : ℕ) (δ₀ : ℝ), AdmissibleFieldData p n L E₀ S → (∀ z : Qb, z ^ p = 1 → z ∈ L) → IsHyperspecialOutsideLevel p J S →
      (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → 2 * n ≤ PerfectRingCohomology.deg p L P) →
      (∀ w ∈ UnitaryTraceFormula.ovP L p, J w = AutomorphicRepresentationsGL.Iw w n) → IsPrincipalCongruenceLevel p J → IsRep (Gal L) R' →
      (∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → Unram L P R') → ChangeOfWeight.CyclotomicGramBound L a R' → 0 < δ₀ →
      ChangeOfWeight.DegreeShiftingAllWeights ι J S E₀ (fun A => torBoxS p n (lo A) (hi A)) R' δ₀ (rad a δ₀)) :
    SemistableCompatibility.InitialIwahoriLevel.Supp p n ι K Z₀ {l₀} μ' R' lo hi rad (MonodromyRankBoundedBy ι R' P₀) := by
  intro L' _ _ E₀ B π₁ wt S a hKL hB0 hpB hb aut1 sph1 iw1 wt1 irr1 hdec hS fld deg frob gram
  have hn : 0 < n := by omega
  have repL : IsRep (Gal L') R' := aut1.att.1
  have nOff : ¬ Off B P₀ := fun h => h l₀ (hB0 (Finset.mem_singleton_self l₀)) hl₀ hl₀P
  have hu : ∀ σ ∈ WeilDeligneTheory.LocalInertiaGroup (PolarisedDeformation.pt L' P₀ hP₀).k (PolarisedDeformation.pt L' P₀ hP₀).P, IsNilpotent ((gen R' σ).val - 1) := by
    intro σ hσ
    have h1 : σ ∈ AutomorphyLiftingStatement.loc (kp L') P₀ := mem_decompositionGroup_of_mem_inertia hσ
    exact hZ σ ⟨hσ.1, Gal_anti hKL hσ.2⟩ (hdec P₀ hP₀ nOff h1).2
  have hunr := unr_sup_wd (PolarisedDeformation.pt L' P₀ hP₀) ι R' (repL.mono inf_le_right) hp hu
  have ss1 : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal L') (gen R') := DeRhamReciprocity.F.HeckePolynomialRoots₂.semisimple_of_irreducible₆ irr1
  have hsup := sup_eq h5 ι π₁ R' hn ⟨wt, wt1⟩ aut1.att ss1 P₀ hP₀ hp
  have hunl := unlinked_localWeilDeligneParameter_of_generic ι K L' hKL P₀ hP₀ hp R' repK gnr
  have h10 := PhiModuleTheory.N.l10 (WeilDeligneTheory.locOf (PolarisedDeformation.pt L' P₀ hP₀)) (AutomorphyLifting.MonodromyCompatibility.recT π₁ P₀ hP₀) (AutomorphyLifting.MonodromyCompatibility.localWeilDeligneParameter L' P₀ hP₀ ι R')
    (lawsLoc _) (RegularReciprocity.FullCompatibilityAwayFromP.segInj _) (RegularReciprocity.FullCompatibilityAwayFromP.dimPos (lawsLoc _)) hsup.symm hunl
  obtain ⟨-, hs, -⟩ := AutomorphyLifting.MonodromyCompatibility.galoisJordanTypeDominance_holds p n L' ι R' P₀ hP₀ hp repL
  have hunr1 : SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (AutomorphyLifting.MonodromyCompatibility.recT π₁ P₀ hP₀)) := hsup ▸ hunr
  obtain ⟨hP', β, hβr, hβsz, hfix⟩ := parahoricFixed_of_jordanTypePowerRank_le π₁ P₀ hP₀ hn _ hs hunr1 (fun k => by
    rw [← monodromyRank_eq_jordanTypePowerRank, ← monodromyRank_eq_jordanTypePowerRank]; exact h10.1 k)
  have w0S : (PolarisedDeformation.pt L' P₀ hP₀).v ∈ S := by
    by_contra h; exact nOff ((hS _ P₀ ⟨hP₀, (PolarisedDeformation.pt L' P₀ hP₀).ov⟩).2 h)
  have w0p : (PolarisedDeformation.pt L' P₀ hP₀).v ∉ UnitaryTraceFormula.ovP L' p := place_notMem_placesAbove hp
  have hbw : ∃ b ∈ B, b.Prime ∧ b ≠ p ∧ (b : 𝓞 L') ∉ (PolarisedDeformation.pt L' P₀ hP₀).v.asIdeal := by
    obtain ⟨b, hbB, hbp, hbne, hb0⟩ := hb
    exact ⟨b, hbB, hbp, hbne, prime_notMem_place_of_ne hl₀ hl₀P hbp (fun e => hb0 (e ▸ Finset.mem_singleton_self l₀))⟩
  obtain ⟨J, J', g, g', fx, fx', pr, eq, nrm, ovp, gH⟩ := SemistableCompatibility.IwahoriPrincipalLevel.exists_good_level_iwahori π₁ B S (PolarisedDeformation.pt L' P₀ hP₀).v
    (AutomorphicTensorProduct.Par (PolarisedDeformation.pt L' P₀ hP₀).v β) hpB hbw sph1 iw1 hS w0S w0p (par_open _ _) (par_le _ _) hfix
  have mu' : ∀ z : Qb, z ^ p = 1 → z ∈ L' := fun z hz => hKL (mu z (by rw [pow_mul', hz, one_pow]))
  have unr : ∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → Unram L' P R' := fun w hw P hP => (frob w hw P hP).1
  refine ⟨J', g', fx', fun w hw => (ovp w hw).2, gH, fun δ₀ hδ => ?_, fun π fxπ hP k => ?_⟩
  · have dJ := hD L' ι J S E₀ R' a δ₀ fld mu' g deg (fun w hw => (ovp w hw).1) pr repL unr gram hδ
    exact h3 L' n p ι hn J J' S E₀ (fun A => torBoxS p n (lo A) (hi A)) R' δ₀ (rad a δ₀) fld.fd g g' nrm
      (fun w hw => (ovp w hw).1.trans (ovp w hw).2.symm) dJ
  · obtain ⟨y, y0, hy⟩ := fxπ (PolarisedDeformation.pt L' P₀ hP₀).v
    rw [eq] at hy
    exact jordanTypePowerRank_le_of_parahoricFixed π P₀ hP hn _ hs ⟨hP₀, β, hβr, hβsz, y, y0, hy⟩ k

end SemistableCompatibility.IwahoriInnerWeight

end
end
section

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open FramedDeformation (CyclotomicTowerGroup)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor.C

theorem generic_lifting_of_degree_shifting (h1 : NormFunctor.C.LiftPhiY) (h2 : ChangeOfWeight.T.DegreeShiftingLocalGlobalWeight) (h3 : NormFunctor.C.DegreeShiftingAllWeightsFromSublevel) (h4 : NormFunctor.C.ExistsLevelWithGivenLocalSubgroup) (h5 : RegularReciprocity.LocalGlobal₂.LocalGlobalSemisimple₂)
    (hF : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) : DeRhamReciprocity.GenericityAwayFromP.LiftGenericPure := by
  intro p n _ ι K _ μ μ' R R' π' P₀ n1 fK mu rep unr aut sph cg span mon pcr reg potCrystallineCharacter nb nb' pure hP₀ hp
  obtain ⟨l₀, hl₀, hl₀P⟩ := NormFunctor.MonodromyRankSemisimple.prime_under hP₀
  obtain ⟨Z₀, fZ, hZ⟩ := NormFunctor.UnipotentInertiaParameter.z0_ex K P₀ hP₀ hp R' aut.att.1
  obtain ⟨Y', av', -, hY'⟩ := hF p K Unit (fun _ => n) (fun _ => R) K fK (fun _ => rep) inferInstance
  obtain ⟨lo, hi, hlh, hD⟩ := h2 n n1
  obtain ⟨rad, hrad, hD'⟩ := hD p
  obtain ⟨L, hL, π, wt, ext, att, wtπ, -, phi⟩ := h1 p n ι K Y' μ μ' R R' π' {l₀} Z₀ lo hi rad
    (NormFunctor.WeilDeligneMonodromyRank.MonodromyRankBoundedBy ι R' P₀) n1 fK mu av' rep unr aut sph cg span mon pcr reg potCrystallineCharacter nb nb' pure fZ hlh hrad
    (NormFunctor.WeightlessDegreeShifting.innerW h3 h4 h5 ι K μ' R' P₀ hP₀ hp l₀ hl₀ hl₀P Z₀ hZ n1 mu aut.att.1 (mon P₀ hP₀ hp).2 lo hi rad
      (fun L _ _ ι' J S E₀ R₁ a δ₀ => hD' L ι' J S E₀ R₁ a δ₀))
  have hn : 0 < n := by omega
  have cm : IsCMField L := NormFunctor.MonodromyRankSemisimple.cm_of_fd ext.fd
  have hKL : K ≤ L := NormFunctor.MonodromyRankSemisimple.le_of_chain ext.chain
  have ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal L) (gen R) := NormFunctor.MonodromyRankSemisimple.semiS_of_spanR span (hY' L hKL inferInstance ext.disj)
  have ra : π.IsRegularAlgebraic := ⟨wt, wtπ⟩
  have hsup := NormFunctor.MonodromyRankSemisimple.sup_eq h5 ι π R hn ra att ss P₀ hP₀ hp
  have hE := NormFunctor.MonodromyRankSemisimple.expC_rec π hn ra P₀ hP₀
  have tightHullExists₂ := PhiModuleTheory.N.l10 (WeilDeligneTheory.locOf (PolarisedDeformation.pt L P₀ hP₀)) (AutomorphyLifting.MonodromyCompatibility.localWeilDeligneParameter L P₀ hP₀ ι R) (AutomorphyLifting.MonodromyCompatibility.recT π P₀ hP₀)
    (NormFunctor.MonodromyRankSemisimple.lawsLoc _) (RegularReciprocity.FullCompatibilityAwayFromP.segInj _) (RegularReciprocity.FullCompatibilityAwayFromP.dimPos (NormFunctor.MonodromyRankSemisimple.lawsLoc _)) hsup (RegularReciprocity.FullCompatibilityAwayFromP.of_exponentsWithinHalf hE)
  have hmon : ∀ k, PhiModuleTheory.N.rkP (WeilDeligneTheory.locOf (PolarisedDeformation.pt L P₀ hP₀)) k (AutomorphyLifting.MonodromyCompatibility.localWeilDeligneParameter L P₀ hP₀ ι R') =
      PhiModuleTheory.N.rkP (WeilDeligneTheory.locOf (PolarisedDeformation.pt L P₀ hP₀)) k (AutomorphyLifting.MonodromyCompatibility.localWeilDeligneParameter L P₀ hP₀ ι R) :=
    NormFunctor.MonodromyRankSemisimple.rk_mon ι hKL P₀ hP₀ hp R R' att.1 (aut.att.1.mono (Gal_anti hKL)) (mon P₀ hP₀ hp).1
  have heq : AutomorphyLifting.MonodromyCompatibility.localWeilDeligneParameter L P₀ hP₀ ι R = AutomorphyLifting.MonodromyCompatibility.recT π P₀ hP₀ := tightHullExists₂.2 fun k => le_antisymm (tightHullExists₂.1 k) (by
    have h := phi hP₀ k
    rw [← NormFunctor.GaleRyserInequalities.monodromyRank_eq_jordanTypePowerRank, ← NormFunctor.GaleRyserInequalities.monodromyRank_eq_jordanTypePowerRank, hmon k] at h
    exact h)
  exact NormFunctor.UnipotentInertiaParameter.isGenericAt_of hKL P₀ hP₀ hp R att.1 (heq ▸ hE)

end NormFunctor.C

end
end
section

open scoped Classical NumberField
open CharactersWithLocalConditions NumberField
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa GLq localToAdelicGL localComponentGL prodGL IsLev)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor
namespace TaylorWilesLevelAnnihilation
open LocalLiftingRing PolarisedDeformation MvPolynomial
open FramedDeformation (TaylorWilesPrimes)

theorem taylorWilesLevel_annihilation {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] (hm : 0 < m) {J J' : LvJ L m}
    {S : Finset (Pl L)} (hG : IsHyperspecialOutsideLevel l J S) (hG' : IsHyperspecialOutsideLevel l J' S)
    (hJJn : ∀ w, J w ≤ J' w ∧ ∀ g ∈ J' w, ∀ k ∈ J w, g * k * g⁻¹ ∈ J w) (hl : ∀ w ∈ UnitaryTraceFormula.ovP L l, J w = J' w)
    {E : Cf l} {d : ℕ} (W' : levelArithmeticSubgroup l J' →* Matrix (Fin d) (Fin d) (OE E)) {q n : ℕ} {Q : TaylorWilesPrimes q} {Iw : Set (Pl L)}
    (Y' : TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J') (sphericalHeckeMultiset m S)) (hTw : TwOf Y' Q Iw) (hwS : ∀ i, Y'.w i ∉ S)
    (hw : Function.Injective Y'.w) (b N₁ : ℕ) (𝔞 : Ideal (MvPolynomial (Y'.I ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m)) (OE E)))
    (hk : ∀ f ∈ 𝔞 ^ N₁, ∀ j, ∀ x : AutomorphicCohomology.coefficientCohomology (SmallLevelSystem.canonSmall Y' hG hG' (fun w => (hJJn w).1) hwS hTw hw hm).choose
      (latticeRepBaseChange W' (IntegersModPrimePow E b)) (arithmeticSubgroupEmbedding l J') j, f • x = 0) :
    ∀ f ∈ 𝔞 ^ (N₁ * (Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1 + 1)), ∀ j, AnnihilatesLatticeCohomology Y'.a₁ (arithmeticSubgroupEmbedding l J') W' (IntegersModPrimePow E b) j f := by
  have hJJ : ∀ w, J w ≤ J' w := fun w => (hJJn w).1
  have hc₁ := (SmallLevelSystem.canonSmall Y' hG hG' hJJ hwS hTw hw hm).choose_spec.1
  have hn : ∀ w, ∀ g ∈ J' w, ∀ k ∈ J w, g * k * g⁻¹ ∈ J w := fun w => (hJJn w).2
  have : ((Level.triv (OE E) ((ParahoricLevelChange.levelDataEnlarge Y' hG hG' hJJ hwS hTw).lev (IwahoriPowerSubgroupPi Y'.w m (l ^ n)))).K.subgroupOf
      (Level.triv (OE E) (Y'.D.lev (IwahoriPowerSubgroupPi Y'.w m (l ^ n)))).K).Normal :=
    ⟨fun x hx y => Subgroup.mem_subgroupOf.2
      (KillingDescentRelIndex.conj_mem Y' hG hG' hJJ hwS hTw hn _ y.2 _ (Subgroup.mem_subgroupOf.1 hx))⟩
  have : ((Level.triv (OE E) ((ParahoricLevelChange.levelDataEnlarge Y' hG hG' hJJ hwS hTw).lev (IwahoriPowerSubgroupPi Y'.w m (l ^ n)))).K.subgroupOf
      (Level.triv (OE E) (Y'.D.lev (IwahoriPowerSubgroupPi Y'.w m (l ^ n)))).K).FiniteIndex :=
    Subgroup.finiteIndex_iff.2 (KillingDescentRelIndex.relIdx Y' hG hG' hJJ hwS hTw hl)
  obtain ⟨cb, hcb, hcbs⟩ := CohomologyIsoCommuting.canon Y'.sys₁
  have key := KillingDescentRelIndex.kill_desc (KillingDescentRelIndex.levelDataEnlarge_lev_le Y' hG hG' hJJ hwS hTw) (fun i => opS (OE E) (SmallLevelSystem.opsOne Y' i))
    (SphericalCommutation.generators_commute_modulo_level Y' hG hG' hJJ hwS hTw hw hm) _ hc₁ cb hcb Y'.a₁ (CohomologyIsoCommuting.sys_congr hcbs Y'.sys₁)
    (latticeRepBaseChange W' (IntegersModPrimePow E b)) (arithmeticSubgroupEmbedding l J') (Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1)
    (fun j hj => KoneLevelVanishing.twistedCohomology_subsingleton_of_lt hm hG' _ Y'.a₁ (latticeRepBaseChange W' (IntegersModPrimePow E b)) inf_le_left (KoneLevelVanishing.exists_level_le_lev_kone Y' hG' hwS hTw) j hj) _ hk
  rw [pow_mul]
  exact key
end TaylorWilesLevelAnnihilation

theorem C.degreeShiftUp_holds : NormFunctor.C.DegreeShiftingAllWeightsFromSublevel := by
  intro L _ _ m l _ ι hm J J' S E₀ box R' δ₀ ε' hFd hG hG' hJJn hl hDS M u h h1 h2 h3 h4 h5
  obtain ⟨E₂, h', Kn, K0, c₀, hA, hA', hB, hC, hD, hrest⟩ := hDS M u h h1 h2 h3 h4 h5
  refine ⟨E₂, h', Kn, K0, c₀, hA, hA', hB, hC, hD,
    fun c hc E hE hEf hRE θ' T q ιq dL cc hθ hT A wt V _ _ ρC d W' hw1 hw2 hw3 hlat => ?_⟩
  obtain ⟨s, N₁, Kf, 𝓔, Γ, hΓ, h𝓔, hmain⟩ := hrest c hc E hE hEf hRE θ' T q ιq dL cc hθ hT A wt V ρC d
    (W'.comp (MulEquiv.subgroupCongr (KillingTransferStep.gam_eq hl)).toMonoidHom) hw1 hw2 hw3
    (KillingTransferStep.lat_tr ι ρC (KillingTransferStep.gam_eq hl) W' hlat)
  refine ⟨s, N₁ * (Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1 + 1), Kf, 𝓔, Γ, hΓ, h𝓔, fun n b Q Y' hb hQ hQi hTw => ?_⟩
  have hO := hTw.ov
  have hwS : ∀ i, Y'.w i ∉ S := fun i => (hT _ _ (hO i)).1 (hQ.out i)
  have hw : Function.Injective Y'.w := by
    intro i j e
    refine hQ.inj i j ?_
    obtain ⟨g, hg, e'⟩ := TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver (hO i) (e ▸ hO j)
    exact ⟨g, Gal_anti TaylorWilesPrimePlace.totallyRealSubfield_le₂ hg, e'⟩
  have hJJ : ∀ w, J w ≤ J' w := fun w => (hJJn w).1
  let Y : TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J) (sphericalHeckeMultiset m S) :=
    { w := Y'.w, ϖ := Y'.ϖ, u := Y'.u, tw := Y'.tw, D := ParahoricLevelChange.levelDataEnlarge Y' hG hG' hJJ hwS hTw, I := Y'.I, inj := Y'.inj,
      sph := Y'.sph, away := Y'.away, hsph := Y'.hsph, sys := SmallLevelSystem.sysSmall Y' hG hG' hJJ hwS hTw hw, XU := Y'.XU,
      hU := Y'.hU, a₁ := (SmallLevelSystem.canonSmall Y' hG hG' hJJ hwS hTw hw hm).choose,
      sys₁ := (SmallLevelSystem.canonSmall Y' hG hG' hJJ hwS hTw hw hm).choose_spec.2 }
  have hTwY : TwOf Y Q (placesOverSplitPrimes E₀ L) := ⟨hTw.ov, hTw.uni, hTw.dia, hTw.proj, hTw.emb, hTw.inj, hTw.rng, hTw.sph⟩
  obtain ⟨bad, hbad⟩ := hmain n b Q Y hb hQ hQi hTwY
  refine ⟨bad, fun ℓ hℓ hℓb hsp hc' hK0 w ix hwi hwr hwc hix => ?_⟩
  obtain ⟨𝔍, k2, k3⟩ := hbad ℓ hℓ hℓb hsp hc' hK0 w ix hwi hwr hwc hix
  exact ⟨𝔍, TaylorWilesLevelAnnihilation.taylorWilesLevel_annihilation hm hG hG' hJJn hl W' Y' hTw hwS hw b N₁ _
    (fun f hf j => KillingTransferStep.kill_tr (KillingTransferStep.gam_eq hl) _ W' j f (k2 f hf j)), k3⟩

end NormFunctor
end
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
namespace SemistableCompatibility

theorem liftingGenericAtPlace_of_degreeShifting (hP : ChangeOfWeight.T.LiftingWithWeightChange) (hD : SemistableCompatibility.T.IwahoriDegreeShifting) (hA : SemistableCompatibility.T.SemistableLocalConditionsAtP) (l3 : RegularReciprocity.St.GaloisRepExistsConjUnramified) (iwP : AutomorphyLifting.T.PotentiallyIwahoriLevel)
    (hB : ChangeOfWeight.T.BcY) (b2 : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) (b3 : DeRhamReciprocity.AvoidFieldsAndWitnesses) (h5 : RegularReciprocity.LocalGlobal₂.LocalGlobalSemisimple₂) :
    RegularReciprocity.GenericityFromLifting.LiftingGenericAtPlace := by
  intro p n₀ m _ ι K _ μ μ' R R' π' P₀ n1 fK mu rep unr aut cg span off drR reg drR' pure stb hP₀ hp
  obtain ⟨l₀, hl₀, hl₀P⟩ := NormFunctor.MonodromyRankSemisimple.prime_under hP₀
  obtain ⟨Z₀, fZ, hZ⟩ := NormFunctor.UnipotentInertiaParameter.z0_ex K P₀ hP₀ hp R' aut.att.1
  obtain ⟨Y', av', -, hY'⟩ := b2 p K Unit (fun _ => n₀ * m) (fun _ => R) K fK (fun _ => rep) inferInstance
  obtain ⟨lo, hi, lohi, hD'⟩ := hD (n₀ * m) n1
  obtain ⟨rad, radp, hDS⟩ := hD' p
  have sup := IwahoriInnerWeight.inner_weight_iwahori NormFunctor.C.degreeShiftUp_holds h5 ι K μ' R' P₀ hP₀ hp l₀ hl₀ hl₀P Z₀ hZ n1 mu aut.att.1
    (off P₀ hP₀ hp).2 lo hi rad (fun L _ _ ι' J S E₀ R₁ a δ₀ => hDS L ι' J S E₀ R₁ a δ₀)
  have : FiniteDimensional ℚ K := fK.1.fd
  obtain ⟨K₁, ext0, tw0, bf0, kp0, hT⟩ := FieldTowerExistence.tower (N := K) b3 b2 (p ^ (2 * (n₀ * m))) fK av' rep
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
  have sup₁ : InitialIwahoriLevel.Supp p (n₀ * m) ι K₁ Z₀ {l₀} μ' R' lo hi rad (NormFunctor.WeilDeligneMonodromyRank.MonodromyRankBoundedBy ι R' P₀) :=
    fun L' _ _ E₀ B π₁ wt S a h => sup L' E₀ B π₁ wt S a (KK.trans h)
  obtain ⟨BR, hBR⟩ := unr
  obtain ⟨L, _, π, wt, ext1, att, wtπ, -, phi⟩ := AutomorphyLiftingCore.corePhi hP hA l3 iwP BlockC.boxSLaw
    (Main1.algBox A.weilDeligneOfPeriodMatrix_holds) hB b2 b3 p n₀ m ι K₁ Y' μ μ' R R' π'' lo hi lohi rad radp {l₀} Z₀ fZ
    (NormFunctor.WeilDeligneMonodromyRank.MonodromyRankBoundedBy ι R' P₀) sup₁ n1 fK₁ (fun z hz => KK (mu z hz)) av'.fin (NormFunctor.ConjugateBoxCondition.isRep_mono gKK rep)
    ⟨BR, fun P hP o => NormFunctor.ConjugateBoxCondition.unram_mono gKK (hBR P hP o)⟩ aut₁ (fun x hx => cg x (gKK hx)) span₁
    (fun P hP hp => ⟨NormFunctor.ConjugateBoxCondition.monEq_mono gKK (off P hP hp).1, NormFunctor.ConjugateBoxCondition.generic_mono₂ fK₁.1.fd KK (off P hP hp).2⟩)
    (DeRhamWeightBounds.drW_of_le inferInstance KK drR) reg (DeRhamWeightBounds.drW_of_le inferInstance KK drR') pure stb deg
    (fun L _ _ π S aut sph offp mat => InitialPurity.seedPure n1 aut sph offp mat)
    (InitialAutomorphicPoint.seedP (NormFunctor.ConjugateBoxCondition.isRep_mono gKK aut.att.1) (DeRhamWeightBounds.drW_of_le inferInstance KK drR'))
  have ext := b3.2.1 K K₁ L Y' Y' ext0 ext1 le_rfl
  have hn : 0 < n₀ * m := by omega
  have cm : IsCMField L := NormFunctor.MonodromyRankSemisimple.cm_of_fd ext.fd
  have hKL : K ≤ L := NormFunctor.MonodromyRankSemisimple.le_of_chain ext.chain
  have ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal L) (gen R) := NormFunctor.MonodromyRankSemisimple.semiS_of_spanR span (hY' L hKL inferInstance ext.disj)
  have ra : π.IsRegularAlgebraic := ⟨wt, wtπ⟩
  have hsup := NormFunctor.MonodromyRankSemisimple.sup_eq h5 ι π R hn ra att ss P₀ hP₀ hp
  have hE := NormFunctor.MonodromyRankSemisimple.expC_rec π hn ra P₀ hP₀
  have tightHullExists₂ := PhiModuleTheory.N.l10 (WeilDeligneTheory.locOf (PolarisedDeformation.pt L P₀ hP₀)) (AutomorphyLifting.MonodromyCompatibility.localWeilDeligneParameter L P₀ hP₀ ι R) (AutomorphyLifting.MonodromyCompatibility.recT π P₀ hP₀)
    (NormFunctor.MonodromyRankSemisimple.lawsLoc _) (RegularReciprocity.FullCompatibilityAwayFromP.segInj _) (RegularReciprocity.FullCompatibilityAwayFromP.dimPos (NormFunctor.MonodromyRankSemisimple.lawsLoc _)) hsup (RegularReciprocity.FullCompatibilityAwayFromP.of_exponentsWithinHalf hE)
  have hmon : ∀ k, PhiModuleTheory.N.rkP (WeilDeligneTheory.locOf (PolarisedDeformation.pt L P₀ hP₀)) k (AutomorphyLifting.MonodromyCompatibility.localWeilDeligneParameter L P₀ hP₀ ι R') =
      PhiModuleTheory.N.rkP (WeilDeligneTheory.locOf (PolarisedDeformation.pt L P₀ hP₀)) k (AutomorphyLifting.MonodromyCompatibility.localWeilDeligneParameter L P₀ hP₀ ι R) :=
    NormFunctor.MonodromyRankSemisimple.rk_mon ι hKL P₀ hP₀ hp R R' att.1 (aut.att.1.mono (Gal_anti hKL)) (off P₀ hP₀ hp).1
  have heq : AutomorphyLifting.MonodromyCompatibility.localWeilDeligneParameter L P₀ hP₀ ι R = AutomorphyLifting.MonodromyCompatibility.recT π P₀ hP₀ := tightHullExists₂.2 fun k => le_antisymm (tightHullExists₂.1 k) (by
    have h := phi hP₀ k
    rw [← NormFunctor.GaleRyserInequalities.monodromyRank_eq_jordanTypePowerRank, ← NormFunctor.GaleRyserInequalities.monodromyRank_eq_jordanTypePowerRank, hmon k] at h
    exact h)
  exact NormFunctor.UnipotentInertiaParameter.isGenericAt_of hKL P₀ hP₀ hp R att.1 (heq ▸ hE)

end SemistableCompatibility
end
end
section

namespace SemistableCompatibility.BlockY
theorem lifting_of_iwahoriDegreeShifting_basePoint (hP : ChangeOfWeight.T.LiftingWithWeightChange) (hD : T.IwahoriDegreeShifting)
    (hTB : ∀ (p : ℕ) [Fact p.Prime] (n₀ m : ℕ), T.TupleTensorBasePointSingle p (n₀ := n₀) (m := m)) (l3 : RegularReciprocity.St.GaloisRepExistsConjUnramified)
    (iwP : AutomorphyLifting.T.PotentiallyIwahoriLevel) (hB : ChangeOfWeight.T.BcY) (b2 : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) (b3 : DeRhamReciprocity.AvoidFieldsAndWitnesses) : T.LiftingWithMonodromyAtP :=
  liftingWithMonodromyAtP_of_hypotheses hP hD (atPWS_of_tupleTensorBasePointSingle hTB) l3 iwP hB b2 b3
end SemistableCompatibility.BlockY
end
section

namespace SemistableCompatibility.BlockY
theorem semistableConnectionAtP_holds : T.SemistableLocalConditionsAtP := atPWS_of_tupleTensorBasePointSingle fun p _ _ _ => PeriodModule.tuple_base_point_holds p
theorem liftingWithMonodromyAtP_of_degreeShifting (hP : ChangeOfWeight.T.LiftingWithWeightChange) (hD : T.IwahoriDegreeShifting) (l3 : RegularReciprocity.St.GaloisRepExistsConjUnramified) (iwP : AutomorphyLifting.T.PotentiallyIwahoriLevel) (hB : ChangeOfWeight.T.BcY) (b2 : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage)
    (b3 : DeRhamReciprocity.AvoidFieldsAndWitnesses) : T.LiftingWithMonodromyAtP :=
  liftingWithMonodromyAtP_of_hypotheses hP hD semistableConnectionAtP_holds l3 iwP hB b2 b3
end SemistableCompatibility.BlockY
end
section

open scoped Matrix Kronecker Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace SemistableCompatibility.Z.KroneckerGenericity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity
variable {p : ℕ} [Fact p.Prime]

theorem kronecker_mul_kronecker {n m : ℕ} (A C : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) (B D : Matrix (Fin m) (Fin m) (PadicHodge.Qp p)) :
    SemistableCompatibility.reindexedKronecker₂ A B * SemistableCompatibility.reindexedKronecker₂ C D = SemistableCompatibility.reindexedKronecker₂ (A * C) (B * D) := by
  simp only [SemistableCompatibility.reindexedKronecker₂, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]

theorem smul_kronecker_eq {n m : ℕ} (c : PadicHodge.Qp p) (A : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) (B : Matrix (Fin m) (Fin m) (PadicHodge.Qp p)) :
    c • SemistableCompatibility.reindexedKronecker₂ A B = SemistableCompatibility.reindexedKronecker₂ (c • A) B := by
  ext i j
  simp [SemistableCompatibility.reindexedKronecker₂, Matrix.kroneckerMap_apply, mul_assoc]

theorem eq_zero_of_kronecker_one_eq_zero {n m : ℕ} (hm : 0 < m) {Y : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)}
    (h : SemistableCompatibility.reindexedKronecker₂ Y (1 : Matrix (Fin m) (Fin m) (PadicHodge.Qp p)) = 0) : Y = 0 := by
  ext i j
  have := congrFun (congrFun h (finProdFinEquiv (i, ⟨0, hm⟩))) (finProdFinEquiv (j, ⟨0, hm⟩))
  simpa [SemistableCompatibility.reindexedKronecker₂, Matrix.kroneckerMap_apply] using this

theorem kronecker_pow_smul_relation {n m a b : ℕ} {R Y : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)} (R' : Matrix (Fin m) (Fin m) (PadicHodge.Qp p))
    (h : (p : PadicHodge.Qp p) ^ a • (R * Y) = (p : PadicHodge.Qp p) ^ b • (Y * R)) :
    (p : PadicHodge.Qp p) ^ a • (SemistableCompatibility.reindexedKronecker₂ R R' * SemistableCompatibility.reindexedKronecker₂ Y 1) = (p : PadicHodge.Qp p) ^ b • (SemistableCompatibility.reindexedKronecker₂ Y 1 * SemistableCompatibility.reindexedKronecker₂ R R') := by
  rw [kronecker_mul_kronecker, kronecker_mul_kronecker, mul_one, one_mul, smul_kronecker_eq, smul_kronecker_eq, h]

theorem kronecker_one_commute_kronecker_sum {n m : ℕ} {Y N : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)} (N' : Matrix (Fin m) (Fin m) (PadicHodge.Qp p))
    (h : Y * N = N * Y) :
    SemistableCompatibility.reindexedKronecker₂ Y 1 * (SemistableCompatibility.reindexedKronecker₂ N 1 + SemistableCompatibility.reindexedKronecker₂ 1 N') = (SemistableCompatibility.reindexedKronecker₂ N 1 + SemistableCompatibility.reindexedKronecker₂ 1 N') * SemistableCompatibility.reindexedKronecker₂ Y 1 := by
  rw [Matrix.mul_add, Matrix.add_mul, kronecker_mul_kronecker, kronecker_mul_kronecker, kronecker_mul_kronecker, kronecker_mul_kronecker, h]
  simp

theorem genL_of_genL_tensor (hW : SemistableCompatibility.T.WeilDeligneLaws p) {n m : ℕ} {H : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n} {ρ' : PadicHodge.LRep p m}
    {τ : PadicHodge.LRep p (n * m)} (hm : 0 < m) (ht : SemistableCompatibility.IsTensorOn (H : Set (PadicHodge.Γ p)) ρ ρ' τ) (r' : PadicHodge.Γ p → Matrix (Fin m) (Fin m) (PadicHodge.Qp p))
    (N' : Matrix (Fin m) (Fin m) (PadicHodge.Qp p)) (h' : PadicHodge.IsWeilDeligneRepOf H ρ' r' N') (hg : SemistableCompatibility.IsWeilDeligneGeneric H τ) : SemistableCompatibility.IsWeilDeligneGeneric H ρ := by
  intro r N hw Y hY hN
  exact eq_zero_of_kronecker_one_eq_zero hm (hg _ _ (hW.tens n m H ρ ρ' τ r N r' N' ht hw h') (SemistableCompatibility.reindexedKronecker₂ Y 1)
    (fun g hg a b hd => kronecker_pow_smul_relation (r' g) (hY g hg a b hd)) (kronecker_one_commute_kronecker_sum N' hN))

theorem isTensor_pull_tensorRep {n m : ℕ} (j : Qb →+* Ql p) (r : Rep n (Ol p)) (A : Rep m (Ol p)) (H : Set (PadicHodge.Γ p)) :
    SemistableCompatibility.IsTensorOn H (PadicHodge.localPullbackRep j r) (PadicHodge.localPullbackRep j A) (PadicHodge.localPullbackRep j (tn r A)) := fun g _ =>
  DeRhamReciprocity.GenericityAwayFromP.GenericityDescent.generic_tensor_eq_reindex_kronecker r A (PadicHodge.res j g)

theorem mem_of_ind {j : Qb →+* Ql p} {P : Ideal Zb} (hj : PadicHodge.Ind j P) : (p : Zb) ∈ P := by
  obtain ⟨P', -, hp', hj'⟩ := (PadicHodge.trans p).ind j
  exact (hj _).2 ((hj' _).1 hp')

theorem gnP_of_iso {n : ℕ} {K : Fld} {P : Ideal Zb} {r s : Rep n (Ol p)} (hiso : Iso (Gal K) (gen r) (gen s))
    (h : GnP K P s) : GnP K P r := by
  intro j hj R N hw Y hY hN
  obtain ⟨X, hX⟩ := hiso
  refine h j hj R N (SemistableCompatibility.WeilDeligneConjugationInvariance.isWeilDeligne_conj₂ X (fun g hg => ?_) hw) Y hY hN
  have h2 : PadicHodge.res j g ∈ loc K P := hg
  exact hX _ h2.2

theorem locH_mono {K L : Fld} (le : K ≤ L) (j : Qb →+* Ql p) (P : Ideal Zb) : PadicHodge.localGaloisComap j L P ≤ PadicHodge.localGaloisComap j K P :=
  fun g hg => by
    have h2 : PadicHodge.res j g ∈ loc L P := hg
    show PadicHodge.res j g ∈ loc K P
    exact ⟨h2.1, DeRhamReciprocity.GenericityAwayFromP.GenericityDescent.gal_anti le h2.2⟩

theorem gnP_of_le {n : ℕ} {K L : Fld} {P : Ideal Zb} {r : Rep n (Ol p)} (le : K ≤ L) (fL : FiniteDimensional ℚ L)
    (h : GnP L P r) : GnP K P r := by
  intro j hj R N hw Y hY hN
  exact h j hj R N (PhiModuleTheory.G.GenericityFromPurity₂.wd_res hw (locH_mono le j P) ((PadicHodge.trans p).op P j L hj fL).1) Y
    (fun g hg => hY g (locH_mono le j P hg)) hN

theorem gnP_of_gnP_tensor (hW : SemistableCompatibility.T.WeilDeligneLaws p) {n m : ℕ} {K : Fld} {P : Ideal Zb} {r : Rep n (Ol p)} {A : Rep m (Ol p)}
    {ν : HodgeTateWeightFamily p} (hm : 0 < m) (hP : P.IsMaximal) (hd : DrW K ν A) (h : GnP K P (tn r A)) : GnP K P r := by
  intro j hj
  obtain ⟨-, hdr⟩ := hd P hP (mem_of_ind hj)
  have hD := (hdr j hj).1
  obtain ⟨H', hle, hs⟩ := PhiModuleTheory.mono p m _ _ hD
  obtain ⟨r', J, hw'⟩ := hW.ex m _ H' _ hD.1 hle hs
  exact genL_of_genL_tensor hW hm (isTensor_pull_tensorRep j r A _) r' _ hw' (h j hj)

end SemistableCompatibility.Z.KroneckerGenericity
end
end
section

open scoped Matrix Kronecker Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace SemistableCompatibility.Z.ConjugateWeilDeligne
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity
variable {p : ℕ} [Fact p.Prime]

theorem conj_mem {L M : Fld} (hG : GalOver L M) {s : G} (hs : s ∈ Gal L) {g : G} (hg : g ∈ Gal M) :
    s⁻¹ * g * s ∈ Gal M := by
  have := hG.2 s⁻¹ ((Gal L).inv_mem hs) g hg
  rwa [inv_inv] at this

theorem conj_iff {L M : Fld} (hG : GalOver L M) {s : G} (hs : s ∈ Gal L) (g : G) :
    g ∈ Gal M ↔ s⁻¹ * g * s ∈ Gal M := by
  refine ⟨conj_mem hG hs, fun h => ?_⟩
  have := hG.2 s hs _ h
  rwa [show s * (s⁻¹ * g * s) * s⁻¹ = g by group] at this

theorem idx {L M : Fld} {c : ℕ} {σ : Fin c → G} (hG : GalOver L M) (hR : F.IsCosetRepresentativeSystem L M σ) {g : G} (hg : g ∈ Gal M)
    (a b : Fin c) : (σ a)⁻¹ * g * σ b ∈ Gal M ↔ a = b := by
  constructor
  · intro h
    have hc : (σ a)⁻¹ * σ b ∈ Gal M := by
      have := (Gal M).mul_mem ((Gal M).inv_mem (conj_mem hG (hR.1 a) hg)) h
      rwa [show ((σ a)⁻¹ * g * σ a)⁻¹ * ((σ a)⁻¹ * g * σ b) = (σ a)⁻¹ * σ b by group] at this
    obtain ⟨i, -, hu⟩ := hR.2 (σ b) (hR.1 b)
    rw [hu a hc, hu b (by show (σ b)⁻¹ * σ b ∈ Gal M; rw [inv_mul_cancel]; exact (Gal M).one_mem)]
  · rintro rfl
    exact conj_mem hG (hR.1 a) hg

theorem locH_le_of_loc_le_gal {L M : Fld} {P : Ideal Zb} (hl : loc L P ≤ Gal M) (j : Qb →+* Ql p) :
    PadicHodge.localGaloisComap j L P ≤ PadicHodge.localGaloisComap j M P := fun γ hγ => by
  have h2 : PadicHodge.res j γ ∈ loc L P := hγ
  show PadicHodge.res j γ ∈ loc M P
  exact ⟨h2.1, hl h2⟩


theorem isBlk_ind {L M : Fld} {c N n d : ℕ} {σ : Fin c → G} {e : Fin N ≃ Fin c × Fin (n * d)} {r : Rep n (Ol p)}
    {X : Rep d (Ol p)} {ρ : Rep N (Ol p)} {P : Ideal Zb} (hG : GalOver L M) (hR : F.IsCosetRepresentativeSystem L M σ) (hl : loc L P ≤ Gal M)
    (hI : F.IsInducedInBasis L M σ e (tn r X) ρ) (j : Qb →+* Ql p) :
    SemistableCompatibility.IsBlk (PadicHodge.localGaloisComap j L P : Set (PadicHodge.Γ p)) e (fun i => PadicHodge.localPullbackRep (j.comp (σ i : Qb →+* Qb)) (tn r X)) (PadicHodge.localPullbackRep j ρ) := by
  intro γ hγ s t
  have h2 : PadicHodge.res j γ ∈ loc L P := hγ
  change (gen ρ (PadicHodge.res j γ)).val s t = _
  rw [DeRhamReciprocity.GenericityAwayFromP.GenericFibreInduction.gen_ind hI h2.2 s t]
  by_cases h : (e s).1 = (e t).1
  · rw [if_pos ((idx hG hR (hl h2) _ _).2 h), if_pos h]
    show _ = (gen (tn r X) (PadicHodge.res (j.comp (σ (e s).1 : Qb →+* Qb)) γ)).val (e s).2 (e t).2
    rw [SemistableCompatibility.RestrictionConjugate.res_conj, h]
  · rw [if_neg (fun h' => h ((idx hG hR (hl h2) _ _).1 h')), if_neg h]

theorem wd_r {L : Fld} {n : ℕ} {r : Rep n (Ol p)} (hr : IsRep (Gal L) r) {s : G} (hs : s ∈ Gal L) {j : Qb →+* Ql p}
    {P : Ideal Zb} {R : PadicHodge.Γ p → Matrix (Fin n) (Fin n) (PadicHodge.Qp p)} {Nr : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)}
    (hw : PadicHodge.IsWeilDeligneRepOf (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j r) R Nr) :
    PadicHodge.IsWeilDeligneRepOf (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep (j.comp (s : Qb →+* Qb)) r) R Nr := by
  refine SemistableCompatibility.WeilDeligneConjugationInvariance.isWeilDeligne_conj₂ (gen r s)⁻¹ (fun γ hγ => ?_) hw
  have h2 : PadicHodge.res j γ ∈ loc L P := hγ
  apply Units.ext
  show (gen r (PadicHodge.res (j.comp (s : Qb →+* Qb)) γ)).val = _
  rw [SemistableCompatibility.RestrictionConjugate.res_conj, DeRhamReciprocity.GenericityAwayFromP.GenericFibreInduction.gen_conj hr.1 hs h2.2 hs]
  simp [PadicHodge.localPullbackRep]

theorem wd_x (hW : SemistableCompatibility.T.WeilDeligneLaws p) {L M : Fld} {d : ℕ} {X : Rep d (Ol p)} {ν : HodgeTateWeightFamily p} (hG : GalOver L M) {s : G}
    (hs : s ∈ Gal L) {P : Ideal Zb} (hP : P.IsMaximal) (hl : loc L P ≤ Gal M) (hd : DrW M ν X) {j : Qb →+* Ql p}
    (hj : PadicHodge.Ind j P) (hO : IsOpen (PadicHodge.localGaloisComap j L P : Set (PadicHodge.Γ p))) :
    ∃ R' N', PadicHodge.IsWeilDeligneRepOf (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep (j.comp (s : Qb →+* Qb)) X) R' N' := by
  obtain ⟨-, hdr⟩ := hd (s⁻¹ • P) (SemistableCompatibility.RestrictionConjugate.max_inv s hP) (SemistableCompatibility.RestrictionConjugate.nat_mem_inv s p (KroneckerGenericity.mem_of_ind hj))
  have hD := (hdr _ (SemistableCompatibility.RestrictionConjugate.ind_conj j s P hj)).1
  rw [SemistableCompatibility.RestrictionConjugate.localSubgroup_comp_inv_smul (conj_iff hG hs) j P] at hD
  obtain ⟨H', hle, hss⟩ := PhiModuleTheory.mono p d _ _ hD
  obtain ⟨r', J, hw'⟩ := hW.ex d _ H' _ hD.1 hle hss
  exact ⟨r', _, PhiModuleTheory.G.GenericityFromPurity₂.wd_res hw' (locH_le_of_loc_le_gal hl j) hO⟩

end SemistableCompatibility.Z.ConjugateWeilDeligne
end
end
section

open scoped Matrix Kronecker Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace SemistableCompatibility.Z.BlockMatrixInduction
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity PhiModuleTheory.G.BlockMatrixSucc
variable {p : ℕ} [Fact p.Prime]

theorem smul_blkM {I : Type} [Fintype I] [DecidableEq I] {N d : ℕ} (e : Fin N ≃ I × Fin d) (x : PadicHodge.Qp p)
    (A : I → Matrix (Fin d) (Fin d) (PadicHodge.Qp p)) : x • reindexedBlockDiagonal e A = reindexedBlockDiagonal e (x • A) := by
  ext s t
  simp only [Matrix.smul_apply, BlockMatrixWeilDeligne.blkM_apply, Pi.smul_apply]
  split_ifs <;> simp

theorem gnP_of_indR (hW : SemistableCompatibility.T.WeilDeligneLaws p) {n d c N : ℕ} {L M : Fld} {σ : Fin c → G} {e : Fin N ≃ Fin c × Fin (n * d)}
    {r : Rep n (Ol p)} {X : Rep d (Ol p)} {ρ : Rep N (Ol p)} {P : Ideal Zb} {ν : HodgeTateWeightFamily p} (hN : 0 < N)
    (hG : GalOver L M) (hR : F.IsCosetRepresentativeSystem L M σ) (hP : P.IsMaximal) (hr : IsRep (Gal L) r) (hd : DrW M ν X)
    (hl : loc L P ≤ Gal M) (hI : F.IsInducedInBasis L M σ e (tn r X) ρ) (h : GnP L P ρ) : GnP L P r := by
  intro j hj R Nr hw Y hY hNY
  have hO : IsOpen (PadicHodge.localGaloisComap j L P : Set (PadicHodge.Γ p)) := hw.1.1
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_fin, Fintype.card_prod] at hcard
  have hc : 0 < c := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hcard; omega
  have hdd : 0 < d := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero, mul_zero] at hcard; omega
  choose Rx Nx hx using fun i => ConjugateWeilDeligne.wd_x hW hG (hR.1 i) hP hl hd hj hO
  have hb := fun i => hW.tens n d _ _ _ _ R Nr (Rx i) (Nx i)
    (KroneckerGenericity.isTensor_pull_tensorRep (j.comp (σ i : Qb →+* Qb)) r X _) (ConjugateWeilDeligne.wd_r hr (hR.1 i) hw) (hx i)
  have hwd := BlockMatrixWeilDeligne.wd_blk hW hO c N (n * d) e _ _ _ _ (ConjugateWeilDeligne.isBlk_ind hG hR hl hI j) hb
  let i0 : Fin c := ⟨0, hc⟩
  have key := h j hj _ _ hwd (reindexedBlockDiagonal e fun i => if i = i0 then SemistableCompatibility.reindexedKronecker₂ Y 1 else 0) ?_ ?_
  · apply KroneckerGenericity.eq_zero_of_kronecker_one_eq_zero hdd
    ext u v
    have := congrFun (congrFun key (e.symm (i0, u))) (e.symm (i0, v))
    simpa [BlockMatrixWeilDeligne.blkM_apply] using this
  · intro g hg a b hdg
    rw [reindexedBlockDiagonal_mul₂, reindexedBlockDiagonal_mul₂, smul_blkM, smul_blkM]
    congr 1
    funext i
    simp only [Pi.smul_apply, Pi.mul_apply]
    split_ifs
    · exact KroneckerGenericity.kronecker_pow_smul_relation _ (hY g hg a b hdg)
    · simp
  · rw [reindexedBlockDiagonal_mul₂, reindexedBlockDiagonal_mul₂]
    congr 1
    funext i
    simp only [Pi.mul_apply]
    split_ifs
    · exact KroneckerGenericity.kronecker_one_commute_kronecker_sum _ hNY
    · simp

end SemistableCompatibility.Z.BlockMatrixInduction
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace SemistableCompatibility.Z

theorem gnL (p : ℕ) [Fact p.Prime] : LocalGenericity p where
  iso _ _ _ _ _ _ _ _ hi h := KroneckerGenericity.gnP_of_iso hi h
  down _ _ _ _ _ le fL h := KroneckerGenericity.gnP_of_le le fL h
  left _ _ _ _ _ _ _ hm _ hP _ _ hd h := KroneckerGenericity.gnP_of_gnP_tensor (SemistableCompatibility.A.weilDeligneLaws_holds p) hm hP hd h
  ind _ _ _ _ _ _ _ _ _ _ _ _ _ hN _ _ hG hR hP hr _ _ hd hl hI h :=
    BlockMatrixInduction.gnP_of_indR (SemistableCompatibility.A.weilDeligneLaws_holds p) hN hG hR hP hr hd hl hI h

end SemistableCompatibility.Z
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace SemistableCompatibility.ResidueDegreeFormula
variable {p : ℕ} [Fact p.Prime]

theorem res_smul_pow_sub_pow_mem_of_deg {P : Ideal Zb} {j : Qb →+* Ql p} (hj : PadicHodge.Ind j P) {γ : PadicHodge.Γ p} {a b : ℕ}
    (h : PadicHodge.Deg γ a b) (z : Zb) : (PadicHodge.res j γ • z) ^ p ^ b - z ^ p ^ a ∈ P := by
  apply (hj _).2
  have c : (((PadicHodge.res j γ • z) ^ p ^ b - z ^ p ^ a : Zb) : Qb) = (PadicHodge.res j γ (z : Qb)) ^ p ^ b - (z : Qb) ^ p ^ a := rfl
  rw [c, map_sub, map_pow, map_pow, PadicHodge.res_spec j γ]
  exact h (j z) (RegularReciprocity.WeilDeligneComparison₂.algebraicIntegerNormLeOne_holds p j z)

theorem mem_asIdeal_iff_norm_lt_one_of_ind (x : WeilDeligneTheory.Pt) {j : Qb →+* Ql p} (hj : PadicHodge.Ind j x.P) :
    ∀ y : NumberField.RingOfIntegers x.k, y ∈ x.v.asIdeal ↔ ‖j ((y : x.k) : Qb)‖ < 1 := by
  intro y
  rw [← x.ov, Ideal.under_def, Ideal.mem_comap, hj]
  rfl

theorem deg_res (x : WeilDeligneTheory.Pt) (j : Qb →+* Ql p) (hj : PadicHodge.Ind j x.P) : ∃ f : ℕ, 0 < f ∧ x.q = p ^ f ∧
    ∀ γ ∈ PadicHodge.localGaloisComap j x.k x.P, ∀ a b : ℕ, PadicHodge.Deg γ a b →
      PadicHodge.res j γ ∈ x.W ∧ (f : ℤ) * WeilDeligneTheory.deg x.k x.P (PadicHodge.res j γ) = (a : ℤ) - b := by
  have hv := mem_asIdeal_iff_norm_lt_one_of_ind x hj
  have hl : (p : Zb) ∈ x.P := by
    rw [hj]
    have e1 : j ((p : Zb) : Qb) = (p : Ql p) := by
      rw [show ((p : Zb) : Qb) = (p : Qb) from map_natCast (algebraMap Zb Qb) p, map_natCast]
    rw [e1]
    exact PeriodModule.PrincipalUnitRoots.norm_p_lt_one₃
  obtain ⟨⟨f, hq⟩, -⟩ := EichlerShimuraIwahori.rDw p x.k x.v (ChangeOfWeight.PowerIdealIndex.ovr hv hj) hl
  have hR := ChangeOfWeight.PowerIdealIndex.rdx_locH_of_qw_eq_pow hv hj hq
  have hqq : x.q = p ^ f := by
    rw [← hq]; show GaloisComparison.qq x.k x.P = _; unfold GaloisComparison.qq; rw [x.ov]; rfl
  refine ⟨f, hR.1.1, hqq, fun γ hγ a b hd => ?_⟩
  have f0 := hR.1.1
  obtain ⟨c, hc⟩ := SemistableCompatibility.DegreeUniquenessResidue.dvd_deg hR hγ hd
  have hG : PadicHodge.res j γ ∈ Gal x.k := (LarsenPink.mem_localGaloisSubgroup_iff hj).1 hγ
  have hdv : f ∣ b + (f - 1) * a := by
    refine Int.natCast_dvd_natCast.1 ⟨c + a, ?_⟩
    push_cast [Nat.cast_sub (show 1 ≤ f by omega)]
    linear_combination hc
  obtain ⟨b', hb'⟩ := hdv
  have hbZ : ((b : ℤ) + ((f : ℤ) - 1) * a) = f * b' := by
    have := congrArg (fun t : ℕ => (t : ℤ)) hb'
    push_cast [Nat.cast_sub (show 1 ≤ f by omega)] at this
    exact this
  have key : WeilDeligneTheory.IsDeg x.k x.P (PadicHodge.res j γ) ((a : ℤ) - b') := by
    refine ⟨hG, a, b', rfl, fun z => ?_⟩
    have e1 : GaloisComparison.qq x.k x.P ^ b' = p ^ b * p ^ ((f - 1) * a) := by
      rw [show GaloisComparison.qq x.k x.P = x.q from rfl, hqq, ← pow_mul, ← hb', pow_add]
    have e2 : GaloisComparison.qq x.k x.P ^ a = p ^ a * p ^ ((f - 1) * a) := by
      rw [show GaloisComparison.qq x.k x.P = x.q from rfl, hqq, ← pow_mul, ← pow_add]
      congr 1
      have : 1 ≤ f := f0
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le this
      simp only [Nat.add_sub_cancel_left]; ring
    rw [e1, e2, pow_mul (PadicHodge.res j γ • z) (p ^ b), pow_mul z (p ^ a)]
    obtain ⟨u, hu⟩ := sub_dvd_pow_sub_pow ((PadicHodge.res j γ • z) ^ p ^ b) (z ^ p ^ a) (p ^ ((f - 1) * a))
    rw [hu]
    exact x.P.mul_mem_right _ (res_smul_pow_sub_pow_mem_of_deg hj hd z)
  have hW : PadicHodge.res j γ ∈ x.W := (WeilDeligneTheory.weil.mem x _).2 ⟨_, key⟩
  refine ⟨hW, ?_⟩
  rw [WeilDeligneTheory.weil.uniq x _ _ key]
  linear_combination hbZ

end SemistableCompatibility.ResidueDegreeFormula
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace SemistableCompatibility.PullbackPowerCommute
variable {p n : ℕ} [Fact p.Prime]

theorem map_back (ι : Ql p ≃+* ℂ) (A : Matrix (Fin n) (Fin n) (Ql p)) (T : Matrix (Fin n) (Fin n) ℂ) (a b : ℕ)
    (h : (p : ℂ) ^ a • (A.map ι * T) = (p : ℂ) ^ b • (T * A.map ι)) :
    (p : Ql p) ^ a • (A * T.map ι.symm) = (p : Ql p) ^ b • (T.map ι.symm * A) := by
  have := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M.map ι.symm) h
  have hb : (A.map ι).map ι.symm = A := by ext; simp
  have hs : ∀ (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ), (c • M).map ι.symm = ι.symm c • M.map ι.symm := by
    intro c M; ext; simp
  have hm : ∀ M M' : Matrix (Fin n) (Fin n) ℂ, (M * M').map ι.symm = M.map ι.symm * M'.map ι.symm :=
    fun M M' => Matrix.map_mul (f := ι.symm.toRingHom)
  simp only [hs, hm, hb, map_pow, map_natCast] at this
  exact this

theorem map_comm (ι : Ql p ≃+* ℂ) (A : Matrix (Fin n) (Fin n) (Ql p)) (T : Matrix (Fin n) (Fin n) ℂ)
    (h : T * A.map ι = A.map ι * T) : T.map ι.symm * A = A * T.map ι.symm := by
  have := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M.map ι.symm) h
  have hb : (A.map ι).map ι.symm = A := by ext; simp
  have hm : ∀ M M' : Matrix (Fin n) (Fin n) ℂ, (M * M').map ι.symm = M.map ι.symm * M'.map ι.symm :=
    fun M M' => Matrix.map_mul (f := ι.symm.toRingHom)
  simp only [hm, hb] at this
  exact this

theorem ne_back (ι : Ql p ≃+* ℂ) (T : Matrix (Fin n) (Fin n) ℂ) (h : T ≠ 0) : T.map ι.symm ≠ 0 := by
  intro e; apply h; ext i k
  have := congrFun (congrFun e i) k
  simpa using this

theorem zpow_q {f : ℕ} {d : ℤ} {a b : ℕ} (hdg : (f : ℤ) * d = (a : ℤ) - b) :
    (p : ℂ) ^ b * ((p ^ f : ℕ) : ℂ) ^ d = (p : ℂ) ^ a := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_pow, ← zpow_natCast (p : ℂ) f, ← zpow_mul, hdg, ← zpow_natCast (p : ℂ) b, ← zpow_add₀ hp0,
    add_sub_cancel, zpow_natCast]

end SemistableCompatibility.PullbackPowerCommute

namespace SemistableCompatibility.Z

theorem unlinked_of_generic_at_p (p : ℕ) [Fact p.Prime] : ∀ n (x : WeilDeligneTheory.Pt) j (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) V, PadicHodge.Ind j x.P →
    IsWeilDeligneRepAtPlaceOverP x j ι r V → IsWeilDeligneGeneric (PadicHodge.localGaloisComap j x.k x.P) (PadicHodge.localPullbackRep j r) → SymmetricPowerDeduction.Loc.Unlinked (l := WeilDeligneTheory.locOf x) V.par := by
  intro n x j ι r V hj hPW hG a ha b hb hp
  obtain ⟨R, N, hW, hN, hR⟩ := hPW
  obtain ⟨T, t0, t1, t2⟩ := PhiModuleTheory.N.PrecedingSegmentsIntertwiner.good_of_prec V ha hb hp
  obtain ⟨f, -, hq, hdeg⟩ := SemistableCompatibility.ResidueDegreeFormula.deg_res x j hj
  refine SemistableCompatibility.PullbackPowerCommute.ne_back ι T t0 (hG R N hW (T.map ι.symm) (fun g hg a' b' hd => ?_) ?_)
  · obtain ⟨hw, hdg⟩ := hdeg g hg a' b' hd
    have e := t2 ⟨_, hw⟩
    rw [hR g hg ⟨_, hw⟩ rfl] at e
    have hq' : GaloisComparison.qq x.k x.P = p ^ f := hq
    rw [hq'] at e
    refine SemistableCompatibility.PullbackPowerCommute.map_back ι (R g) T a' b' ?_
    rw [e, smul_smul, SemistableCompatibility.PullbackPowerCommute.zpow_q hdg]
  · rw [hN] at t1
    exact SemistableCompatibility.PullbackPowerCommute.map_comm ι N T t1

end SemistableCompatibility.Z
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace SemistableCompatibility.ConjugateVanishing
variable {p n : ℕ} [Fact p.Prime]

theorem eq_zero_of_twisted_commute {x : WeilDeligneTheory.Pt} {j : Qb →+* Ql p} {ι : Ql p ≃+* ℂ} {R : PadicHodge.Γ p → Matrix (Fin n) (Fin n) (Ql p)}
    {N : Matrix (Fin n) (Fin n) (Ql p)} {V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n} (hj : PadicHodge.Ind j x.P) (hR : SemistableCompatibility.Z.IsTransportedWeilDeligneRep x j ι R N V)
    (c : ℝ) (hs : ∀ a ∈ V.par, |a.2 - c| < 1 / 2) (Y : Matrix (Fin n) (Fin n) (Ql p))
    (hY : ∀ g ∈ PadicHodge.localGaloisComap j x.k x.P, ∀ a b, PadicHodge.Deg g a b → (p : Ql p) ^ a • (R g * Y) = (p : Ql p) ^ b • (Y * R g))
    (hYN : Y * N = N * Y) : Y = 0 := by
  obtain ⟨hN, hρ⟩ := hR
  obtain ⟨f, -, hq, -⟩ := SemistableCompatibility.ResidueDegreeFormula.deg_res x j hj
  have hPhi := WeilDeligneTheory.weil.phi x
  let F : x.W := ⟨WeilDeligneTheory.Phi x.k x.P, hPhi.1⟩
  have hD : (F : G) ∈ x.D := (WeilDeligneTheory.weil.le x).2 hPhi.1
  obtain ⟨γ, hγ⟩ : (F : G) ∈ (PadicHodge.res j).range := ((PadicHodge.trans p).range x.P j hj).symm ▸ hD.1
  have hγH : γ ∈ PadicHodge.localGaloisComap j x.k x.P := by
    show PadicHodge.res j γ ∈ AutomorphyLiftingStatement.loc x.k x.P
    rw [hγ]; exact hD
  have := x.fd
  have := x.max
  obtain ⟨-, a1, b1, hab, hz⟩ := WeilDeligneTheory.isDeg_deg (k := x.k) (P := x.P) hPhi.1
  rw [hPhi.2.1] at hab
  have hdγ : PadicHodge.Deg γ (f * a1) (f * b1) := by
    refine RegularReciprocity.WeilDeligneComparison₂.frobeniusDegreeResidue_holds p x.P j γ (f * a1) (f * b1) (f * a1) (f * b1) x.max hj (fun z => ?_) (Nat.add_comm _ _)
    have e := hz z
    rw [show GaloisComparison.qq x.k x.P = p ^ f from hq, ← pow_mul, ← pow_mul] at e
    have hγ' : DworkFamily.St.res j γ = F := hγ
    rw [hγ']; exact e
  have hb1 : b1 = a1 + 1 := by omega
  subst hb1
  have hp0 : (p : Ql p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e := hY γ hγH _ _ hdγ
  rw [mul_add, mul_one, pow_add, ← smul_smul] at e
  have e' : R γ * Y = (p : Ql p) ^ f • (Y * R γ) := smul_right_injective _ (pow_ne_zero _ hp0) e
  have hYR : Y * R γ = ((p : Ql p) ^ f)⁻¹ • (R γ * Y) := by
    rw [e', smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hp0), one_smul]
  have hTA := PhiModuleTheory.N.ComponentEigenvectors₄.map_entry ι hYR
  rw [map_inv₀, map_pow, map_natCast] at hTA
  have hρF : V.ρ F = (R γ).map ι := hρ γ hγH F hγ.symm
  have hTN := PhiModuleTheory.N.ComponentEigenvectors₄.map_entry ι (c := 1) (X := Y) (Y := N) (Z := N) (by rw [one_smul]; exact hYN)
  rw [map_one, one_smul] at hTN
  have hqC : (x.q : ℂ) = (p : ℂ) ^ f := by rw [show x.q = p ^ f from hq]; push_cast; rfl
  have h0 := SemistableCompatibility.GenericParameterCore.eq_zero_of_twisted_commute_frobenius V c hs F hPhi.2.1 (Y.map ι) (by rw [hρF, hTA, hqC])
    (by rw [hN]; exact hTN)
  ext i k
  have := congrFun (congrFun h0 i) k
  simpa using this

theorem conj_zero {A : Matrix (Fin n) (Fin n) (Ql p)} (X : GL (Fin n) (Ql p)) (h : X.val * A * (X⁻¹).val = 0) :
    A = 0 := by
  have : A = (X⁻¹).val * (X.val * A * (X⁻¹).val) * X.val := by
    simp only [← mul_assoc, Units.inv_mul, one_mul]
    rw [mul_assoc, Units.inv_mul, mul_one]
  rw [this, h, mul_zero, zero_mul]

end SemistableCompatibility.ConjugateVanishing

namespace SemistableCompatibility.Z

theorem expC_of_pw (p : ℕ) [Fact p.Prime] : ∀ n (x : WeilDeligneTheory.Pt) j (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) V, PadicHodge.Ind j x.P →
    IsWeilDeligneRepAtPlaceOverP x j ι r V → RegularReciprocity.FullCompatibilityAwayFromP.ExponentsWithinHalf (l := WeilDeligneTheory.locOf x) V.par → IsWeilDeligneGeneric (PadicHodge.localGaloisComap j x.k x.P) (PadicHodge.localPullbackRep j r) := by
  intro n x j ι r V hj hPW hE R' N' hW' Y hY hYN
  obtain ⟨R, N, hW, hR⟩ := hPW
  obtain ⟨c, hs⟩ := hE
  obtain ⟨X, hX1, hX2⟩ := (SemistableCompatibility.A.weilDeligneLaws_holds p).uq n _ _ R' N' R N hW' hW
  have XXi : X.val * (X⁻¹).val = 1 := X.mul_inv
  have XiX : (X⁻¹).val * X.val = 1 := X.inv_mul
  have hXi : ∀ {A A' : Matrix (Fin n) (Fin n) (Ql p)}, A * X.val = X.val * A' → (X⁻¹).val * A = A' * (X⁻¹).val :=
    fun {A A'} h => by
      calc (X⁻¹).val * A = (X⁻¹).val * A * (X.val * (X⁻¹).val) := by rw [XXi, mul_one]
        _ = (X⁻¹).val * (A * X.val) * (X⁻¹).val := by simp only [mul_assoc]
        _ = (X⁻¹).val * (X.val * A') * (X⁻¹).val := by rw [h]
        _ = A' * (X⁻¹).val := by simp only [← mul_assoc, XiX, one_mul]
  refine SemistableCompatibility.ConjugateVanishing.conj_zero X (SemistableCompatibility.ConjugateVanishing.eq_zero_of_twisted_commute hj hR c hs _ (fun g hg a b hd => ?_) ?_)
  · have h2 := hX2 g hg ⟨a, b, hd⟩
    have h3 := hY g hg a b hd
    have l1 : R g * (X.val * Y * (X⁻¹).val) = X.val * (R' g * Y) * (X⁻¹).val := by
      rw [← mul_assoc, ← mul_assoc, h2]; simp only [mul_assoc]
    have l2 : X.val * Y * (X⁻¹).val * R g = X.val * (Y * R' g) * (X⁻¹).val := by
      rw [mul_assoc, hXi h2]; simp only [mul_assoc]
    rw [l1, l2, ← smul_mul_assoc, ← mul_smul_comm, h3, mul_smul_comm, smul_mul_assoc]
  · have h4 := hXi hX1
    calc X.val * Y * (X⁻¹).val * N = X.val * (Y * N') * (X⁻¹).val := by
          rw [mul_assoc, h4]; simp only [mul_assoc]
      _ = N * (X.val * Y * (X⁻¹).val) := by
          rw [hYN, ← mul_assoc, ← mul_assoc, ← hX1]; simp only [mul_assoc]

end SemistableCompatibility.Z
end
end
section

namespace SemistableCompatibility.Z
theorem localDictionaryAtP_holds (p : ℕ) [Fact p.Prime] : LocalDictionaryAtP p :=
  ⟨exists_rd_of_isWD p, pw_par_unique p, support_eq_of_trace_eq_chP p, rkP_par_eq_rkJ p, exists_tyL_of_pw p, unlinked_of_generic_at_p p, expC_of_pw p, exists_pw_restrict p (exists_rd_of_isWD p), par_mem_of_direct_sum p, gnP_of_rank_one p⟩
theorem allLoc : AllLoc := fun p _ => localDictionaryAtP_holds p
theorem allGn : AllLocalGenericity := fun p _ => gnL p
end SemistableCompatibility.Z
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility.GenericLiftingAtP
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.N DeRhamReciprocity.DeRhamPotentialAutomorphy DeRhamReciprocity.N.PairWithSeed DeRhamReciprocity.DeRhamPotentialAutomorphy.IsomorphicLatticeTransfer
open SemistableCompatibility (DrW StBase IsWeilDelignePure)

section
variable {p : ℕ} [Fact p.Prime]

theorem generic_at_prime_of_lifting (T : SharedTransferHypotheses) (hG : SemistableCompatibility.Z.AllLocalGenericity) (hLY : SemistableCompatibility.Z.GenericityLiftingAtP) (ssl : LatticesWithEqualReductions False) (hD : DrL) (hI : StIso) {n₀ m₀ N : ℕ}
    (h : N = n₀ * m₀) (ι : Ql p ≃+* ℂ) (K : _root_.CharactersWithLocalConditions.Fld) [NumberField K] (μ μ' : _root_.LocalLiftingRing.HodgeTateWeightFamily p) (w : ℤ) (R R' : _root_.AutomorphyLiftingStatement.Rep N (_root_.AutomorphyLiftingStatement.Ol p))
    (π' : Cusp K (_root_.Fin N)) (hN : 1 < N) (hK : _root_.PolarisedDeformation.Fd K) (hMu : _root_.DeRhamReciprocity.ContainsTwoPRootsOfUnity p K) (rR : _root_.AutomorphyLiftingStatement.IsRep (_root_.CharactersWithLocalConditions.Gal K) R)
    (rR' : _root_.AutomorphyLiftingStatement.IsRep (_root_.CharactersWithLocalConditions.Gal K) R') (uR : AutomorphyLifting.UnrAe K R) (hA : _root_.DeRhamReciprocity.IsAttachedToUnitaryCuspForm False K ι (_root_.AutomorphyLifting.E.hf N) μ' R' π') (hcong : _root_.DeRhamReciprocity.Cong K R R')
    (hsp : RegularElementsSpan₂ K R R') (hmg : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → MonEq K P R R' ∧ IsPotentiallyGenericAt K P R')
    (dR : DrW K μ R) (reg : DworkFamily.IsRegularHodgeTate N μ) (dR' : DrW K μ' R') (pR' : IsPureOverP ι K w R')
    (hst : StBase (h ▸ R') (h ▸ R)) (P₀ : Ideal Zb) (hP₀ : P₀.IsMaximal) (hp₀ : (p : Zb) ∈ P₀) :
    SemistableCompatibility.Z.GnP K P₀ R := by
  subst h
  obtain ⟨S, S', rS, rS', iS, iS', hcg⟩ := ssl p (n₀ * m₀) K (_root_.AutomorphyLifting.E.hf (n₀ * m₀)) R R' hK rR rR' (fun f => f.elim) hcong
  have hnm : 0 < n₀ * m₀ := by omega
  have iso := T.isoL p _ ι K R R' S S' hnm rS rS' rR iS iS' hK
  have iso' := T.isoL p _ ι K S' S' R' R' hnm rR' rR' rS' (_root_.DeRhamReciprocity.N.PairWithSeed.iso_symm iS') (_root_.DeRhamReciprocity.N.PairWithSeed.iso_symm iS') hK
  have hA' : _root_.DeRhamReciprocity.IsAttachedToUnitaryCuspForm False K ι (_root_.AutomorphyLifting.E.hf (n₀ * m₀)) μ' S' π' := iso'.2.2.2.2.2.2.2 K False _ _ π' le_rfl hA
  have dS : DrW K μ S := (((hD p ι K hK).1 _ R μ rR dR).2.1 S rS iS).1
  have dS' := ((hD p ι K hK).1 _ R' μ' rR' dR').2.1 S' rS' iS'
  have pS' : IsPureOverP ι K w S' := dS'.2 w pR'
  have stS : StBase (n₀ := n₀) (m := m₀) S' S := hI p n₀ m₀ K R R' S S' hK rR rR' rS rS' iS iS' hst
  have gn := hLY p n₀ m₀ ι K μ μ' S S' π' P₀ hN hK hMu rS (iso.1 uR) hA' hcg.1
    (iso.2.1 hsp) (fun P hP hp => ⟨iso.2.2.1 P (hmg P hP hp).1, iso.2.2.2.1 P (hmg P hP hp).2⟩) dS reg dS'.1
    (fun P j hP hp hj => by
      obtain ⟨H, -, -, hH⟩ := pS' P hP hp j hj
      exact ⟨H, w, hH⟩) stS hP₀ hp₀
  exact (hG p).iso _ K P₀ R S hK.1.fd rR rS iS gn

end

def PotentialGenericityAtPlace : Prop := ∀ (p n m n₀ m₀ : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : _root_.CharactersWithLocalConditions.Fld) [NumberField K] (μ μ' ν : _root_.LocalLiftingRing.HodgeTateWeightFamily p) (e : ℤ)
  (ρ B : _root_.AutomorphyLiftingStatement.Rep n (_root_.AutomorphyLiftingStatement.Ol p)) (A : _root_.AutomorphyLiftingStatement.Rep m (_root_.AutomorphyLiftingStatement.Ol p)) (π : Cusp K (_root_.Fin n)) (α : Cusp K (_root_.Fin m)) (h : n * m = n₀ * m₀) (P₀ : Ideal Zb),
  1 < n → 2 * n + 1 < m → _root_.PolarisedDeformation.Fd K → _root_.DeRhamReciprocity.ContainsTwoPRootsOfUnity p K → _root_.AutomorphyLiftingStatement.IsRep (_root_.CharactersWithLocalConditions.Gal K) ρ → AutomorphyLifting.UnrAe K ρ → DrW K μ ρ → (∀ j, (μ j).card = n) →
  _root_.DeRhamReciprocity.IsAttachedToUnitaryCuspForm False K ι e μ' B π → DrW K μ' B → IsPureOverP ι K e B → RegularElementsSpan₂ K ρ B →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → MonEq K P ρ B ∧ IsGenericAfterTensoring ι K P B) →
  IsInitialAutomorphicRep True K ι (_root_.AutomorphyLifting.E.hf (n * m) - e) ν A α → _root_.DeRhamReciprocity.Cong K (_root_.PolarisedDeformation.tn ρ A) (_root_.PolarisedDeformation.tn B A) →
  (∀ j, (_root_.PolarisedDeformation.multisetSumset (μ j) (ν j)).Nodup ∧ (_root_.PolarisedDeformation.multisetSumset (μ' j) (ν j)).Nodup) → StBase (h ▸ _root_.PolarisedDeformation.tn B A) (h ▸ _root_.PolarisedDeformation.tn ρ A) →
  P₀.IsMaximal → (p : Zb) ∈ P₀ → SemistableCompatibility.Z.GnP K P₀ ρ

theorem potentialGenericityAtPlace_of_lifting (T : SharedTransferHypotheses) (hG : SemistableCompatibility.Z.AllLocalGenericity) (hLY : SemistableCompatibility.Z.GenericityLiftingAtP) (ssl : LatticesWithEqualReductions False) (trn : TrN) (hD : DrL) (hI : StIso) : PotentialGenericityAtPlace := by
  intro p n m n₀ m₀ _ ι K _ μ μ' ν e ρ B A π α h P₀ hn hm hK hMu rρ uρ dρ hμc hB dB pB hspan hmon hsd hcong
    hnod hst hP₀ hp₀
  have fK : FiniteDimensional ℚ K := hK.1.fd
  have rB : _root_.AutomorphyLiftingStatement.IsRep (_root_.CharactersWithLocalConditions.Gal K) B := hB.att.1
  have rA : _root_.AutomorphyLiftingStatement.IsRep (_root_.CharactersWithLocalConditions.Gal K) A := hsd.aut.att.1
  have hn0 : 0 < n := by omega
  have hm0 : 0 < m := by omega
  have sp := T.spanT p m n K A ρ B hm0 fK rA rρ rB
  have jd := T.jd1 T.jd0 p m (n + n) K A (_root_.DeRhamReciprocity.repDirectSum ρ B) fK rA sp.2.2.1 hsd.big
  have hdens : _root_.DeRhamReciprocity.Dens K A (_root_.DeRhamReciprocity.repDirectSum ρ B) := jd.1 (by omega)
  have hspT : RegularElementsSpan₂ K (_root_.PolarisedDeformation.tn ρ A) (_root_.PolarisedDeformation.tn B A) := sp.2.1 hdens hspan
  have tρ := T.auxiliaryHypothesis₃ p n m K ρ B A hK rρ rB rA
  have tB := T.auxiliaryHypothesis₃ p n m K B B A hK rB rB rA
  have rT : _root_.AutomorphyLiftingStatement.IsRep (_root_.CharactersWithLocalConditions.Gal K) (_root_.PolarisedDeformation.tn ρ A) := tρ.1
  have rTB : _root_.AutomorphyLiftingStatement.IsRep (_root_.CharactersWithLocalConditions.Gal K) (_root_.PolarisedDeformation.tn B A) := tB.1
  have irrTB : _root_.AutomorphyLiftingStatement.Irr (_root_.CharactersWithLocalConditions.Gal K) (_root_.AutomorphyLiftingStatement.gen (_root_.PolarisedDeformation.tn B A)) :=
    (T.spanT p m (n * m) K A (_root_.PolarisedDeformation.tn B A) (_root_.PolarisedDeformation.tn B A) hm0 fK rA rTB rTB).2.2.2 (_root_.DeRhamReciprocity.RestrictionAndIsomorphism.isIrreducibleOnCyclotomicTower_of_spans hspT.2)
  have irrA : _root_.AutomorphyLiftingStatement.Irr (_root_.CharactersWithLocalConditions.Gal K) (_root_.AutomorphyLiftingStatement.gen A) := (T.spanT p m m K A A A hm0 fK rA rA rA).2.2.2 jd.2.2.1
  obtain ⟨Ψ, hΨ, -⟩ := (trn p ι K hK).2.1 n m e _ μ' ν B A π α hn0 hm0 hB (_root_.DeRhamReciprocity.N.PairWithSeed.automorphicBlock_of_automorphic hsd.aut)
    (fun j => (hnod j).2) irrTB
  obtain ⟨ν', pA, hν'⟩ := hsd.pcr
  rw [hν' trivial] at pA
  have dA : DrW K ν A := fun P hP hp => (pA P hP hp).2
  have pAp : IsPureOverP ι K (_root_.AutomorphyLifting.E.hf (n * m) - e) A :=
    ((hD p ι K hK).1 m A ν rA dA).2.2.2.2.2.1 _ ν α hm0 hsd.aut hsd.sph irrA
  have tenρ := ((hD p ι K hK).1 n ρ μ rρ dρ).2.2.1 m A ν rA dA
  have tenB := ((hD p ι K hK).1 n B μ' rB dB).2.2.1 m A ν rA dA
  have pTB := tenB.2 e _ pB pAp
  have he : e + (_root_.AutomorphyLifting.E.hf (n * m) - e) = _root_.AutomorphyLifting.E.hf (n * m) := add_sub_cancel _ _
  rw [he] at hΨ pTB
  have isoA := T.isoL p m ι K A A A A hm0 rA rA rA _root_.DeRhamReciprocity.RestrictionAndIsomorphism.iso_refl _root_.DeRhamReciprocity.RestrictionAndIsomorphism.iso_refl hK
  have unrA : AutomorphyLifting.UnrAe K A := isoA.2.2.2.2.2.2.1 _ _ _ hsd.aut
  have h1nm : 1 < n * m := lt_of_lt_of_le hn (Nat.le_mul_of_pos_right n hm0)
  exact (hG p).left _ _ K P₀ ρ A ν hm0 fK hP₀ rρ rA dA <| generic_at_prime_of_lifting T hG hLY ssl hD hI h ι K _ _ _ (_root_.PolarisedDeformation.tn ρ A) (_root_.PolarisedDeformation.tn B A) Ψ h1nm hK hMu rT rTB
    (tρ.2.2.2.1 uρ unrA) hΨ hcong hspT
    (fun P hP hp => ⟨tρ.2.2.1 P (hmon P hP hp).1, (hmon P hP hp).2 m K A le_rfl fK rA (hsd.pure P hP hp)⟩)
    tenρ.1 (isRegularHodgeTate_sumset hμc hsd.aut.reg (fun j => (hnod j).1)) tenB.1 pTB hst P₀ hP₀ hp₀

end SemistableCompatibility.GenericLiftingAtP
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
set_option linter.unusedVariables false

noncomputable section
namespace SemistableCompatibility.LatticeGenericityOverFields
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.N DeRhamReciprocity.DeRhamPotentialAutomorphy

def LatticeGenericityAtPlace : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (μ : HodgeTateWeightFamily p) (K : Fld) (ρ : DworkFamily.St.Rep p n)
  (r : Rep n (Ol p)) (P : Ideal Zb), 1 < n → Fd K → ContainsTwoPRootsOfUnity p K → RegularReciprocity.St.RegGeom .dR K μ ρ → RegularReciprocity.St.IrrInf K ρ →
  IsRep (Gal K) r → RegularReciprocity.St.Iso K ρ (gen r) → P.IsMaximal → (p : Zb) ∈ P → SemistableCompatibility.Z.GnP K P r

theorem rps_comp_equiv {I I' : Type} {L M : Fld} {σ : I → G} (ε : I' ≃ I) (h : IsCosetRepresentativeSystem L M σ) : IsCosetRepresentativeSystem L M (σ ∘ ε) := by
  refine ⟨fun i => h.1 (ε i), fun g hg => ?_⟩
  obtain ⟨i, hi, u⟩ := h.2 g hg
  refine ⟨ε.symm i, by simpa using hi, fun i' hi' => ?_⟩
  have e : ε i' = i := u (ε i') hi'
  rw [← e, Equiv.symm_apply_apply]

theorem indR_comp_equiv {A I I' : Type} [CommRing A] {N d : ℕ} {L M : Fld} {σ : I → G} (ε : I' ≃ I)
    {e : Fin N ≃ I × Fin d} {Z : Rep d A} {B : Rep N A} (h : IsInducedInBasis L M σ e Z B) :
    IsInducedInBasis L M (σ ∘ ε) (e.trans (Equiv.prodCongr ε.symm (Equiv.refl _))) Z B := by
  intro g hg s t
  simpa using h g hg s t

theorem fdAllP (i : DeRhamReciprocity.DeRhamPotentialAutomorphy.In) (gd : SemistableCompatibility.T.RegularDeRhamDictionary) (fu : DeRhamReciprocity.DeRhamPotentialAutomorphy.FrUp) (fx : DeRhamReciprocity.DeRhamPotentialAutomorphy.FrEx) (xl : DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamAuxiliaryInduction) (pre : DeRhamInducedPairPreparation.OneFillerPreparation)
    (hY : DeRhamUntensorStatements.IuY) (pt : GenericLiftingAtP.PotentialGenericityAtPlace) (hG : SemistableCompatibility.Z.AllLocalGenericity) : LatticeGenericityAtPlace := by
  intro p n _ ι μ K ρ r P hn hK hMu geo irr rr iso hP hp
  have T := i.old.sharedTransfer
  have fK : FiniteDimensional ℚ K := hK.1.fd
  obtain ⟨unr, dr, rg, irrH⟩ := gd T p n μ K ρ r hn hK geo irr rr iso
  have inv : ∀ j, ∀ g ∈ Gal K, μ (j.comp (g : Qb →+* Qb)) = μ j := fun j g hg =>
    ((T.win.hodge.uniq p n .dR .dR K μ μ ρ fK (RegularReciprocity.regGeom_iff.1 geo).1 (RegularReciprocity.regGeom_iff.1 geo).1).2 j
      (j.comp (g : Qb →+* Qb)) fun x hx => by
        have hx' : g x = x := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x hx
        show j x = j (g x)
        rw [hx']).symm
  obtain ⟨Y, av, -⟩ := T.avoidFieldsTransfer.1 K K hK fK
  obtain ⟨Y₀, av₀, H, -⟩ := hY T p n K Y μ r hn hK av rr unr dr rg inv irrH
  obtain ⟨D, L, M₁, M, _, _, σ₁, σ₂, fr⟩ := fx p n ι K Y₀ r μ hn hK hMu av₀ rr unr dr
  obtain ⟨Y', av', -⟩ := T.avoidFieldsTransfer.1 L L fr.fl1.fdL fr.fl1.fdL.1.fd
  obtain ⟨L₂, _, _, _, σ₁₂, σ₂₂, Q, -, -, fr₂, ps, -⟩ := pre i fu xl p n ι K Y₀ Y' μ r D L M₁ M σ₁ σ₂ 0 Empty
    (fun x => x.elim) (fun x => x.elim) H fr av' (fun x => x.elim)
  obtain ⟨π, hπ⟩ := ps.autB
  obtain ⟨α, hα⟩ := ps.sd
  obtain ⟨h, hst⟩ := ps.st
  have gn := pt p Q.N Q.m Q.n₀ Q.m₀ ι L₂ Q.μρ Q.μB Q.νA Q.eB Q.ρ Q.B Q.A π α h P ps.n1 ps.m2 fr₂.fl1.fdL
    fr₂.fl1.mu ps.rep ps.unr ps.dr ps.card hπ ps.drB ps.secondBlockPure ps.span ps.mon hα ps.cong ps.nod hst hP hp
  have le := FieldChainAgreement.chain_le fr₂.extL.chain
  have r₂ : IsRep (Gal L₂) r := ⟨fun a ha b hb => rr.1 a (DeRhamReciprocity.GenericityAwayFromP.GenericityDescent.gal_anti le ha) b (DeRhamReciprocity.GenericityAwayFromP.GenericityDescent.gal_anti le hb),
    rr.2.mono (DeRhamReciprocity.GenericityAwayFromP.GenericityDescent.gal_anti le)⟩
  have ε : Fin (D.c * (2 * (D.c * D.rk))) ≃ DeRhamInducedPairPreparation.InductionIndex D := finProdFinEquiv.symm
  have fM : FiniteDimensional ℚ (M ⊔ L₂ : Fld) := fr₂.fl2.fdM.1.fd
  exact (hG p).down _ K L₂ P r le fr₂.fl1.fdL.1.fd ((hG p).ind n Q.d (D.c * (2 * (D.c * D.rk))) Q.N L₂ (M ⊔ L₂)
    (prG σ₁₂ σ₂₂ ∘ ε) (Q.eN.trans (Equiv.prodCongr ε.symm (Equiv.refl _))) r Q.X Q.ρ P Q.νX
    (by have := ps.n1; omega) fM fr₂.fl2.gal.1 fr₂.fl2.gal (rps_comp_equiv ε fr₂.fl2.cosetRepresentatives) hP r₂ ps.repX ps.rep ps.drX
    (fr₂.fl2.spl P hP (Or.inr hp)).2 (indR_comp_equiv ε ps.ind) gn)

end SemistableCompatibility.LatticeGenericityOverFields
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace SemistableCompatibility.GenericityAtPAssembly
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.N DeRhamReciprocity.DeRhamPotentialAutomorphy

theorem genericityAtP_of_latticeGenericity (T : SharedTransferHypotheses) (fdUp : FdUp) (hG : SemistableCompatibility.Z.AllLocalGenericity) (h : LatticeGenericityOverFields.LatticeGenericityAtPlace) : SemistableCompatibility.Z.GenericityAtP := by
  intro p n _ F ι μ r P hF hz hn rep hreg hirr hP hp
  have B := T.win.basic
  have fF : FiniteDimensional ℚ F := by
    obtain ⟨_, _⟩ := hF
    infer_instance
  obtain ⟨Fr, fFr, hFFr, stFr, hFr⟩ := B.frattiniAvoid p n F fF (gen r) hreg.rep
  have gal := B.gal
  obtain ⟨M, fM, hM, stM⟩ := ((gal.1 ⊥ Fr).2.2.2 fFr bot_le).2.2.2
  have bot_all : ∀ s : DworkFamily.St.AbsGaloisRat, s ∈ Gal (⊥ : Fld) := fun s => by
    show s ∈ (⊥ : Fld).fixingSubgroup
    rw [IntermediateField.fixingSubgroup_bot]; trivial
  have hFM : F ≤ M := hFFr.trans hM
  have brF := T.brG p n F fF
  have gM : CharactersWithLocalConditions.GalOver F M := ((brF.2.2.2.1 M).1).2 ⟨hFM, fun s _ x hx => stM s (bot_all s) x hx⟩
  obtain ⟨K, fdK, chK, dK⟩ := fdUp F M hF fM gM
  have fK : FiniteDimensional ℚ K := fdK.1.fd
  have hFK := FieldChainAgreement.chain_le chK
  have gMFr : Gal M ≤ Gal Fr := (gal.1 Fr M).1.2 hM
  have hKFr : K ⊓ Fr = F := (gal.2.2.2 F Fr K fFr fK hFFr hFK stFr).2 fun g hg => by
    obtain ⟨h, hh, h'⟩ := dK g hg
    exact ⟨h, hh, gMFr h'⟩
  have lift := hFr K fK hFK hKFr
  have irrK : RegularReciprocity.St.IrrInf K (gen r) := fun V hV => hirr V fun g hg he v hv => by
    obtain ⟨h, hh, e1, e2⟩ := lift g hg
    rw [← e1]
    exact hV h hh (e2.trans he) v hv
  have geoK : RegularReciprocity.St.RegGeom .dR K μ (gen r) := RegularReciprocity.regGeom_iff.2
    ⟨T.win.hodge.res p n .dR F K μ (gen r) fK hFK (RegularReciprocity.regGeom_iff.1 hreg).1, (RegularReciprocity.regGeom_iff.1 hreg).2⟩
  have hMu : ContainsTwoPRootsOfUnity p K := fun z hz' => hFK (hz z hz')
  have rK : IsRep (Gal K) r := ⟨fun a ha b hb => rep.1 a (DeRhamReciprocity.GenericityAwayFromP.GenericityDescent.gal_anti hFK ha) b (DeRhamReciprocity.GenericityAwayFromP.GenericityDescent.gal_anti hFK hb),
    rep.2.mono (DeRhamReciprocity.GenericityAwayFromP.GenericityDescent.gal_anti hFK)⟩
  exact (hG p).down _ F K P r hFK fK
    (h p n ι μ K (gen r) r P (by omega) fdK hMu geoK irrK rK ⟨1, fun _ _ => by simp⟩ hP hp)

end SemistableCompatibility.GenericityAtPAssembly

namespace SemistableCompatibility.Z
open DeRhamReciprocity.DeRhamPotentialAutomorphy

theorem genericityAtP_of_lifting (i : DeRhamReciprocity.DeRhamPotentialAutomorphy.In) (hG : AllLocalGenericity) (lift : GenericityLiftingAtP) : GenericityAtP :=
  GenericityAtPAssembly.genericityAtP_of_latticeGenericity i.old.sharedTransfer DeRhamReciprocity.fdUp_holds hG
    (LatticeGenericityOverFields.fdAllP i SemistableCompatibility.geoDr (frUpOf_holds i) (frExOf_of DeRhamBaseFrame.baseFrameExists_holds i)
      (xLoopOf_of DeRhamExtensionStep.xStepF_holds i (frUpOf_holds i)) DeRhamInducedPairPreparation.oneFillerPreparation_holds DeRhamUntensorAvoidance.iuY_holds
      (GenericLiftingAtP.potentialGenericityAtPlace_of_lifting i.old.sharedTransfer hG lift i.old.ssl i.old.transferHypothesis i.drL (IsomorphicLatticeTransfer.stIso_of i.locS)) hG)

end SemistableCompatibility.Z
end
end
section

namespace SemistableCompatibility.SemistableDegreeShifting
open RegularReciprocity RegularReciprocity.St
variable (t : ChangeOfWeight.T.LiftingWithWeightChange) (s : RegularReciprocity.LocalGlobal₂.LocalGlobalSemisimple₂)
include t s
theorem liftingGenericAtPlace_holds : RegularReciprocity.GenericityFromLifting.LiftingGenericAtPlace :=
  liftingGenericAtPlace_of_degreeShifting t ReciprocityAssembly.iwahoriDegreeShifting_holds BlockY.semistableConnectionAtP_holds ReciprocityAssembly.galoisRepExistsConjUnramified_holds DeRhamReciprocity.iwPot (ChangeOfWeight.nonPolarized_baseChange_of_galoisReps ReciprocityAssembly.galM_false) DeRhamReciprocity.frattini_avoidFieldKeepsJointImage_holds DeRhamReciprocity.avoidFieldsAndWitnesses_holds s
theorem gnC : RegularReciprocity.LocalGlobal₂.GnC .dR := RegularReciprocity.GenericityFromLifting.genericity_deRham_of_liftingGenericAtPlace
  (DeRhamReciprocity.DeRhamPotentialAutomorphy.inS (DeRhamReciprocity.N.inN ReciprocityAssembly.galM_false (ReciprocityAssembly.liftingChangeOfWeightPure_of_changeOfWeight t) (ReciprocityAssembly₂.fontaine_mazur_irrInf_pol_of_potential_automorphy ReciprocityAssembly.pa0) FramedDeformation.pZero (NonPolarizableAndCovers.geoPol2 ReciprocityAssembly.pa0) DeRhamReciprocity.F.yStepZ_holds
    Main0.locS Main2.matX (I.ellipticBlockGeneral_of_galM ReciprocityAssembly.galM_false)) Main0.locS Main2.matX (I.ellipticBlockGeneral_of_galM ReciprocityAssembly.galM_false) FMain2.sepL0 End.stF I.blkSOf_holds
    (ReciprocityAssembly.liftingWithMonodromyAtP_of_changeOfWeight t) (SenCharacterInfiniteImage.chInf' fun p _ => PadicHodge.local_admissibility_laws p) (coReg2_of regM2_holds) (AutomorphyLifting.T.bfF DeRhamReciprocity.kFl) I.pairLocC) (liftingGenericAtPlace_holds t s)
theorem localGlobalFull_holds : LocalGlobalFull := ReciprocityAssembly₂.full_local_global_of_generic ReciprocityAssembly.galoisRepExistsAlmostEverywhere_holds (ReciprocityAssembly.l4d t).1 (ReciprocityAssembly.top t).2.2.2.2.2.2.1 s (gnC t s)
end SemistableCompatibility.SemistableDegreeShifting
end
section
namespace ReciprocityAssembly
open RegularReciprocity RegularReciprocity.St
theorem localGlobalSemisimple_of_charpolyFrobenius (h : EichlerShimuraIwahori.CharpolyFrobeniusIwahori) : LocalGlobal₂.LocalGlobalSemisimple₂ := ReciprocityAssembly₂.localGlobalSemisimple_of galoisRepExistsAlmostEverywhere_holds (WeightedShifting.iwahoriCuspGaloisRepresentation_main h)
theorem headAll (t : ChangeOfWeight.T.LiftingWithWeightChange) (h : EichlerShimuraIwahori.CharpolyFrobeniusIwahori) : ReciprocityAtAllUnramified .dR ∧ ReciprocityAtAllUnramified .pst :=
  ⟨ReciprocityAssembly₂.reciprocityAtAllUnramified_of_l4_l3_l3irr (l4d t).1 (localGlobalSemisimple_of_charpolyFrobeniusIwahori h).2 (top t).2.2.2.2.1, ReciprocityAssembly₂.reciprocityAtAllUnramified_of_l4_l3_l3irr (l4d t).2 (localGlobalSemisimple_of_charpolyFrobeniusIwahori h).2 (top t).2.2.2.2.1⟩
theorem lgFull (t : ChangeOfWeight.T.LiftingWithWeightChange) (h : EichlerShimuraIwahori.CharpolyFrobeniusIwahori) : LocalGlobalFull ∧ FontaineMazurExactUnramified .dR :=
  ⟨SemistableCompatibility.SemistableDegreeShifting.localGlobalFull_holds t (localGlobalSemisimple_of_charpolyFrobenius h), (ReciprocityAssembly₂.full_local_global_and_level_of_generic galoisRepExistsAlmostEverywhere_holds (l4d t).1 (localGlobalSemisimple_of_charpolyFrobenius h) (SemistableCompatibility.SemistableDegreeShifting.gnC t (localGlobalSemisimple_of_charpolyFrobenius h))).2⟩
end ReciprocityAssembly
end
section

namespace SemistableCompatibility.Z
open RegularReciprocity RegularReciprocity.St
variable (t : ChangeOfWeight.T.LiftingWithWeightChange) (s : RegularReciprocity.LocalGlobal₂.LocalGlobalSemisimpleAtP₂) (y : PotentialAutomorphyLifting)
include t s y
theorem genericityAtP_holds : GenericityAtP := genericityAtP_of_lifting
  (DeRhamReciprocity.DeRhamPotentialAutomorphy.inS (DeRhamReciprocity.N.inN ReciprocityAssembly.galM_false (ReciprocityAssembly.liftingChangeOfWeightPure_of_changeOfWeight t) (ReciprocityAssembly₂.fontaine_mazur_irrInf_pol_of_potential_automorphy ReciprocityAssembly.pa0) FramedDeformation.pZero (NonPolarizableAndCovers.geoPol2 ReciprocityAssembly.pa0) DeRhamReciprocity.F.yStepZ_holds
    Main0.locS Main2.matX (I.ellipticBlockGeneral_of_galM ReciprocityAssembly.galM_false)) Main0.locS Main2.matX (I.ellipticBlockGeneral_of_galM ReciprocityAssembly.galM_false) FMain2.sepL0 End.stF I.blkSOf_holds
    (ReciprocityAssembly.liftingWithMonodromyAtP_of_changeOfWeight t) (SenCharacterInfiniteImage.chInf' fun p _ => PadicHodge.local_admissibility_laws p) (coReg2_of regM2_holds) (AutomorphyLifting.T.bfF DeRhamReciprocity.kFl) I.pairLocC)
  allGn (liftGOf allLoc allGn DeRhamReciprocity.frattini_avoidFieldKeepsJointImage_holds s y)
theorem lgFullp : FullLocalGlobalAtP := fullpOf allLoc ReciprocityAssembly.galoisRepExistsAlmostEverywhere_holds (ReciprocityAssembly.l4d t).1 (ReciprocityAssembly.top t).2.2.2.2.2.2.1 s (genericityAtP_holds t s y)
theorem localGlobalFullAtP_semistable : LocalGlobalFullAtP := brFullp ReciprocityAssembly.galoisRepExistsAlmostEverywhere_holds (lgFullp t s y)
end SemistableCompatibility.Z
end
