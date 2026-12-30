import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PatchingBase.UnramifiedDecomposition
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.CMFieldStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GlobalData
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.KernelMapStatements
import Gln.Reciprocity.RegularWeight.RepresentationTheory.Weights.KroneckerProducts
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PatchingBase.GeneralisedInverse
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PatchingBase.TaylorWilesPlaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.TameSums
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.TwistingCharacter.ConjugatePlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.FrobeniusEigenvalueRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.BrauerDataLemmas
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AutomorphicDatumExistence
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.GaloisPointData
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PatchingBase.LocalData
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PatchingBase.CoefficientRing
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PatchingBase.CompletionDegree
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.PowerSeriesRings
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
import Gln.Reciprocity.RegularWeight.Families.InitialPoint.LatticeIwahoriAction
import Gln.Reciprocity.RegularWeight.Families.Patching.IwahoriToHyperspecial
import Gln.Reciprocity.RegularWeight.Families.LimitPoints.ClearingDenominators
import Gln.Reciprocity.RegularWeight.Families.LimitPoints.SupportLimits
import Gln.Reciprocity.RegularWeight.Families.Patching.GeneratingSets
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctors.TorusFamilyTransport
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.LevelAnnihilation
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.CohomologicalTriviality
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.ConstantTermMap
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.ChainMapsAndCones
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.FreeModelComplexes
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.ExactnessAtOneLevel
import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.FamilyFibre
import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.StandardLattice
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.ChainComplexComparison
import Gln.Reciprocity.RegularWeight.Families.Patching.AutomorphicDataStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.CentralSphericalOperator
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.TangentSpaces
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteGenerationOfLimit
import Gln.Reciprocity.RegularWeight.Families.LimitPoints.EndpointStatement
import Gln.Reciprocity.RegularWeight.Families.LimitPoints.HyperspecialWeightLattice
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctors.IwahoriAnnihilator
import Gln.Reciprocity.RegularWeight.Families.LimitPoints.LocalIwahoriData
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SiegelParabolic.ConjugatePlaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SiegelParabolic.PickExistence
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.KernelMaps
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.QuasiIsomorphismBaseChange
import Gln.Reciprocity.RegularWeight.Families.Classicality.LocalDataAllPlaces
import Gln.Reciprocity.RegularWeight.Families.LocalDatum.LocalBaseExistence
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.DoubleCosets.PatchingHypotheses
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.DepthAssociatedPrimes
import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.LatticeFiniteness
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.Main
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.EndFamilyBlock
import Gln.Reciprocity.RegularWeight.Families.GaloisDeformations.RefinedLimitFlag
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Reciprocity.RegularWeight.Families.Patching.AutomorphicSide
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedCohomology.TorsionArgument
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open ChangeOfWeight.PatchingLocalRings

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ChangeOfWeight
namespace PatchingBaseLevels
theorem exLev_of (hT : NormFunctor.C.TLevEx) (hQg : Classicality.T.AuxiliaryLevelDataExists) (hH : Classicality.T.PackageOfSlowGrowth) (hC : Classicality.T.CEx) (hP : Classicality.T.PackageExists) :
    ExLev := by
  intro L _ _ n₀ mC l _ ι E I
  intro cP L₁ n₁ hψ
  letI inst : Rank := I.rk
  have hm : 0 < n₀ * mC := lt_trans Nat.zero_lt_one I.one_lt
  let U : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hok : ∀ n, (I.Q n).Ok l n (kp L) L I.D.T := fun n => by
    have h := (I.tw n).1
    rw [I.top.hF, I.top.hL] at h
    exact NearbyCycles.TaylorWilesPlaces.taylorWiles_family_lower_level h
  have hY := fun n => hT L (n₀ * mC) l ι hm I.J I.S E I.q n (I.Q n) I.D.T (placesOverSplitPrimes I.E₀ L) I.fd I.seed.good (hok n) I.out
  choose Y hY using hY
  obtain ⟨n₀', hn₀⟩ := hH hC hP l I.q
  let f : ℕ → ℕ := fun k => max (n₁ k) (n₀' k)
  let Λ : AuxiliaryLocalData L l I.q U := ⟨NearbyCycles.SlowIndex.kap f, (NearbyCycles.SlowIndex.kap_tendsto f).mono_left hU, fun n => (Y n).w,
    fun n => (Y n).ϖ, fun n => (Y n).u, fun n => (Y n).tw⟩
  have hsl : ∀ n, Λ.κ n = 0 ∨ f (Λ.κ n) ≤ n := NearbyCycles.SlowIndex.kap_spec f
  have sl₁ : T.Slow Λ n₁ := fun n => (hsl n).imp id fun h => le_trans (le_max_left _ _) h
  have sl₀ : T.Slow Λ n₀' := fun n => (hsl n).imp id fun h => le_trans (le_max_right _ _) h
  have hov : ∀ n i, TameTaylorWilesSystems.Ov ((Y n).w i) ((I.Q n).P i) := fun n => (hY n).1.ov
  have hsp : ∀ n i, UnitaryLift.cP ((Y n).w i) ≠ (Y n).w i := fun n i => NearbyCycles.TaylorWilesPlaces.ne_of_split (I.zq.spl n i _ (hov n i))
  have hS : ∀ n i, (Y n).w i ∉ I.S := fun n i => (I.out _ _ (hov n i)).1 ((hok n).out i)
  have hwi : ∀ n, Function.Injective (Y n).w := fun n => NearbyCycles.TaylorWilesPlaces.w_inj (hok n) (hov n)
  have hgood : IsHyperspecialOutsideLevel l (iwahoriLevelAbove l I.J) I.S := NearbyCycles.GoodIwahoriLevel.goodLevel_iwahori_of_integral l I.J I.S I.seed.good I.goodH
  let Sn : ℕ → Finset (AdelicSymplecticBasics.Pl L) := fun n => I.S ∪ Finset.univ.image (Λ.w n)
  obtain ⟨𝒬b, e, hgld⟩ := (hQg.1 L Rank.r l I.q U Λ (iwahoriLevelAbove l I.J) I.S hgood fun n => ⟨hwi n, hS n⟩).1 Sn
    fun n => ⟨Finset.subset_union_left, fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  let ixb : ∀ n, 𝒬b.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool := fun n i => ((e n i).1.1, (e n i).2.1.val, (e n i).2.2)
  have hix : ∀ n, Function.Injective (ixb n) := fun n i j h => by
    apply (e n).injective
    simp only [ixb, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact Prod.ext (Subtype.ext h1) (Prod.ext (Fin.ext h2) h3)
  let Pp : ∀ n, AdelicSymplecticBasics.Pl L × ℕ × Bool → Prop := fun n t => t.2.2 = true ∧ 0 < t.2.1 ∧ t.2.1 ≤ Rank.r ∧
    t.1 ∈ (heckeComparisonPlaces₂ l cP I.E₀ L ∪ Set.range fun i => UnitaryLift.cP ((Y n).w i)) ∧ t.1 ∉ I.S ∧ UnitaryLift.cP t.1 ≠ t.1 ∧
    ∃ y, ((Y n).inj y).1.1 = t.1
  let 𝒬 := NearbyCycles.SubfamilyGlobalData.sub 𝒬b fun n i => Pp n (ixb n i)
  have hrng : ∀ n y, ((Y n).inj y).1.1 ∈ placesOverSplitPrimes I.E₀ L ∧ ∀ i, ((Y n).inj y).1.1 ≠ (Y n).w i := fun n y =>
    ((hY n).1.rng _).1 ⟨y, rfl⟩
  have hspl : ∀ n y, ((Y n).inj y).1.1 ∉ Sn n ∧ UnitaryLift.cP ((Y n).inj y).1.1 ≠ ((Y n).inj y).1.1 := fun n y => by
    refine ⟨fun h => ?_, NearbyCycles.TaylorWilesPlaces.ne_of_split (hrng n y).1⟩
    rcases Finset.mem_union.1 h with h | h
    · exact ((Y n).inj y).1.2 h
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
      exact (hrng n y).2 i hi.symm
  let ιx : ∀ n, (Y n).I → 𝒬b.I n := fun n y => (e n).symm (⟨((Y n).inj y).1.1, hspl n y⟩,
    ⟨((Y n).inj y).2.val + 1, Nat.succ_lt_succ ((Y n).inj y).2.isLt⟩, true)
  have hιx : ∀ n y, ixb n (ιx n y) = (((Y n).inj y).1.1, ((Y n).inj y).2.val + 1, true) := fun n y => by
    simp only [ixb, ιx, Equiv.apply_symm_apply]
  let b : BLev E L I.q I.J I.S := ⟨U, Λ, 𝒬, 𝒬b, fun n a => ixb n a.1, ixb, fun n a => a.1, Y, ιx, cP, L₁⟩
  refine ⟨b, ⟨hU, ⟨I.seed.good, hgood⟩, ⟨NearbyCycles.SubfamilyGlobalData.generalLinearGlobalData_sub hgld _, hgld⟩, fun n a => rfl, fun n a => a.2,
    fun n y hy => ⟨⟨ιx n y, ?_⟩, hιx n y⟩, fun n => ⟨fun a a' h => Subtype.ext (hix n h), hix n⟩,
    fun n => ⟨(hY n).1, rfl, HEq.rfl, HEq.rfl, hιx n, fun i => ⟨((hY n).2.2 i).1, ((hY n).2.2 i).2.1⟩⟩,
    ⟨fun n i => ⟨hS n i, NearbyCycles.TaylorWilesPlaces.c_ne I.fd.1 (hok n) (hov n) (hsp n) i⟩, hwi,
      fun i w => NearbyCycles.TaylorWilesPlaces.leave (Fact.out : l.Prime).one_lt hU (fun n => (Y n).w i) (fun n => ((hY n).2.2 i).1) w⟩,
    fun E' A _ _ J' η hfd hη hm' => hn₀ E' hfd A J' η L I.q U Λ hη hm' sl₀, hψ, sl₁,
    ⟨rfl, HEq.rfl, fun n => Subtype.val_injective, fun n i => rfl⟩⟩, rfl, rfl⟩
  show Pp n (ixb n (ιx n y))
  rw [hιx n y]
  exact ⟨rfl, Nat.succ_pos _, Nat.succ_le_of_lt ((Y n).inj y).2.isLt, hy, ((Y n).inj y).1.2, (hspl n y).2, y, rfl⟩
end PatchingBaseLevels
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Pointwise

set_option linter.style.haveILetI false
noncomputable section
namespace NormFunctor
namespace DecompositionDegreeBound

theorem under_gal {L : Fld} [NumberField L] {t : G} (ht : t ∈ Gal L) (P : Ideal Zb) :
    (t • P).under (𝓞 L) = P.under (𝓞 L) := by
  ext x
  rw [Ideal.under, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.under, Ideal.mem_comap]
  have e : t⁻¹ • algebraMap (𝓞 L) Zb x = algebraMap (𝓞 L) Zb x := by
    apply RingOfIntegers.ext
    show t⁻¹ (((x : L) : Qb)) = (((x : L) : Qb))
    exact mem_Gal.1 (inv_mem ht) _ (x : L).2
  rw [e]

theorem exists_complexConjugation : ∃ c : G, AutomorphicRepresentationsGL.IsCx c := by
  obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.exists_complexConj_of_embedding (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := Qb)).toRingHom
  exact ⟨c, _, hc⟩

theorem dec_split {L : Fld} [NumberField L] [IsCMField L] {w : AdelicSymplecticBasics.Pl L} {P : Ideal Zb}
    (hu : P.under (𝓞 L) = w.asIdeal) (hs : UnitaryLift.cP w ≠ w) : Dec P ⊓ Gal (PolarisedDeformation.kp L) ≤ Gal L := by
  intro g ⟨hgD, hgK⟩
  by_contra hg
  obtain ⟨c, hc⟩ := exists_complexConjugation
  have hcK : c ∈ Gal (PolarisedDeformation.kp L) := DworkFamily.BrauerGaloisStep.conj_mem hc
  have hcL : c ∉ Gal L := ModularityOverCMFields.FrobeniusEigenvalueRoots.cx L c hc
  have hcg : c * g ∈ Gal L := (ModularityOverCMFields.FrobeniusEigenvalueRoots.qd_kp_self L).two c hcK g hgK hcL hg
  have h1 : ((c * g) • P).under (𝓞 L) = w.asIdeal := (under_gal hcg P).trans hu
  have h2 := NonPolarizableAndCovers.ConjugateFrobeniusElements.under_conj hc h1
  have e : c • (c * g) • P = P := by
    rw [smul_smul, ← mul_assoc, AutomorphicRepresentationsGL.La.complexConjugation_sq hc, one_mul, mem_Dec.1 hgD]
  rw [e, hu] at h2
  exact hs (HeightOneSpectrum.ext h2.symm)

theorem index_eq (K : Fld) [FiniteDimensional ℚ K] : (Gal K).index = Module.finrank ℚ K :=
  (IntermediateField.finrank_eq_fixingSubgroup_index (F := ℚ) Qb K).symm

theorem deg_bound {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] [IsCMField L] {k₁ : Fld}
    (hk : k₁ ≤ PolarisedDeformation.kp L) (hD : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal k₁)
    {w : AdelicSymplecticBasics.Pl L} (h : (l : 𝓞 L) ∈ w.asIdeal) (hs : UnitaryLift.cP w ≠ w) :
    2 * Module.finrank ℚ k₁ * (letI := PhiModuleTheory.PadicCompletionRank.completionPadicAlgebra h; Module.finrank ℚ_[l] (WeilDeligneTheory.F.FinitePlaceCompletion w)) ≤
      Module.finrank ℚ L := by
  obtain ⟨P, hP, hu⟩ := WeilDeligneTheory.exists_over L w
  rw [RationalBaseGalois.degree_eq₂ h hP hu]
  have hDk := hD P hP (RationalBaseGalois.l_mem_P h hu)
  have hpL : PolarisedDeformation.kp L ≤ L := inf_le_left
  have hfk : FiniteDimensional ℚ k₁ := Module.Finite.of_injective (IntermediateField.inclusion (hk.trans hpL)).toLinearMap
    (IntermediateField.inclusion (hk.trans hpL)).injective
  have hfp : FiniteDimensional ℚ (PolarisedDeformation.kp L) := Module.Finite.of_injective (IntermediateField.inclusion hpL).toLinearMap
    (IntermediateField.inclusion hpL).injective
  have e1 : Dec P ⊓ Gal L = Dec P ⊓ Gal (PolarisedDeformation.kp L) :=
    le_antisymm (inf_le_inf_left _ (Gal_anti hpL)) (le_inf inf_le_left (dec_split hu hs))
  have two : (Gal L).relIndex (Gal (PolarisedDeformation.kp L)) = 2 := PolarisedDeformation.kb.maximalReal_eq_maximalReal L ▸ AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.relIndex_gal_realSubfield_eq_two L
  have i1 := Subgroup.relIndex_mul_index (Gal_anti hpL)
  have i2 := Subgroup.relIndex_mul_index (Gal_anti hk)
  rw [index_eq, index_eq, two] at i1
  rw [index_eq, index_eq] at i2
  have hne : (Gal (PolarisedDeformation.kp L)).relIndex (Gal k₁) ≠ 0 := by
    intro z
    rw [z, zero_mul] at i2
    have := Module.finrank_pos (R := ℚ) (M := PolarisedDeformation.kp L)
    omega
  have hle := Subgroup.relIndex_le_of_le_right hDk hne
  rw [e1, inf_comm, Subgroup.inf_relIndex_right]
  rw [← i1, ← i2]
  calc 2 * Module.finrank ℚ k₁ * (Gal (PolarisedDeformation.kp L)).relIndex (Dec P)
      ≤ 2 * Module.finrank ℚ k₁ * (Gal (PolarisedDeformation.kp L)).relIndex (Gal k₁) := Nat.mul_le_mul_left _ hle
    _ = 2 * ((Gal (PolarisedDeformation.kp L)).relIndex (Gal k₁) * Module.finrank ℚ k₁) := by ring

end DecompositionDegreeBound
end NormFunctor
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace ChangeOfWeight
namespace PatchingBaseLevels

theorem exUnif_of (hU : ChangeOfWeight.T.PlaceUniformiserConjugates) : ChangeOfWeight.T.PlaceLocalFieldTheory → ExUnif := by
  intro hL
  unfold ExUnif ForallPatchingInputs
  intro L _ _ n₀ mC l _ ι E I
  letI := I.rk
  intro r b j₀ Pd Cp Gl eV hb hj hP
  have hok := I.top.ok
  haveI : FiniteDimensional ℚ_[l] E := hok.fd
  have hcx : AutomorphicRepresentationsGL.IsCx I.cx := I.zf.isComplexConjugation₈
  have hLA := b.W.loc
  have hF := hL l E L b.LocalBaseData.m b.W.LA b.W.pa b.W.κa I.D I.cx hok I.top.hL hLA hcx
  exact hU l E L b.O' b.LocalBaseData b.W.LA b.W.pa b.W.κa b.W.D I.D I.cx Pd Cp Gl hok hLA hcx hF hP.ok

end PatchingBaseLevels
end ChangeOfWeight
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open ReciprocityAssembly.A (hyperspecialSubgroup hyperspecialAtResidueCharLevel)
open ChangeOfWeight.PatchingLocalRings

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight
namespace PatchingBaseLevels

def PowerSeriesCompleteLocalNoetherian : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (h : ℕ), FiniteDimensional ℚ_[l] E → PowerSeriesCompleteLocal E h

def LocalDegreesSmall : Prop := ForallPatchingInputs fun {L} _ _ {n₀ mC l} _ {ι E} I =>
  ∀ (LA : Classicality.LocalDataAtPrime l (OE E) E) (pa : LA.V → AdelicSymplecticBasics.Pl L) (κa : ∀ v, LA.K v ≃+* AdelicSymplecticBasics.Fv L (pa v)),
    IsLocA LA pa κa → (∀ v, LA.d v = Module.finrank ℚ_[l] (LA.K v)) →
    ∀ v, 2 * ((n₀ * mC) ^ 2 + 4) * LA.d v ≤ ∑ v', LA.d v'

namespace SplitPlaceRationalSeparation
theorem ne_of_splitE {L E₀ : Fld} [NumberField L] [IsCMField L] {w : AdelicSymplecticBasics.Pl L} (h : UnitarySimilitudeShimura.SplitE E₀ w) :
    UnitaryLift.cP w ≠ w := by
  obtain ⟨x, hx, -, hn⟩ := h
  intro e
  exact hn (by rw [show AutomorphyLiftingStatement.conjPlace L w = w from e]; exact hx)

theorem level_eq_iwahori_or_hyperspecial {L : Fld} [NumberField L] {m : ℕ} (l : ℕ) (J : LvJ L m) (iw : Prop)
    (h : ∀ w ∈ UnitaryTraceFormula.ovP L l, J w = WeightedShifting.iwahoriOrHyperspecialLevel₂ iw m w) :
    (iw → J = ChangeOfWeight.PatchingLocalRings.iwahoriLevelAbove l J) ∧ (¬ iw → J = hyperspecialAtResidueCharLevel l (ChangeOfWeight.PatchingLocalRings.iwahoriLevelAbove l J)) := by
  constructor
  · intro hi
    funext w
    unfold ChangeOfWeight.PatchingLocalRings.iwahoriLevelAbove
    split_ifs with hw
    · rw [h w hw, WeightedShifting.iwahoriOrHyperspecialLevel₂, if_pos hi]
    · rfl
  · intro hi
    funext w
    unfold hyperspecialAtResidueCharLevel ChangeOfWeight.PatchingLocalRings.iwahoriLevelAbove
    split_ifs with hw
    · rw [h w hw, WeightedShifting.iwahoriOrHyperspecialLevel₂, if_neg hi]
    · rfl

theorem X_mem {l : ℕ} [Fact l.Prime] {E : Cf l} {h : ℕ} [IsLocalRing (PS E h)] (i : Fin h) :
    (MvPowerSeries.X i : PS E h) ∈ maximalIdeal (PS E h) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    MvPowerSeries.constantCoeff_X]
  exact not_isUnit_zero

theorem rat_of {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] {E : Cf l} (LA : Classicality.LocalDataAtPrime l (OE E) E)
    (pa : LA.V → AdelicSymplecticBasics.Pl L) (κa : ∀ v, LA.K v ≃+* AdelicSymplecticBasics.Fv L (pa v)) :
    ∀ v (x : ℚ), κa v (algebraMap ℚ_[l] (LA.K v) x) = x := fun v x =>
  (congrArg (κa v) (map_ratCast (algebraMap ℚ_[l] (LA.K v)) x)).trans (map_ratCast (κa v) x)

theorem sep_of {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] {E : Cf l} (LA : Classicality.LocalDataAtPrime l (OE E) E)
    (pa : LA.V → AdelicSymplecticBasics.Pl L) (κa : ∀ v, LA.K v ≃+* AdelicSymplecticBasics.Fv L (pa v)) (ebA : LA.Emb ≃ (L →+* Ql l))
    (heb : ∀ e (x : L), ebA e x = (LA.τ e ((κa (LA.pl e)).symm (algebraMap L (AdelicSymplecticBasics.Fv L (pa (LA.pl e))) x)) : Ql l)) :
    ∀ e e', LA.pl e = LA.pl e' → (∀ x : ∀ v, LA.K v, LA.τ e (x _) = LA.τ e' (x _)) → e = e' := by
  intro e₁ e₂ hpl hτ
  apply ebA.injective
  apply RingHom.ext
  intro x
  rw [heb e₁ x, heb e₂ x]
  exact congrArg (fun y : E => (y : Ql l)) (hτ fun v => (κa v).symm (algebraMap L _ x))
end SplitPlaceRationalSeparation

end PatchingBaseLevels
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField
open ChangeOfWeight.PatchingLocalRings

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight
namespace PatchingBaseLevels
namespace GaloisManyPlaces
def LocalDegreeGaloisBound : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime] (k₁ : Fld) (w : AdelicSymplecticBasics.Pl L)
  (h : (l : 𝓞 L) ∈ w.asIdeal), UnitaryLift.cP w ≠ w → k₁ ≤ kp L →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal k₁) →
  2 * Module.finrank ℚ k₁ * (letI := PhiModuleTheory.PadicCompletionRank.completionPadicAlgebra h; Module.finrank ℚ_[l] (WeilDeligneTheory.F.FinitePlaceCompletion w)) ≤ Module.finrank ℚ L

theorem many_of (hB : LocalDegreeGaloisBound) : ForallPatchingInputs fun {L} _ _ {n₀ mC l} _ {ι E} I =>
    ∀ (LA : Classicality.LocalDataAtPrime l (OE E) E) (pa : LA.V → AdelicSymplecticBasics.Pl L) (κa : ∀ v, LA.K v ≃+* AdelicSymplecticBasics.Fv L (pa v)),
    IsLocA LA pa κa → (∀ v, LA.d v = Module.finrank ℚ_[l] (LA.K v)) →
    ∀ v, 2 * ((n₀ * mC) ^ 2 + 4) * LA.d v ≤ ∑ v', LA.d v' := by
  intro L _ _ n₀ mC l _ ι E I LA pa κa hloc hd v
  obtain ⟨k₁, hk, hdeg, hdec⟩ := I.many
  have h1 := hB L l k₁ (pa v) (NearbyCycles.LocalDegreeSum₂.mem_of hloc v) (hloc.spl v) hk hdec
  rw [← NearbyCycles.LocalDegreeSum₂.d_eq hloc v] at h1
  rw [NearbyCycles.LocalDegreeSum₂.sum_d hloc]
  calc 2 * ((n₀ * mC) ^ 2 + 4) * LA.d v ≤ 2 * Module.finrank ℚ k₁ * LA.d v := by gcongr; omega
    _ ≤ _ := h1
end GaloisManyPlaces
end PatchingBaseLevels
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace PatchingBaseLevels
theorem localDegreesSmall_holds : LocalDegreesSmall :=
  GaloisManyPlaces.many_of fun _ _ _ _ _ _ _ h hs hk hD => NormFunctor.DecompositionDegreeBound.deg_bound hk hD h hs
end PatchingBaseLevels
end ChangeOfWeight
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open ReciprocityAssembly.A (hyperspecialSubgroup hyperspecialAtResidueCharLevel)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open FramedDeformation.GlobalPatchedRing (PatchedRingCoordinates Raw IsUltrafilterLimit IsSequenceInSubgroup)
open ChangeOfWeight ChangeOfWeight.PatchingLocalRings ChangeOfWeight.PatchingBaseLevels

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace NearbyCycles
namespace AutomorphicDataHypotheses

def ExistsAutomorphicDatum [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
    {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)}
    (ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool) {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)] {O' : Subring E}
    {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U} (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (iw : Prop)
    (D : FramedDeformation.GlobalLiftingData l E Rank.r) (R' : AutomorphyLiftingStatement.Rep Rank.r (Ol l)) (Q : ℕ → FramedDeformation.TaylorWilesPrimes q) (ε' : ℝ → ℝ) (K₀ dL : ℕ)
    (cc : Fin dL → Fin dL) (EllOk : ℕ → Prop) (OkE : ℕ → Finset ℤ → Prop) (Ig : Type) (Nr : Ig → ℕ → Fin dL → Set G)
    (Wt : Type) (lam : Wt → LB.Emb → Fin LB.m → ℤ) (Aμ : Wt → ℕ) (Vμ : Wt → ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid)
    (JA : ℕ → Ideal D.R₀.R) (Ref : Wt → PolarisedDeformation.Pt D.R₀ → (LB.IwahoriDoubleCoset₃ → Ql l) → Prop) (x₀ : (ℕ → G) → Ql l) (u : PS E hA)
    (𝒦 𝒦₀ : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid)) : Prop :=
  ∃ (𝒜 : AutDat E Rank.r q 1 D U (fun _ => 1) Q (DnW ix Q) (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ Wt Vμ (fun μ => JA (Aμ μ)) Ref x₀)
    (_ : 𝒜.𝔇 = 𝔇) (thn : ∀ n, G → ℕ → 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) (ℓ : Ig → ℕ → ℕ),
    𝒜.t = LB.t0c ∧ 𝒜.u = u ∧ HEq 𝒜.𝒦 𝒦 ∧ HEq 𝒜.𝒦₀ 𝒦₀ ∧ 𝒜.g = 1 ∧ (∀ i b, 𝒜.η i b = W.η i) ∧
    HEq 𝒜.Th (fun (γ : ℕ → G) (e : ℕ) => algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l) fun n =>
      W.φ n (MvPolynomial.C (thn n (γ n) e))) ∧
    (∀ γ, 𝒜.X γ = -𝒜.Th γ (Rank.r - 1)) ∧
    (∀ n i, (∀ k : Fin Rank.r, 𝒬.IsElementarySymmetricInvariant _ n i (k.val + 1) ((-1) ^ (k.val + 1) * thn n ((Q n).φ i)⁻¹ (Rank.r - (k.val + 1)))) ∧
      thn n ((Q n).φ i)⁻¹ Rank.r = 1 ∧ ∀ e > Rank.r, thn n ((Q n).φ i)⁻¹ e = 0) ∧
    (∀ n, ∀ γ ∈ DnW ix Q n, (∃ i, γ = ((Q n).φ i)⁻¹) ∨ ∃ a, FrI (ix n a).1 γ ∧ HkP ix n (ix n a).1 (thn n γ)) ∧
    (∀ n a, ∃ γ, FrI (ix n a).1 γ ∧ HkP ix n (ix n a).1 (thn n γ)) ∧
    (∀ n g e, g ∉ DnW ix Q n → thn n g e = 0) ∧
    (∀ ε, ε ≤ ‖(l : Ql l)‖ ^ K₀ → 𝒜.rad ε = ε' ε) ∧
    (∀ γ, (∀ n, γ n ∈ Gal L) → ∀ e, Tendsto (fun n => ((gen R' (γ n)).val.charpoly.coeff e : Ql l)) (U : Filter ℕ)
      (nhds (𝒜.th₀ γ e))) ∧
    (∀ μ (val : LB.IwahoriDoubleCoset₃ → Ql l), iw ∨ IsGenericOperatorValues W (lam μ) val →
      MvPolynomial.eval₂ (algebraMap (OE E) (Ql l)) val (𝒜.dlP μ) ≠ 0) ∧
    (∀ μ, OkE (Aμ μ) (𝒜.𝓔 μ)) ∧
    (∀ i n, (ℓ i n).Prime ∧ EllOk (ℓ i n)) ∧
    ∃ (eI : Ig ≃ 𝒜.Ig) (hd : 𝒜.dL = dL), (∀ k, (𝒜.cc k).cast hd = cc (k.cast hd)) ∧
      ∀ i, Tendsto (fun n => (ℓ i n : Ql l)) (U : Filter ℕ) (nhds (𝒜.qL (eI i))) ∧
        ∀ n k, 𝒜.γg (eI i) k n ∈ Nr i n (k.cast hd) ∧ ∃ w : AdelicSymplecticBasics.Pl L, FrI w (𝒜.γg (eI i) k n) ∧
          Ideal.absNorm w.asIdeal = ℓ i n

theorem gal_cyc_le (p : ℕ) {a b : ℕ} (h : a ≤ b) : Gal (cyc (p ^ b)) ≤ Gal (cyc (p ^ a)) :=
  IntermediateField.fixingSubgroup_antitone (IntermediateField.adjoin.mono _ _ _ fun z (hz : z ^ (p ^ a) = 1) => by
    show z ^ (p ^ b) = 1
    obtain ⟨c, hc⟩ := pow_dvd_pow p h
    rw [hc, pow_mul, hz, one_pow])

theorem taylorWiles_level_mono {q : ℕ} {Q : FramedDeformation.TaylorWilesPrimes q} {p N n : ℕ} {F L : Fld} {T : Finset (Ideal Zb)} (h : Q.Ok p (N + n) F L T) :
    Q.Ok p n F L T where
  max := h.max
  out := h.out
  inj := h.inj
  split := fun i => (h.split i).trans (inf_le_inf_left _ (gal_cyc_le p (by omega)))
  frob := h.frob
  tame := h.tame

theorem level_eq_levI_of_iwahori₂ {L : Fld} [NumberField L] {m l : ℕ} {iw : Prop} {J : LvJ L m}
    (h : ∀ w ∈ UnitaryTraceFormula.ovP L l, J w = WeightedShifting.iwahoriOrHyperspecialLevel₂ iw m w) (hi : iw) : J = ChangeOfWeight.PatchingLocalRings.iwahoriLevelAbove l J := by
  funext w; unfold ChangeOfWeight.PatchingLocalRings.iwahoriLevelAbove; split_ifs with hw
  · rw [h w hw]; unfold WeightedShifting.iwahoriOrHyperspecialLevel₂; rw [if_pos hi]
  · rfl

theorem level_eq_levH_of_not_iwahori {L : Fld} [NumberField L] {m l : ℕ} {iw : Prop} {J : LvJ L m}
    (h : ∀ w ∈ UnitaryTraceFormula.ovP L l, J w = WeightedShifting.iwahoriOrHyperspecialLevel₂ iw m w) (hi : ¬ iw) : J = hyperspecialAtResidueCharLevel l (ChangeOfWeight.PatchingLocalRings.iwahoriLevelAbove l J) := by
  funext w; unfold hyperspecialAtResidueCharLevel ChangeOfWeight.PatchingLocalRings.iwahoriLevelAbove; split_ifs with hw
  · rw [h w hw]; unfold WeightedShifting.iwahoriOrHyperspecialLevel₂; rw [if_neg hi]
  · rfl

theorem degreeShiftingAtEveryWeight_mono {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {E : Cf l} {q m : ℕ}
    {ι : Ql l ≃+* ℂ} {J' : LvJ L m} {S : Finset (AdelicSymplecticBasics.Pl L)} {θ' : IxS m S → OE E} {T : Finset (Ideal Zb)}
    {box : ℕ → TorsionLocalCondition l (Fin m)} {R' : AutomorphyLiftingStatement.Rep m (Ol l)} {ε' : ℝ → ℝ} {Cw : ℕ → Set (AdelicSymplecticBasics.Pl L)} {Q : ℕ → FramedDeformation.TaylorWilesPrimes q}
    {Y : ∀ n, TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J') (sphericalHeckeMultiset m S)} {dL : ℕ} {cc : Fin dL → Fin dL} {P P' : ℕ → Prop}
    {OkE : ℕ → Finset ℤ → Prop} (hP : ∀ ℓ, P' ℓ → P ℓ) (h : DegreeShiftingAtEveryWeight ι J' θ' T box R' ε' Cw Q Y cc P OkE) :
    DegreeShiftingAtEveryWeight ι J' θ' T box R' ε' Cw Q Y cc P' OkE := by
  intro A wt V _ _ ρC d W h1 h2 h3 h4
  obtain ⟨s, N₁, Kf, 𝓔, Γ, g1, g2, g3, g4⟩ := h A wt V ρC d W h1 h2 h3 h4
  refine ⟨s, N₁, Kf, 𝓔, Γ, g1, g2, g3, fun n b hb => ?_⟩
  obtain ⟨bad, hbad⟩ := g4 n b hb
  exact ⟨bad, fun ℓ hℓ hb' he => hbad ℓ hℓ hb' (hP ℓ he)⟩

theorem aut_of (hAut : ChangeOfWeight.T.AutDatEx2) {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime]
    {ι : Ql l ≃+* ℂ} {E : Cf l} (I : PatchingInputRecord L n₀ mC l ι E) : letI := I.rk
    ∀ (r : ℕ) (b : LocalBaseFunctorData E L I.q I.J I.S r) (n₁ : ℕ → ℕ) (Aμ : ClassicalWeightIndex b.LM.Emb Rank.r r → ℕ)
      (Vμ : ClassicalWeightIndex b.LM.Emb Rank.r r → ProfiniteCoefficientModule b.kA.A.R b.LocalBaseData.IwahoriTorusMonoid) (JA : ℕ → Ideal I.D.R₀.R)
      (θ' : IxS (n₀ * mC) I.S → OE E) (dL : ℕ) (cc : Fin dL → Fin dL) (Nr : Bool → ℕ → Fin dL → Set G)
      (𝒦 𝒦₀ : DeltaFunctor (b.𝔇.Tr l) (ProfiniteCoefficientModule (PS E (I.q + r + 1)) b.LocalBaseData.IwahoriTorusMonoid)) (K₀ : ℕ),
    b.toBLev.Ok I.Q I.E₀ n₁ → b.Ok I.ϖ I.iw → b.ClassicalModules I.A₀ Aμ Vμ →
    Boxes I.D I.A₀ (fun A => if A = I.A₀ then I.𝒞.up2 else (I.𝒞A A).up2) JA →
    (∀ x, IsHeckeEigenvalueOfRep I.R' x.1.1 (x.2.val + 1) (θ' x)) →
    DegreeShiftingAtEveryWeight ι I.J θ' I.D.T I.box I.R' (I.rad I.δ₀) (b.ConjugatePlaceSet I.E₀) I.Q b.Y cc (IsAuxiliaryPrime₂ l (n₀ * mC) b.cP L I.K0)
      (OkE (n₀ * mC)) →
    (∀ i n (bad : Finset ℕ), ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∉ bad ∧ (IsAuxiliaryPrime₂ l (n₀ * mC) b.cP L I.K0 ℓ ∧ ℓ ≠ l) ∧
      ∃ w : Fin dL → AdelicSymplecticBasics.Pl L, Function.Injective w ∧ (∀ v : AdelicSymplecticBasics.Pl L, (ℓ : 𝓞 L) ∈ v.asIdeal ↔ v ∈ Set.range w) ∧
      (∀ k, w (cc k) = UnitaryLift.cP (w k)) ∧
      ∀ k, Ideal.absNorm (w k).asIdeal = ℓ ∧ (∃ a, (b.ix n a).1 = w k) ∧ {γ | FrI (w k) γ ∧ γ ∈ Nr i n k}.Infinite) →
    (letI := b.kA.lr; IsAnchoredToCones b.𝔇 b.LocalBaseData.t0c 0 l 𝒦) → IsAnchoredToPlainComplexes b.𝔇 l 𝒦₀ → 0 < K₀ → ‖(l : Ql l)‖ ^ K₀ < I.δ₀ →
    letI := b.kA.lr; letI := b.lO; letI := b.aO
    ExistsAutomorphicDatum b.ix b.W I.iw I.D I.R' I.Q (I.rad I.δ₀) K₀ dL cc (fun ℓ => IsAuxiliaryPrime₂ l (n₀ * mC) b.cP L I.K0 ℓ ∧ ℓ ≠ l)
      (OkE (n₀ * mC)) Bool Nr (ClassicalWeightIndex b.LM.Emb Rank.r r)
      (fun μ => μ.1.1) Aμ Vμ JA (fun _ _ _ => True) (fun _ => 0) 0 𝒦 𝒦₀ := by
  letI := I.rk
  intro r b n₁ Aμ Vμ JA θ' dL cc Nr 𝒦 𝒦₀ K₀ hb1 hb hM hJA hθ hds hell hK hK0 h0 hKδ
  letI := b.kA.lr; letI := b.lO; letI := b.aO
  have fd : FiniteDimensional ℚ_[l] E := I.top.ok.fd
  have hpos : 0 < Rank.r := lt_trans Nat.zero_lt_one I.one_lt
  have hcase : (I.iw ∧ I.J = ChangeOfWeight.PatchingLocalRings.iwahoriLevelAbove l I.J ∧
        (if I.iw then b.W.LA.SemilocalIwahoriSubgroup Rank.r else hyperspecialSubgroup b.W.LA Rank.r) = b.W.LA.SemilocalIwahoriSubgroup b.LocalBaseData.m) ∨
      (¬ I.iw ∧ I.J = hyperspecialAtResidueCharLevel l (ChangeOfWeight.PatchingLocalRings.iwahoriLevelAbove l I.J) ∧
        (if I.iw then b.W.LA.SemilocalIwahoriSubgroup Rank.r else hyperspecialSubgroup b.W.LA Rank.r) = hyperspecialSubgroup b.W.LA b.LocalBaseData.m) := by
    by_cases hi : I.iw
    · exact Or.inl ⟨hi, level_eq_levI_of_iwahori₂ I.lev hi, if_pos hi⟩
    · exact Or.inr ⟨hi, level_eq_levH_of_not_iwahori I.lev hi, if_neg hi⟩
  have hlevI : ∀ w ∈ UnitaryTraceFormula.ovP L l, ChangeOfWeight.PatchingLocalRings.iwahoriLevelAbove l I.J w = AutomorphicRepresentationsGL.Iw w Rank.r := fun w hw => by
    unfold ChangeOfWeight.PatchingLocalRings.iwahoriLevelAbove; rw [if_pos hw]; rfl
  have heta : ∀ a, b.W.η a ∈ maximalIdeal (PS E (I.q + r + 1)) := fun a => by
    rw [hb.eta a]; exact ReciprocityAssembly.PowerSeriesUniversalProperty.X_max fd b.kA.A (AlgHom.id _ _) _
  have hell' : ∃ e : ℕ, 0 < e ∧ ∃ w : b.O'ˣ, ((l : ℕ) : b.O') = b.ϖ' ^ e * w := by
    obtain ⟨e, w, he, hw, -⟩ := hb.ell.2; exact ⟨e, he, w, hw⟩
  have hops : ∀ n a, (b.ix n a).2.2 = true ∧ 0 < (b.ix n a).2.1 ∧ (b.ix n a).1 ∈ b.ConjugatePlaceSet I.E₀ n ∧
      ∃ y, ((b.Y n).inj y).1.1 = (b.ix n a).1 := fun n a => by
    obtain ⟨h1, h2, -, h4, -, -, h7⟩ := hb1.ops n a; exact ⟨h1, h2, h4, h7⟩
  have hinj : ∀ n, Function.Injective (b.ix n) ∧ Function.Injective (b.ixb n) ∧ Function.Injective (I.Q n).φ :=
    fun n => ⟨(hb1.inj n).1, (hb1.inj n).2, I.injφ n⟩
  have hlev : ∀ n, (I.Q n).Ok l n I.D.F I.D.L I.D.T ∧ TwOf (b.Y n) (I.Q n) (placesOverSplitPrimes I.E₀ L) ∧ (b.Y n).w = b.Λ.w n ∧
      HEq (b.Y n).ϖ (b.Λ.π n) ∧ HEq (b.Y n).u (b.Λ.u n) ∧
      (∀ a, b.ixb n (b.ιx n a) = (((b.Y n).inj a).1.1, ((b.Y n).inj a).2.val + 1, true)) ∧
      ∀ i, l ^ n ∣ Ideal.absNorm ((b.Y n).w i).asIdeal - 1 ∧ IsFrob L ((I.Q n).P i) ((I.Q n).φ i) ∧
        I.δ₀ ≤ ‖(gen I.R' ((I.Q n).φ i)).val.charpoly.discr‖ := fun n => by
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hb1.lev n
    exact ⟨taylorWiles_level_mono (I.tw n).1, t1, t2, t3, t4, t5, fun i => ⟨(t6 i).1, (t6 i).2, ((I.tw n).2.2 i).2⟩⟩
  have hbox : ∀ A, TrT (I.box A) ∧ LimitClosureCondition (bothBlocksCondition (I.box A)) (if A = I.A₀ then I.𝒞.up2 else (I.𝒞A A).up2) False I.D.F
      I.D.L (fun g => I.D.a g) ∧ FramedDeformation.GlobalLiftingData.Ok { I.D with J := JA A } ∧
      ∀ y : PolarisedDeformation.Pt I.D.R₀, y ∈ PolarisedDeformation.V I.D.R₀ (JA A) ↔ ∀ P : I.D.T, (l : Zb) ∈ P.1 →
        (if A = I.A₀ then I.𝒞.up2 else (I.𝒞A A).up2) I.D.L P.1 fun g => (I.D.ρ (Sum.inl P) g).map y := fun A => by
    refine ⟨I.trT A, ?_, (hJA.2 A).1, (hJA.2 A).2.2⟩
    by_cases h : A = I.A₀
    · rw [if_pos h, h]; exact I.closureCondition
    · rw [if_neg h]; exact I.closA A
  haveI : Fintype b.LM.Emb := b.LM.ft
  haveI : Countable (ClassicalWeightIndex b.LM.Emb Rank.r r) := by unfold ClassicalWeightIndex; infer_instance
  have hrad : ∀ ε > 0, 0 < I.rad I.δ₀ ε := fun ε hε => I.radius_pos₂ _ _ I.δ₀pos hε
  have hstd : ∀ μ : ClassicalWeightIndex b.LM.Emb Rank.r r, b.hL.IsStd μ.1.1 μ.1.2 (patchingVariableIdeal I.q r b.sc μ.2.1 μ.2.2) (Vμ μ) ∧
      ∀ e a, |μ.1.1 e a| ≤ Aμ μ := fun μ => ⟨hM.1 μ, (hM.2 μ).1⟩
  exact hAut l E L I.q b.U b.Λ b.𝒬 b.𝒬b b.ix b.ixb b.ιb (ChangeOfWeight.PatchingLocalRings.iwahoriLevelAbove l I.J) I.S (I.q + r + 1) b.O' b.LocalBaseData b.𝔇 b.W b.s
    b.ϖ' b.hL b.eb I.iw I.J (if I.iw then b.W.LA.SemilocalIwahoriSubgroup Rank.r else hyperspecialSubgroup b.W.LA Rank.r) ι I.D I.R' θ' I.Q b.Y b.ιx
    (placesOverSplitPrimes I.E₀ L) (b.ConjugatePlaceSet I.E₀) I.box (fun A => if A = I.A₀ then I.𝒞.up2 else (I.𝒞A A).up2) JA (I.rad I.δ₀) I.δ₀ K₀
    dL cc (fun ℓ => IsAuxiliaryPrime₂ l (n₀ * mC) b.cP L I.K0 ℓ ∧ ℓ ≠ l) (OkE (n₀ * mC)) Bool Nr (ClassicalWeightIndex b.LM.Emb Rank.r r) (fun μ => μ.1.1)
    (fun μ => μ.1.2) (fun μ => patchingVariableIdeal I.q r b.sc μ.2.1 μ.2.2) Aμ Vμ (fun _ _ _ => True) (fun _ => 0) 0 𝒦 𝒦₀
    fd hpos I.emb hb1.free hcase hlevI hb1.good.1 hb1.generalLinearData.1 hb1.generalLinearData.2 hb.twin hb.idl heta hb.alg hb.eb hell'
    hb1.ixb hops hb1.all hinj hlev I.top.polarization_condition I.top.hL I.top.hF (fun g hg => (I.blk g hg).1) hθ hbox hrad h0 hKδ
    (degreeShiftingAtEveryWeight_mono (fun _ h => h.1) hds) hell hstd hK hK0

end AutomorphicDataHypotheses
end NearbyCycles
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open ReciprocityAssembly.A (hyperspecialSubgroup hyperspecialAtResidueCharLevel)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open FramedDeformation.GlobalPatchedRing (PatchedRingCoordinates Raw IsUltrafilterLimit IsSequenceInSubgroup)
open ChangeOfWeight ChangeOfWeight.PatchingLocalRings ChangeOfWeight.PatchingBaseLevels

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace NearbyCycles
namespace PatchingRecordConstruction

set_option maxHeartbeats 1600000 in
theorem rec_of {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}
    (I : PatchingInputRecord L n₀ mC l ι E) : letI := I.rk
    ∀ (r : ℕ) (b₁ : BLev E L I.q I.J I.S) (kA : PowerSeriesCompleteLocal E (I.q + r + 1)) (kS : PowerSeriesCompleteLocal E I.q) (O' : Subring E)
      (lO : IsLocalRing O') (aO : Algebra O' (PS E (I.q + r + 1))) (LM : LocalBaseOfSize O') (s' : ℕ) (ϖ' : O')
      (hL : LocalHypotheses₂ (LM.B Rank.r) s' ϖ') (eb : LM.Emb ≃ (L →+* Ql l)) (sc' : OE E) (sA : kS.A.R →ₐ[OE E] kA.A.R)
      (𝔇 : PatchedFunctor kA.A.R (LM.B Rank.r).IwahoriTorusMonoid (LM.B Rank.r).IwahoriDoubleCoset₃ b₁.U)
      (W : @ConcretePatchedFunctor _ l _ E L _ _ I.q b₁.U b₁.Λ b₁.𝒬 (ChangeOfWeight.PatchingLocalRings.iwahoriLevelAbove l I.J) (I.q + r + 1) kA.lr O' (LM.B Rank.r) 𝔇)
      (n₁ : ℕ → ℕ) (Aμ : ClassicalWeightIndex LM.Emb Rank.r r → ℕ) (Vμ : ClassicalWeightIndex LM.Emb Rank.r r → ProfiniteCoefficientModule kA.A.R (LM.B Rank.r).IwahoriTorusMonoid)
      (JA : ℕ → Ideal I.D.R₀.R) (g : BaseGaloisData I.D I.Q b₁.U kS I.Λ) (j₀ : I.D.T → Bool → Qb →+* Ql l)
      (Pd : PlacesOverPData l Rank.r I.D.R₀.R LM.Emb (LM.B Rank.r).IwahoriDoubleCoset₃) (Cp : PlaceComparison (LB := LM.B Rank.r) W.D Pd)
      (Gl : PlaceGaloisData (LB := LM.B Rank.r) W.pa W.κa W.D I.D I.cx Pd Cp) (eV : Pd.V ≃ I.D.PlacesAboveResidueChar₂ × Bool)
      (θ' : IxS (n₀ * mC) I.S → OE E) (dL : ℕ) (cc : Fin dL → Fin dL) (σk : Fin dL → G) (g₀ : Bool → G)
      (gd gs : G) (Fn' : ℕ → Fld) (𝒦 𝒦₀ : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule kA.A.R (LM.B Rank.r).IwahoriTorusMonoid)) (K₀ s cP : ℕ) (sc : OE E)
      (L₁ : Fld),
    b₁.Ok I.Q I.E₀ n₁ → LocalBaseFunctorData.Ok ⟨b₁, kA, kS, O', lO, aO, LM, s', ϖ', hL, eb, sc', sA, 𝔇, W⟩ I.ϖ I.iw →
    LocalBaseFunctorData.ClassicalModules ⟨b₁, kA, kS, O', lO, aO, LM, s', ϖ', hL, eb, sc', sA, 𝔇, W⟩ I.A₀ Aμ Vμ →
    Boxes I.D I.A₀ (fun A => if A = I.A₀ then I.𝒞.up2 else (I.𝒞A A).up2) JA →
    g.Ok L I.r I.rt I.x₀ I.y₀ I.y₁ (algebraMap _ I.Λ.R I.ϖ ^ I.b) →
    (∀ x a', Ideal.Quotient.mk _ a' = I.j (g.xΛ x) → g.ξs x - I.a₀ a' ∈ FramedDeformation.spanAlgebraMapPow I.ϖ I.N (OE E)) →
    (∀ x a', Ideal.Quotient.mk _ a' = I.j (g.xΛ x) → g.ξR x - I.a₁ a' ∈ FramedDeformation.spanAlgebraMapPow I.ϖ I.N (OE E)) →
    (AutomorphicRepresentationsGL.IsCx I.cx ∧ I.cx ∈ Gal I.D.F ∧ I.cx ∉ Gal I.D.L ∧ I.cx * I.cx = 1 ∧
      ∀ g ∈ Gal I.D.L, I.cx * g * I.cx⁻¹ ∈ Gal I.D.L) →
    LocalBaseFunctorData.PlacesOverL ⟨b₁, kA, kS, O', lO, aO, LM, s', ϖ', hL, eb, sc', sA, 𝔇, W⟩ I.D I.cx j₀ Pd Cp Gl eV →
    (∀ v, ∃ ϖv, SemistableCompatibility.UnifOf (Pd.H v) ϖv ∧ ∀ δ ∈ Pd.T v, Pd.π v δ = δ ϖv) →
    (∀ x, IsHeckeEigenvalueOfRep I.R' x.1.1 (x.2.val + 1) (θ' x)) →
    (∀ g : G, ∃! k, g * (σk k)⁻¹ ∈ Gal L) → (∀ k, I.cx * σk k * (σk (cc k))⁻¹ ∈ Gal L) →
    g₀ true = gd → g₀ false = gs → (∀ i (σ : G), σ * g₀ i * σ⁻¹ ∈ Gal L ⊓ Gal I.K0) →
    (∀ n, g.Fn n ≤ Fn' n ∧ FiniteDimensional ℚ (Fn' n) ∧ GalOver ⊥ (Fn' n)) →
    𝒦₀.D = 𝔇.TopDegree → (∀ a b c, 𝒦₀.Ses a b c ↔ ProfiniteCoefficientModule.ShortExactExists a b c) →
    (∀ (x : kA.A.R) a c, ProfiniteCoefficientModule.IsCokernelOfSmul x a c → 𝒦₀.SesX (𝔇.alg l x) a c ∧ ∀ j (v : 𝒦₀.K j c), 𝔇.alg l x • v = 0) →
    ((∀ n, DnW b₁.ix I.Q n ⊆ Gal I.D.L) ∧ FrobeniusSetsDense I.D b₁.L₁ (DnW b₁.ix I.Q)) →
    I.ε₀ < 1 → I.ε₀ ≤ ‖(l : Ql l)‖ ^ K₀ → s' = s → sc' = sc → b₁.cP = cP → b₁.L₁ = L₁ →
    (letI := kA.lr; letI := lO; letI := aO
      NearbyCycles.AutomorphicDataHypotheses.ExistsAutomorphicDatum b₁.ix W I.iw I.D I.R' I.Q (I.rad I.δ₀) K₀ dL cc
        (fun ℓ => IsAuxiliaryPrime₂ l (n₀ * mC) b₁.cP L I.K0 ℓ ∧ ℓ ≠ l) (OkE (n₀ * mC)) Bool
        (fun i n k => {γ | ∃ h ∈ Gal (Fn' n), γ = σk k * (g₀ i * h) * (σk k)⁻¹}) (ClassicalWeightIndex LM.Emb Rank.r r)
        (fun μ => μ.1.1) Aμ Vμ JA (fun _ _ _ => True) (fun _ => 0) 0 𝒦 𝒦₀) →
    ∃ B : I.Base r, I.PatchingBaseLaws B ∧ Classicality.T.Slow B.Λ n₁ ∧ B.s = s ∧ B.sc = sc ∧ B.cx = I.cx ∧ B.ε₀ = I.ε₀ ∧ B.cP = cP ∧
      B.L₁ = L₁ ∧ (∀ v, B.Pd.j v = j₀ (B.eV v).1.1 (B.eV v).2) ∧ (∃ i, B.g₀ i = gd) ∧ (∃ i, B.g₀ i = gs) ∧
      ∀ i, B.g₀ i = gd ∨ B.g₀ i = gs := by
  letI := I.rk
  intro r b₁ kA kS O' lO aO LM s' ϖ' hL eb sc' sA 𝔇 W n₁ Aμ Vμ JA g j₀ Pd Cp Gl eV θ' dL cc σk g₀ gd gs Fn' 𝒦 𝒦₀
    K₀ s cP sc L₁ hb1 hb hM hJA hg1 hg2 hg3 hcx hP hun hθ hσ1 hσ2 hgd hgs hg₀ hFn' h01 h02 h03 hden hε1 hεK hbs hbsc
    hcP hL₁ aut
  obtain ⟨𝒜, h𝔇, thn, ℓ, ht, hu, hK, hK0, hg, hη, hTh, hX, hthQ, hthD, hthA, hoff, hrad, hth₀, hdl, hexp, hℓp,
    eI, hd, hcc, hlim⟩ := aut
  subst hd
  simp only [Fin.cast_eq_self] at hcc hlim
  have hcc' : ∀ k, 𝒜.cc k = cc k := hcc
  subst h𝔇
  let g₀' : 𝒜.Ig → G := fun j => g₀ (eI.symm j)
  let ℓ' : 𝒜.Ig → ℕ → ℕ := fun j => ℓ (eI.symm j)
  have hlim' : ∀ j, Tendsto (fun n => (ℓ' j n : Ql l)) (b₁.U : Filter ℕ) (nhds (𝒜.qL j)) ∧ ∀ n k,
      (∃ h ∈ Gal (Fn' n), 𝒜.γg j k n = σk k * (g₀' j * h) * (σk k)⁻¹) ∧
      ∃ w : AdelicSymplecticBasics.Pl L, FrI w (𝒜.γg j k n) ∧ Ideal.absNorm w.asIdeal = ℓ' j n := by
    intro j
    have h := hlim (eI.symm j)
    rw [Equiv.apply_symm_apply] at h
    exact h
  have hx12 := hσ1 1
  obtain ⟨k₀, -⟩ := hx12
  have hq : ∀ j, 𝒜.qL j * AutomorphyLiftingStatement.eps l (g₀' j) = 1 := fun j =>
    NearbyCycles.CyclotomicCharacterFrobeniusNorm.limit_mul_eps_eq_one (L := L) hb1.free (fun n => (hg1.fn n).2.2.2.trans (hFn' n).1) (σ := σk k₀)
      (γ := fun n => 𝒜.γg j k₀ n) (fun n => ((hlim' j).2 n k₀).1) (fun n => ((hlim' j).2 n k₀).2)
      (fun n h => (hℓp (eI.symm j) n).2.2
        ((Nat.prime_dvd_prime_iff_eq Fact.out (hℓp (eI.symm j) n).1).1 h).symm) (hlim' j).1
  have hK0' : 𝒜.𝒦₀ = 𝒦₀ := eq_of_heq hK0
  have hTh' := eq_of_heq hTh
  let B : I.Base r :=
    { U := b₁.U, kA := kA, kS := kS, Λ := b₁.Λ, 𝒬 := b₁.𝒬, 𝒬b := b₁.𝒬b, ix := b₁.ix,
      ixb := b₁.ixb, ιb := b₁.ιb, Y := b₁.Y, ιx := b₁.ιx, O' := O', lO := lO, aO := aO, LM := LM, s := s',
      ϖ' := ϖ', hL := hL, eb := eb, JA := JA, Aμ := Aμ, Vμ := Vμ, 𝒜 := 𝒜, W := W, levelwiseMap := thn, cx := I.cx,
      Pd := Pd, Cp := Cp, Gl := Gl, Rw := g.Rw, sA := sA, sZ := g.sZ, xΛ := g.xΛ, fΛ := g.fΛ, G₀ := g.G₀,
      fr := g.fr, ξs := g.ξs, ξR := g.ξR, aG := g.aG, eV := eV, cP := b₁.cP, L₁ := b₁.L₁, sc := sc',
      ε₀ := I.ε₀, θ' := θ', g₀ := g₀', σk := σk, Fn := Fn', ℓ := ℓ' }
  have hlv : B.TaylorWilesLevelConditions I.E₀ :=
    { free := hb1.free, good := hb1.good, generalLinearData := hb1.generalLinearData, ixb := hb1.ixb, ops := hb1.ops,
      all := hb1.all, inj := hb1.inj, lev := hb1.lev, twp := hb1.twp, pk := hb1.pk, psi := hb1.psi }
  have hlo : B.OkA I.ϖ I.iw I.A₀ :=
    { emb := hb.emb, dvr := hb.dvr, uni := hb.uni, alg := hb.alg, rad := hb.rad,
      one := hb.one, ell := hb.ell, sc := hb.sc, std := hM.1, bnd := hM.2, jA₀ := hJA.1, sA := hb.sA, sAr := hb.sAr }
  have hpl : B.PatchedComplexLaws I.ϖ :=
    { discreteValuationCondition := hb.discreteValuationCondition, cx := hcx, ok := hP.ok, eV := hP.heV, same := hP.same, pi := hP.pi,
      unif := hun, tU := hP.tU, ex := hP.ex, eb := hb.eb, dvd := hb.dvd }
  have hhk : B.HeckeIdealLaws I.iw I.R' (I.rad I.δ₀) I.K0 := by
    refine
      { idl := hb.idl, top := hb.top, eta := fun i => ⟨hb.eta i, fun k => hη i k⟩, twin := hb.twin,
        t0 := ⟨ht, hg⟩, k0 := ?_, th := fun γ e => congrFun (congrFun hTh' γ) e, trX := hX, thQ := hthQ,
        thD := hthD, thOff := hoff, thA := hthA, eps0 := ⟨I.ε₀pos, hε1, hrad I.ε₀ hεK⟩, heckeOperatorValue₂ := hθ, th₀ := hth₀,
        dlP := fun μ val h => hdl μ val h, exps := fun μ => hexp μ, tr := ?_, fn := ?_, lv := ?_,
        gam := fun i k n => (hlim' i).2 n k, qL := fun i => ⟨(hlim' i).1, hq i⟩ }
    · subst hK0'
      exact ⟨h01, h02, h03⟩
    · refine ⟨hσ1, fun k => ?_, fun i σ => (hg₀ (eI.symm i) σ).1⟩
      show I.cx * σk k * (σk (𝒜.cc k))⁻¹ ∈ Gal L
      exact (congrArg (fun c => I.cx * σk k * (σk c)⁻¹ ∈ Gal L) (hcc' k)).mpr (hσ2 k)
    · exact fun n => ⟨(hFn' n).2.1, (hFn' n).2.2, (hg1.fn n).2.2.1.trans (hFn' n).1,
        (hg1.fn n).2.2.2.trans (hFn' n).1⟩
    · exact fun γ γ' h1 h2 h3 => hg1.lv γ γ' h1 h2 fun n => Gal_anti (hFn' n).1 (h3 n)
  have hga : B.GaloisSideConditions I.r I.rt I.x₀ I.y₀ I.y₁ (algebraMap _ I.Λ.R I.ϖ ^ I.b)
      (fun A => if A = I.A₀ then I.𝒞.up2 else (I.𝒞A A).up2) :=
    { sZ := hg1.sZ, xr := hg1.xr, xα := hg1.xα,
      quasiProjective := hg1.quasiProjective, cnt := hg1.cnt, xs := hg1.xs, xR := hg1.xR, aG := hg1.aG, box := hJA.2, den := hden }
  refine ⟨B, ⟨hlv, hlo, hpl, hhk, hga, ⟨hg2, hg3⟩⟩, hb1.slow, hbs, hbsc, rfl, rfl, hcP, hL₁, hP.jj,
    ⟨eI true, ?_⟩, ⟨eI false, ?_⟩, fun j => ?_⟩
  · show g₀ (eI.symm (eI true)) = gd
    rw [Equiv.symm_apply_apply, hgd]
  · show g₀ (eI.symm (eI false)) = gs
    rw [Equiv.symm_apply_apply, hgs]
  · show g₀ (eI.symm j) = gd ∨ g₀ (eI.symm j) = gs
    cases h : eI.symm j
    · exact Or.inr (hgs)
    · exact Or.inl (hgd)


end PatchingRecordConstruction
end NearbyCycles
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open ReciprocityAssembly.A (hyperspecialSubgroup hyperspecialAtResidueCharLevel)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open FramedDeformation.GlobalPatchedRing (PatchedRingCoordinates Raw IsUltrafilterLimit IsSequenceInSubgroup)
open ChangeOfWeight ChangeOfWeight.PatchingLocalRings ChangeOfWeight.PatchingBaseLevels

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace NearbyCycles
namespace BaseLevelsAuxiliary

theorem den_of (hW : ChangeOfWeight.GaloisSetting.WDenOf) {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime]
    {ι : Ql l ≃+* ℂ} {E : Cf l} (I : PatchingInputRecord L n₀ mC l ι E) : letI := I.rk
    ∀ (b : BLev E L I.q I.J I.S) (n₁ : ℕ → ℕ), b.Ok I.Q I.E₀ n₁ →
    (∀ n, DnW b.ix I.Q n ⊆ Gal I.D.L) ∧ FrobeniusSetsDense I.D b.L₁ (DnW b.ix I.Q) := by
  letI := I.rk
  intro b n₁ hb
  have hpos : 0 < n₀ * mC := lt_trans Nat.zero_lt_one I.one_lt
  have hφ : ∀ n i, (I.Q n).φ i ∈ Gal L := fun n i => (((hb.lev n).2.2.2.2.2 i).2).1
  refine ⟨fun n γ hγ => ?_, ?_⟩
  · rw [I.top.hL]
    rcases hγ with ⟨i, rfl⟩ | ⟨a, P, -, hP⟩
    · exact (Gal L).inv_mem (hφ n i)
    · simpa using (Gal L).inv_mem hP.1
  · refine hW l (n₀ * mC) b.cP L I.E₀ b.L₁ E I.D I.Q (fun n => b.𝒬.I n) b.ix hb.psi I.top.hL hφ fun n => ?_
    refine ⟨↑I.S ∪ Set.range (b.Y n).w, (I.S.finite_toSet).union (Set.finite_range _), fun w hw hZ => ?_⟩
    have hS : w ∉ I.S := fun h => hZ (Or.inl h)
    have hY : ∀ i, w ≠ (b.Y n).w i := fun i h => hZ (Or.inr ⟨i, h.symm⟩)
    let x : IxS (n₀ * mC) I.S := (⟨w, hS⟩, ⟨0, hpos⟩)
    obtain ⟨y, hy⟩ := ((hb.lev n).1.rng x).2 ⟨hw.1, hY⟩
    have hyw : ((b.Y n).inj y).1.1 = w := by rw [hy]
    obtain ⟨a, ha⟩ := hb.all n y (by rw [hyw]; exact Or.inl hw)
    exact ⟨a, by rw [ha, hyw]⟩

end BaseLevelsAuxiliary
end NearbyCycles
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open ReciprocityAssembly.A (hyperspecialSubgroup hyperspecialAtResidueCharLevel)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open FramedDeformation.GlobalPatchedRing (PatchedRingCoordinates Raw IsUltrafilterLimit IsSequenceInSubgroup)
open ChangeOfWeight ChangeOfWeight.PatchingLocalRings ChangeOfWeight.PatchingBaseLevels

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace ChangeOfWeight
namespace PatchingBaseLevels

set_option maxHeartbeats 1600000 in
theorem baseEx_of (hLev : ExLev) (hCon : ExCon) (hMod : ExMod) (hBox : ExBox) (hGal : ExGal) (hPlc : ExistsPlaces)
    (hDs : ExistsDegreeShift) (hEll : ExEll) (hUnif : ExUnif) (hAut : ChangeOfWeight.T.AutDatEx2) (hKA : ChangeOfWeight.T.AnchoredFiniteSlopeDeltaFunctor) (hKA0 : ChangeOfWeight.T.AnchoredPlainDeltaFunctor)
    (hW : ChangeOfWeight.GaloisSetting.WDenOf) : ChangeOfWeight.T.BaseEx := by
  intro L _ _ n₀ mC l _ ι E I r s sc n₁ j₀ K₀ cP L₁ gd gs hs hsc hj hK₀ hε1 hεK hKδ hc₀ hpsi hgg
  letI := I.rk
  have hx1 := hLev L n₀ mC l ι E I cP L₁ n₁ hpsi
  obtain ⟨b₁, hb1, hcP, hL₁⟩ := hx1
  have hx2 := hCon L n₀ mC l ι E I b₁ n₁ r s sc hb1 hs hsc
  obtain ⟨b, rfl, hbs, hbsc, hb⟩ := hx2
  have hx3 := hMod L n₀ mC l ι E I r b hb
  obtain ⟨Aμ, Vμ, hM⟩ := hx3
  have hx4 := hBox L n₀ mC l ι E I
  obtain ⟨JA, hJA⟩ := hx4
  have hx5 := hGal L n₀ mC l ι E I b.U b.kS hb1.free
  obtain ⟨g, hg1, hg2, hg3⟩ := hx5
  have hx6 := hPlc L n₀ mC l ι E I
  obtain ⟨hcx, hPl⟩ := hx6
  have hx7 := hPl r b j₀ hb hj
  obtain ⟨Pd, Cp, Gl, eV, hP⟩ := hx7
  have hun := hUnif L n₀ mC l ι E I r b j₀ Pd Cp Gl eV hb hj hP
  have hx8 := hDs L n₀ mC l ι E I
  obtain ⟨⟨θ', hθ⟩, hDs'⟩ := hx8
  have hx9 := hEll L n₀ mC l ι E I
  obtain ⟨dL, cc, σk, hσ1, hσ2, hE⟩ := hx9
  let g₀ : Bool → G := fun i => if i then gd else gs
  have hg₀ : ∀ i, (∀ σ : G, σ * g₀ i * σ⁻¹ ∈ Gal L ⊓ Gal I.K0) ∧
      ∀ k, 0 < k → k ≤ n₀ * mC → ‖(l : Ql l)‖ ^ (b.cP + 1) < ‖AutomorphyLiftingStatement.eps l (g₀ i) ^ (2 * k) - 1‖ := by
    intro i; rw [hcP]
    cases i
    · exact hgg gs (by simp)
    · exact hgg gd (by simp)
  have hx10 := hE b.toBLev n₁ g.Fn g₀ hb1 hg1.fn hg₀
  obtain ⟨Fn', hFn', hpr⟩ := hx10
  have hds := hDs' b.toBLev n₁ θ' dL cc hb1 (hcP ▸ hc₀) hθ
  have hx11 := hKA _ _ _ b.U b.𝔇 b.LocalBaseData.t0c 0 l Fact.out
  obtain ⟨𝒦, -, -, -, -, hK5⟩ := hx11
  have hx12 := hKA0 _ _ _ b.U b.𝔇 l Fact.out
  obtain ⟨𝒦₀, h01, h02, h03, h04⟩ := hx12
  have hden := NearbyCycles.BaseLevelsAuxiliary.den_of hW I b.toBLev n₁ hb1
  have hpr' : ∀ i n (bad : Finset ℕ), ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∉ bad ∧ (IsAuxiliaryPrime₂ l (n₀ * mC) b.cP L I.K0 ℓ ∧ ℓ ≠ l) ∧
      ∃ w : Fin dL → AdelicSymplecticBasics.Pl L, Function.Injective w ∧ (∀ v : AdelicSymplecticBasics.Pl L, (ℓ : 𝓞 L) ∈ v.asIdeal ↔ v ∈ Set.range w) ∧
      (∀ k, w (cc k) = UnitaryLift.cP (w k)) ∧ ∀ k, Ideal.absNorm (w k).asIdeal = ℓ ∧ (∃ a, (b.ix n a).1 = w k) ∧
        {γ | FrI (w k) γ ∧ γ ∈ {γ | ∃ h ∈ Gal (Fn' n), γ = σk k * (g₀ i * h) * (σk k)⁻¹}}.Infinite := by
    intro i n bad
    have hx := hpr i n (insert l bad)
    obtain ⟨ℓ, hp, hnb, hok, rest⟩ := hx
    exact ⟨ℓ, hp, fun h => hnb (Finset.mem_insert_of_mem h),
      ⟨hok, fun h => hnb (h ▸ Finset.mem_insert_self l bad)⟩, rest⟩
  have aut := NearbyCycles.AutomorphicDataHypotheses.aut_of hAut I r b n₁ Aμ Vμ JA θ' dL cc
    (fun i n k => {γ | ∃ h ∈ Gal (Fn' n), γ = σk k * (g₀ i * h) * (σk k)⁻¹}) 𝒦 𝒦₀ K₀ hb1 hb hM hJA hθ hds hpr'
    hK5 h04 hK₀ hKδ
  exact NearbyCycles.PatchingRecordConstruction.rec_of I r b.toBLev b.kA b.kS b.O' b.lO b.aO b.LM b.s b.ϖ' b.hL b.eb b.sc b.sA b.𝔇 b.W n₁ Aμ Vμ
    JA g j₀ Pd Cp Gl eV θ' dL cc σk g₀ gd gs Fn' 𝒦 𝒦₀ K₀ s cP sc L₁ hb1 hb hM hJA hg1 hg2 hg3 hcx hP hun hθ hσ1 hσ2
    rfl rfl (fun i σ => (hg₀ i).1 σ) hFn' h01 h02 h03 hden hε1 hεK hbs hbsc hcP hL₁ aut

end PatchingBaseLevels
end ChangeOfWeight
end
end
section
namespace ChangeOfWeight.PatchingBaseLevels
theorem baseEx_from (h1 : NormFunctor.C.TLevEx) (h2 : Classicality.T.AuxiliaryLevelDataExists) (h3 : Classicality.T.PackageOfSlowGrowth) (h4 : Classicality.T.CEx) (h5 : Classicality.T.PackageExists)
    (h6 : ReciprocityAssembly.A.ConcretePatchedFunctorExists) (h7 : Classicality.T.LocExA) (h8 : T.LocBEx) (h9 : T.LocPEx) (h10 : AllPowerSeriesCompleteLocal) (h11 : T.StdEx)
    (g1 : FramedDeformation.GlobalPatchedRing.ExistsPatchedRing) (g2 : FramedDeformation.GlobalPatchedRing.PatchedRingGeneration) (g3 : FramedDeformation.GlobalPatchedRing.PatchedRingTangent) (g4 : FramedDeformation.T.PoitouTateModPrimePow) (g5 : T.PatchedRingFactorsThroughLevels) (p1 : T.PlaceDataExists) (p2 : T.PlaceLocalFieldTheory)
    (p3 : T.PlaceUniformiserConjugates) (e1 : T.EllEx) (e2 : T.TransOf) (e3 : WeilDeligneTheory.Cheb) (a1 : T.AutDatEx2) (a2 : T.AnchoredFiniteSlopeDeltaFunctor) (a3 : T.AnchoredPlainDeltaFunctor)
    (a4 : GaloisSetting.WDenOf) : T.BaseEx :=
  baseEx_of (exLev_of h1 h2 h3 h4 h5) (exCon_of' h6 h7 h8 h9 h10 localDegreesSmall_holds) (exMod_of h11) exBox_of
    (exGal_of g1 g2 g3 g4 g5) (existsPlaces_of p1 p2) existsDegreeShift_holds (exEll_of e1 e2 e3) (exUnif_of p3 p2) a1 a2 a3 a4
end ChangeOfWeight.PatchingBaseLevels
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions LocalLiftingRing PolarisedDeformation Classicality NumberField
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)

noncomputable section
namespace ChangeOfWeight
namespace T
namespace FrobeniusInertiaNorm

lemma frob_smul_mem {k : Fld} {P : Ideal Zb} (hP : P.IsMaximal) {φ : G} (hφ : IsFrob k P φ) {y : Zb}
    (hy : y ∈ P) : φ • y ∈ P := by
  set q := Nat.card (𝓞 k ⧸ P.under (𝓞 k)) with hq
  by_cases h0 : q = 0
  · exfalso
    have := hφ.2 0
    rw [← hq, h0, smul_zero, pow_zero, zero_sub, neg_mem_iff] at this
    exact hP.ne_top ((Ideal.eq_top_iff_one _).2 this)
  · have h1 : y ^ q ∈ P := Ideal.pow_mem_of_mem P hy q (Nat.pos_of_ne_zero h0)
    have := P.add_mem (hφ.2 y) h1
    rwa [sub_add_cancel] at this

lemma frob_mul {k : Fld} {P : Ideal Zb} (hP : P.IsMaximal) {φ ι : G} (hφ : IsFrob k P φ)
    (hι : ι ∈ Ine P) (hk : ι ∈ Gal k) : IsFrob k P (φ * ι) := by
  refine ⟨mul_mem hφ.1 hk, fun x => ?_⟩
  have h1 : φ • (ι • x - x) ∈ P := frob_smul_mem hP hφ (mem_Ine.1 hι x)
  have := P.add_mem h1 (hφ.2 x)
  rw [smul_sub] at this
  rw [mul_smul]
  convert this using 1
  abel

lemma frob_div {P : Ideal Zb} (hP : P.IsMaximal) {φ φ' : G} (hφ : IsFrob ⊥ P φ) (hφ' : IsFrob ⊥ P φ') :
    φ⁻¹ * φ' ∈ Ine P := by
  have := nf ⊥
  haveI := hP
  have hd : φ⁻¹ ∈ Dec P := inv_mem (frob_Dec hφ)
  refine mem_Ine.2 fun x => ?_
  have h1 := P.sub_mem (hφ'.2 x) (hφ.2 x)
  have h2 : φ⁻¹ • (φ' • x - φ • x) ∈ P := (smul_mem_iff_of_Dec hd _).2 (by
    convert h1 using 1; abel)
  rw [smul_sub, ← mul_smul, ← mul_smul, inv_mul_cancel, one_smul] at h2
  exact h2

lemma frob_gal {N : Fld} {P : Ideal Zb} (hP : P.IsMaximal) (hI : Ine P ≤ Gal N) {φ φ' : G}
    (hφ : IsFrob ⊥ P φ) (hφ' : IsFrob ⊥ P φ') (hN : φ ∈ Gal N) : φ' ∈ Gal N := by
  have := mul_mem hN (hI (frob_div hP hφ hφ'))
  rwa [mul_inv_cancel_left] at this

lemma inertia_infinite {ℓ : ℕ} (hℓ : ℓ.Prime) {P : Ideal Zb} (hP : P.IsMaximal) (h : (ℓ : Zb) ∈ P) :
    (Ine P : Set G).Infinite := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  intro hfin
  set m := (Ine P : Set G).ncard with hm
  haveI : NeZero (ℓ ^ (m + 1)) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  have hsub : (Set.univ : Set (ZMod (ℓ ^ (m + 1)))ˣ) ⊆
      (fun g => ClassFieldsTheory.R.ep (ℓ ^ (m + 1)) g) '' (Ine P : Set G) := fun t _ => by
    obtain ⟨g, hg, e⟩ := EllipticTateModule.InertiaCyclotomicReciprocity.exists_mem_Ine_ep_eq (m + 1) hP h t
    exact ⟨g, hg, e⟩
  have hc : Nat.card (ZMod (ℓ ^ (m + 1)))ˣ ≤ m := by
    calc Nat.card (ZMod (ℓ ^ (m + 1)))ˣ = (Set.univ : Set (ZMod (ℓ ^ (m + 1)))ˣ).ncard :=
          (Set.ncard_univ _).symm
      _ ≤ ((fun g => ClassFieldsTheory.R.ep (ℓ ^ (m + 1)) g) '' (Ine P : Set G)).ncard :=
          Set.ncard_le_ncard hsub (hfin.image _)
      _ ≤ m := Set.ncard_image_le hfin
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hℓ (Nat.succ_pos m),
    Nat.succ_sub_one] at hc
  have h1 : m < ℓ ^ m := Nat.lt_pow_self hℓ.one_lt
  have h2 : 1 ≤ ℓ - 1 := by have := hℓ.two_le; omega
  have h3 : ℓ ^ m ≤ ℓ ^ m * (ℓ - 1) := Nat.le_mul_of_pos_right _ h2
  omega

lemma norm_eq {L : Fld} [NumberField L] {w : Pl L} {Q : Ideal Zb} (hw : TameTaylorWilesSystems.Ov w Q) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hQ : (ℓ : Zb) ∈ Q) {ψ : G} (hψ : ψ ∈ Gal L) (hf : IsFrob ⊥ Q ψ) :
    Ideal.absNorm w.asIdeal = ℓ := by
  have hc := card_bot hℓ hw.1 hQ
  have key : ∀ a : 𝓞 L, a ^ ℓ - a ∈ w.asIdeal := fun a => by
    have := hf.2 (algebraMap (𝓞 L) Zb a)
    rw [hc, smul_alg hψ] at this
    rw [← hw.2, Ideal.under, Ideal.mem_comap, map_sub, map_pow, ← neg_mem_iff, neg_sub]
    exact this
  have hℓw : ((ℓ : 𝓞 L)) ∈ w.asIdeal := by
    rw [← hw.2, Ideal.under, Ideal.mem_comap, map_natCast]; exact hQ
  letI : Field (𝓞 L ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  haveI : Finite (𝓞 L ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  letI : Fintype (𝓞 L ⧸ w.asIdeal) := Fintype.ofFinite _
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  apply le_antisymm
  · have hr : (Finset.univ : Finset (𝓞 L ⧸ w.asIdeal)).val ⊆
        (Polynomial.X ^ ℓ - Polynomial.X : Polynomial (𝓞 L ⧸ w.asIdeal)).roots := fun b _ => by
      rw [Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ hℓ.one_lt)]
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      rw [← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact key a
    have := Polynomial.card_le_degree_of_subset_roots hr
    rwa [FiniteField.X_pow_card_sub_X_natDegree_eq _ hℓ.one_lt, Finset.card_univ] at this
  · haveI : CharP (𝓞 L ⧸ w.asIdeal) ℓ := (CharP.charP_iff_prime_eq_zero hℓ).2 (by
      rw [← map_natCast (Ideal.Quotient.mk w.asIdeal), Ideal.Quotient.eq_zero_iff_mem]; exact hℓw)
    haveI : Fact ℓ.Prime := ⟨hℓ⟩
    have hi := (ZMod.castHom (dvd_refl ℓ) (𝓞 L ⧸ w.asIdeal)).injective
    haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
    have := Fintype.card_le_of_injective _ hi
    rwa [ZMod.card] at this

end FrobeniusInertiaNorm
end T
end ChangeOfWeight
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions LocalLiftingRing PolarisedDeformation Classicality NumberField
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)

noncomputable section
namespace ChangeOfWeight
namespace T
namespace PrimesOverCosets
open FrobeniusInertiaNorm

lemma exists_place_under₄ (L : Fld) [NumberField L] {Q : Ideal Zb} (hQ : Q.IsMaximal) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (h : (ℓ : Zb) ∈ Q) : ∃ w : Pl L, TameTaylorWilesSystems.Ov w Q := by
  haveI := hQ.isPrime
  have hm : (ℓ : 𝓞 L) ∈ Q.under (𝓞 L) := by
    rw [Ideal.under, Ideal.mem_comap, map_natCast]; exact h
  refine ⟨⟨Q.under (𝓞 L), inferInstance, fun hb => ?_⟩, hQ, rfl⟩
  rw [hb, Ideal.mem_bot] at hm
  exact hℓ.ne_zero (by exact_mod_cast hm)

lemma place_under_unique₂ {L : Fld} {w w' : Pl L} {Q : Ideal Zb} (h : TameTaylorWilesSystems.Ov w Q) (h' : TameTaylorWilesSystems.Ov w' Q) : w = w' :=
  IsDedekindDomain.HeightOneSpectrum.ext (h.2.symm.trans h'.2)

lemma nat_mem_smul {P : Ideal Zb} {ℓ : ℕ} (h : (ℓ : Zb) ∈ P) (g : G) : (ℓ : Zb) ∈ g • P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  convert h using 1
  exact map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) ℓ

lemma cos {N : Fld} (hN : GalOver ⊥ N) {P : Ideal Zb} (hP : P.IsMaximal) (hI : Ine P ≤ Gal N)
    {g φ φ' : G} (hφ : IsFrob ⊥ P φ) (hg : φ⁻¹ * g⁻¹ ∈ Gal N) (hφ' : IsFrob ⊥ P φ') :
    ∃ h ∈ Gal N, φ'⁻¹ = g * h := by
  have hι := hI (frob_div hP hφ hφ')
  have ha : (φ⁻¹ * φ')⁻¹ * (φ⁻¹ * g⁻¹) ∈ Gal N := mul_mem (inv_mem hι) hg
  refine ⟨g⁻¹ * ((φ⁻¹ * φ')⁻¹ * (φ⁻¹ * g⁻¹)) * g⁻¹⁻¹, hN.2 _ (Gal_bot _) _ ha, ?_⟩
  group

theorem main : EllEx := by
  intro L _ _ dL cc EllOk Ig g₀ F σ Iset bad₀ Nr hC hg hF hNr htr hEll hIset i n bad
  obtain ⟨hFd, hFG, hLF⟩ := hF n
  have hGL : Gal (F n) ≤ Gal L := Gal_anti hLF
  obtain ⟨P, hP, hB, hI, φ, hφ, hφg⟩ := WeilDeligneTheory.chebotarev hC ⊥ (F n) hFd hFG (g₀ i)⁻¹ (Gal_bot _)
    ((bad ∪ bad₀ n).filter Nat.Prime) (fun p hp => (Finset.mem_filter.1 hp).2)
  haveI := hP
  obtain ⟨ℓ, hℓ, hℓP⟩ := exists_prime_under P
  have hnot : ℓ ∉ bad ∪ bad₀ n := fun h => hB ℓ (Finset.mem_filter.2 ⟨h, hℓ⟩) hℓP
  have hIF : Ine P ≤ Gal (F n) := fun g hg => hI ⟨hg, Gal_bot g⟩
  have hcos : ∀ φ', IsFrob ⊥ P φ' → ∃ h ∈ Gal (F n), φ'⁻¹ = g₀ i * h :=
    fun φ' h' => cos hFG hP hIF hφ hφg h'
  have hok : EllOk ℓ := hEll i n ℓ P hℓ hP hℓP hcos
  have hconj : ∀ φ' (τ : G), IsFrob ⊥ P φ' → τ * φ' * τ⁻¹ ∈ Gal L := fun φ' τ h' => by
    obtain ⟨h, hh, e⟩ := hcos φ' h'
    have h1 : τ * h * τ⁻¹ ∈ Gal L := hGL (hFG.2 τ (Gal_bot τ) h hh)
    have h2 := inv_mem (mul_mem (hg i τ) h1)
    have e' : φ' = (g₀ i * h)⁻¹ := by rw [← e, inv_inv]
    have : τ * φ' * τ⁻¹ = (τ * g₀ i * τ⁻¹ * (τ * h * τ⁻¹))⁻¹ := by rw [e']; group
    rw [this]; exact h2
  obtain ⟨ha, hb, hc, hd⟩ := htr ℓ P hℓ hP hℓP hconj
  have hmax : ∀ k, (σ k • P).IsMaximal := fun k => WeilDeligneTheory.smul_max hP _
  have hmem : ∀ k, (ℓ : Zb) ∈ σ k • P := fun k => nat_mem_smul hℓP _
  choose w hw using fun k => exists_place_under₄ L (hmax k) hℓ (hmem k)
  refine ⟨ℓ, hℓ, fun h => hnot (Finset.mem_union_left _ h), hok, w, ?_, ?_, ?_, fun k => ⟨?_, ?_, ?_⟩⟩
  · intro k k' e
    have h1 : TameTaylorWilesSystems.Ov (w k') (σ k • P) := e ▸ hw k
    exact hb k k' (w k') h1 (hw k')
  · intro v
    rw [ha v]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, place_under_unique₂ (hw k) hk⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, hw k⟩
  · intro k; exact place_under_unique₂ (hw (cc k)) (hc k (w k) (hw k))
  · exact norm_eq (hw k) hℓ (hmem k) (hd k φ hφ).1 (WeilDeligneTheory.IsFrob.conj hφ (Gal_bot _))
  · exact hIset n ℓ (w k) hok (fun h => hnot (Finset.mem_union_right _ h)) ((ha (w k)).2 ⟨k, hw k⟩)
  · rw [hNr]
    haveI : Infinite (Ine P) := (inertia_infinite hℓ hP hℓP).to_subtype
    refine Set.infinite_of_injective_forall_mem
      (f := fun ι : Ine P => σ k * (φ * (ι : G))⁻¹ * (σ k)⁻¹) ?_ ?_
    · intro a b e
      simp only [mul_left_inj, mul_right_inj, inv_inj] at e
      exact Subtype.ext e
    · intro ι
      have hf := frob_mul hP hφ ι.2 (Gal_bot _)
      obtain ⟨h, hh, e⟩ := hcos _ hf
      have e2 : (σ k * (φ * (ι : G))⁻¹ * (σ k)⁻¹)⁻¹ = σ k * (φ * (ι : G)) * (σ k)⁻¹ := by group
      refine ⟨⟨σ k • P, hw k, ?_⟩, h, hh, ?_⟩
      · rw [e2]; exact hd k _ hf
      · rw [e]

end PrimesOverCosets
end T
end ChangeOfWeight
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions LocalLiftingRing PolarisedDeformation Classicality NumberField
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)

noncomputable section
namespace ChangeOfWeight
namespace T
namespace ConjugateDecompositionGroup
open FrobeniusInertiaNorm PrimesOverCosets

lemma complexConjugation_inv {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) : c⁻¹ = c := by
  have h : c * c = 1 := by
    obtain ⟨f, hf⟩ := hc
    ext z
    apply f.injective
    rw [AlgEquiv.mul_apply, hf, hf, Complex.conj_conj]
    rfl
  exact inv_eq_of_mul_eq_one_right h

lemma under_complexConjugation_smul {L : Fld} [NumberField L] [IsCMField L] {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) {P : Ideal Zb}
    {w : Pl L} (e : P.under (𝓞 L) = w.asIdeal) : (c⁻¹ • P).under (𝓞 L) = (conjPlace L w).asIdeal := by
  ext a
  change algebraMap _ Zb a ∈ c⁻¹ • P ↔ IsCMField.ringOfIntegersComplexConj _ a ∈ w.asIdeal
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, ← e]
  change _ ↔ algebraMap _ Zb _ ∈ P
  refine iff_of_eq (congrArg (· ∈ P) (RingOfIntegers.ext ?_))
  exact (AutomorphicRepresentationsGL.La.cc_eq (k := L) hc (a : L)).symm

variable {L : Fld} {P : Ideal Zb}

lemma inertia_smul_le_of_frobenius_conj_mem (hP : P.IsMaximal) (hfr : ∀ φ (τ : G), IsFrob ⊥ P φ → τ * φ * τ⁻¹ ∈ Gal L) (τ : G) :
    Ine (τ • P) ≤ Gal L := fun ι hι => by
  have := nf ⊥
  haveI := hP
  obtain ⟨φ, hφ⟩ := exists_frob ⊥ P
  have h1 := frob_mul hP hφ (mem_Ine_smul.1 hι) (Gal_bot _)
  have h2 := mul_mem (inv_mem (hfr φ τ hφ)) (hfr _ τ h1)
  have e : (τ * φ * τ⁻¹)⁻¹ * (τ * (φ * (τ⁻¹ * ι * τ)) * τ⁻¹) = ι := by group
  rwa [e] at h2

lemma dec_conj [NumberField L] (hP : P.IsMaximal) (hfr : ∀ φ (τ : G), IsFrob ⊥ P φ → τ * φ * τ⁻¹ ∈ Gal L) (τ : G) :
    Dec (τ • P) ≤ Gal L := by
  have := nf ⊥
  haveI := hP
  obtain ⟨φ, hφ⟩ := exists_frob ⊥ P
  exact dec_le inferInstance (WeilDeligneTheory.smul_max hP τ) (inertia_smul_le_of_frobenius_conj_mem hP hfr τ) (WeilDeligneTheory.IsFrob.conj hφ (Gal_bot τ))
    (hfr φ τ hφ)

theorem main : TransOf := by
  intro L _ _ dL cc σ cx hcx huniq hcc ℓ P hℓ hP hℓP hfr
  have hmax : ∀ k, (σ k • P).IsMaximal := fun k => WeilDeligneTheory.smul_max hP _
  have hmem : ∀ k, (ℓ : Zb) ∈ σ k • P := fun k => nat_mem_smul hℓP _
  refine ⟨fun w => ⟨fun hw => ?_, fun ⟨k, hk⟩ => ?_⟩, fun k k' w h1 h2 => ?_, fun k w hw => ?_,
    fun k φ hφ => ?_⟩
  · obtain ⟨Q, hQ, ho⟩ := WeilDeligneTheory.exists_over L w
    have hℓQ : (ℓ : Zb) ∈ Q := by
      rw [← ho, Ideal.under, Ideal.mem_comap, map_natCast] at hw; exact hw
    obtain ⟨g, e⟩ := same_bot hℓ hP hQ hℓP hℓQ
    obtain ⟨k, hk, -⟩ := huniq g
    refine ⟨k, hmax k, Eq.trans (Same.under (P' := Q) ⟨g * (σ k)⁻¹, hk, ?_⟩) ho⟩
    rw [e, smul_smul, inv_mul_cancel_right]
  · rw [← hk.2, Ideal.under, Ideal.mem_comap, map_natCast]; exact hmem k
  · haveI := h1.1.isPrime
    haveI := h2.1.isPrime
    obtain ⟨g, hg, e⟩ := trans_primes L (σ k • P) (σ k' • P) (h1.2.trans h2.2.symm)
    have hx : g⁻¹ * σ k' * (σ k)⁻¹ ∈ Dec (σ k • P) := by
      rw [mem_Dec]
      simp only [mul_smul, inv_smul_smul]
      rw [e, inv_smul_smul]
    have h3 : σ k' * (σ k)⁻¹ ∈ Gal L := by
      have := mul_mem hg (dec_conj hP hfr (σ k) hx)
      rwa [show g * (g⁻¹ * σ k' * (σ k)⁻¹) = σ k' * (σ k)⁻¹ by group] at this
    exact (huniq (σ k')).unique h3 (by rw [mul_inv_cancel]; exact one_mem _)
  · refine ⟨hmax (cc k), Eq.trans (Same.under (P := σ (cc k) • P) (P' := (cx * σ k) • P) ⟨cx * σ k * (σ (cc k))⁻¹, hcc k, ?_⟩) ?_⟩
    · rw [smul_smul, inv_mul_cancel_right, mul_smul]
    · have := under_complexConjugation_smul hcx hw.2
      rwa [complexConjugation_inv hcx, smul_smul] at this
  · refine ⟨hfr φ (σ k) hφ, fun x => ?_⟩
    obtain ⟨w, hw⟩ := exists_place_under₄ L (hmax k) hℓ (hmem k)
    have hf := WeilDeligneTheory.IsFrob.conj hφ (Gal_bot (σ k))
    have hn := norm_eq hw hℓ (hmem k) (hfr φ (σ k) hφ) hf
    have hc : Nat.card (𝓞 L ⧸ (σ k • P).under (𝓞 L)) = ℓ := by
      rw [hw.2, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hn]
    have := hf.2 x
    rwa [card_bot hℓ (hmax k) (hmem k), ← hc] at this

end ConjugateDecompositionGroup
end T
end ChangeOfWeight
end
end
section

namespace ChangeOfWeight
namespace T

theorem ellEx_holds : EllEx := PrimesOverCosets.main

theorem transOf_holds : TransOf := ConjugateDecompositionGroup.main

end T
end ChangeOfWeight

end
section

namespace ChangeOfWeight
theorem CharpolyCoefficientIndex.asmTwo (sD : CharpolyCoefficientIndex.DlpEx) (sW : CharpolyCoefficientIndex.WtLat) (sH : CharpolyCoefficientIndex.KillingIwahoriToHyperspecial) (sI : CharpolyCoefficientIndex.KillingIwahoriToIwahori) (sT : CharpolyCoefficientIndex.TorsionPointAllOperators) (h1 : T.IwahoriHyperspecialComparison) :
    T.AutDatEx :=
  CharpolyCoefficientIndex.asmHolds CharpolyCoefficientIndex.frInfHolds CharpolyCoefficientIndex.cptOHolds CharpolyCoefficientIndex.powerSeriesGenerated_holds CharpolyCoefficientIndex.limZHolds sD sW sH sI sT h1 bigTwHolds
    (T.torHs_of IntegralDuality.dsLink (NormFunctor.C.torsionPoint_of_shift_of_norm (Classicality.vShiftM_holds Classicality.InducedCochainExactness.inducedCochainExact_holds) Classicality.normK_holds)) NormFunctor.C.galStepE_holds
    stdExtHolds stdLatHolds IntegralDuality.topFin_holds
theorem CharpolyCoefficientIndex.asmThree (sW : CharpolyCoefficientIndex.WtLat) (sH : CharpolyCoefficientIndex.KillingIwahoriToHyperspecial) (sI : CharpolyCoefficientIndex.KillingIwahoriToIwahori) (sT : CharpolyCoefficientIndex.TorsionPointAllOperators) : T.AutDatEx :=
  CharpolyCoefficientIndex.asmTwo CharpolyCoefficientIndex.dlpExHolds sW sH sI sT iwahori_hyperspecial_holds
theorem CharpolyCoefficientIndex.asmThreeB (sW : CharpolyCoefficientIndex.WtLat) (sH : CharpolyCoefficientIndex.KillingIwahoriToHyperspecial) (sI : CharpolyCoefficientIndex.KillingIwahoriToIwahori) (sT : CharpolyCoefficientIndex.TorsionPointAllOperators) : T.AutDatEx2 :=
  CharpolyCoefficientIndex.asmBHolds CharpolyCoefficientIndex.frInfHolds CharpolyCoefficientIndex.cptOHolds CharpolyCoefficientIndex.powerSeriesGenerated_holds CharpolyCoefficientIndex.limZHolds CharpolyCoefficientIndex.dlpExHolds sW sH sI sT iwahori_hyperspecial_holds bigTwHolds
    (T.torHs_of IntegralDuality.dsLink (NormFunctor.C.torsionPoint_of_shift_of_norm (Classicality.vShiftM_holds Classicality.InducedCochainExactness.inducedCochainExact_holds) Classicality.normK_holds)) NormFunctor.C.galStepE_holds
    stdExtHolds stdLatHolds IntegralDuality.topFin_holds
end ChangeOfWeight
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ prodGL localToAdelicGL)
open ReciprocityAssembly.A (hyperspecialSubgroup hyperspecialAtResidueCharLevel)

noncomputable section
namespace NearbyCycles
namespace TaylorWilesLevelFiniteness

section lev
variable {L : Fld} [NumberField L] {m : ℕ} (l : ℕ) (J : LvJ L m)

theorem levP_levH : levelAwayFromPrime l (hyperspecialAtResidueCharLevel l J) = levelAwayFromPrime l J := by
  unfold levelAwayFromPrime hyperspecialAtResidueCharLevel
  congr 1
  funext w
  by_cases h : w ∈ UnitaryTraceFormula.ovP L l <;> simp [h]

theorem generalLinearGlobalData_of_level₂ {q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ m (GLa L m)} {J' : LvJ L m}
    {ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool} (h : GeneralLinearGlobalData 𝒬 J ix) (hJ : J' = J ∨ J' = hyperspecialAtResidueCharLevel l J) : GeneralLinearGlobalData 𝒬 J' ix := by
  rcases hJ with rfl | rfl
  · exact h
  refine ⟨h.K.trans (levP_levH l J).symm, h.proj, h.emb, h.inj, fun n i => ?_, fun n i => ?_⟩
  · refine ⟨(h.off n i).1, ?_⟩
    simp only [hyperspecialAtResidueCharLevel, if_neg (h.off n i).1]
    exact (h.off n i).2
  · obtain ⟨h1, h2, h3⟩ := h.ops n i
    refine ⟨h1, ?_, h3⟩
    simp only [hyperspecialAtResidueCharLevel, if_neg h1]
    exact h2
end lev

section Y
variable {L : Fld} [NumberField L] [IsCMField L] {m : ℕ} {l : ℕ} [Fact l.Prime] {E : Cf l} {J : LvJ L m}
  {S : Finset (AdelicSymplecticBasics.Pl L)} {q n : ℕ} (Y : TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J) (sphericalHeckeMultiset m S)) {Q : FramedDeformation.TaylorWilesPrimes q}
  {Iw : Set (AdelicSymplecticBasics.Pl L)}

theorem taylorWilesPlace_not_mem_placesOver (hm : 0 < m) (hT : TwOf Y Q Iw) (i : Fin q) : Y.w i ∉ UnitaryTraceFormula.ovP L l := by
  intro hi
  have hu : localToAdelicGL (Y.w i) (UnitaryTraceFormula.tk (Y.w i) m m)⁻¹ ∈ levelAwayFromPrime l J := by
    change _ ∈ prodGL (fun w => if w ∈ UnitaryTraceFormula.ovP L l then ⊤ else J w)
    rw [IntegralDuality.ProjectionToPlacesOverL.mem_prod]
    intro w
    by_cases hw : w = Y.w i
    · rw [hw, if_pos hi]; exact Subgroup.mem_top _
    · rw [IntegralDuality.ProjectionToPlacesOverL.cmp_loc_ne hw]; exact one_mem _
  have h2 := (Subgroup.mem_pi _).1 (Y.D.pK _ hu) i trivial
  rw [hT.proj, IntegralDuality.ProjectionToPlacesOverL.cmp_loc] at h2
  have h3 : (UnitaryTraceFormula.tk (Y.w i) m m)⁻¹ ∈ SymplecticTransfer.IntegralGLSubgroup (Y.w i) (Fin m) := by rw [← TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃]; exact h2
  have h4 := (SymplecticTransfer.mem_integralGLSubgroup.1 h3).1 ⟨0, hm⟩ ⟨0, hm⟩
  simp [UnitaryTraceFormula.tk, SymplecticTransfer.tμ, SymplecticTransfer.dg] at h4
  rw [SymplecticTransfer.norm_unif, inv_inv] at h4
  exact absurd (SymplecticTransfer.one_lt_residueCard₇ (Y.w i)) (not_lt.2 h4)

theorem le_K (hm : 0 < m) (hT : TwOf Y Q Iw) :
    levelAwayFromPrime l (IntegralDuality.SphericalCentralCoset.jK J Y.w (l ^ n)) ≤ Y.D.lev (IwahoriPowerSubgroupPi Y.w m (l ^ n)) := by
  intro g hg
  change g ∈ prodGL _ at hg
  have hg' := IntegralDuality.ProjectionToPlacesOverL.mem_prod.1 hg
  refine Subgroup.mem_inf.2 ⟨?_, Subgroup.mem_comap.2 ((Subgroup.mem_pi _).2 fun i _ => ?_)⟩
  · change _ ∈ prodGL (fun w => if w ∈ UnitaryTraceFormula.ovP L l then ⊤ else J w)
    rw [IntegralDuality.ProjectionToPlacesOverL.mem_prod]
    intro u
    have := hg' u
    by_cases hu : u ∈ UnitaryTraceFormula.ovP L l
    · rw [if_pos hu]; exact Subgroup.mem_top _
    · rw [if_neg hu] at this ⊢; exact (Subgroup.mem_inf.1 this).1
  · rw [hT.proj]
    have := hg' (Y.w i)
    rw [if_neg (taylorWilesPlace_not_mem_placesOver Y hm hT i)] at this
    have h2 := (Subgroup.mem_inf.1 this).2
    rw [if_pos ⟨i, rfl⟩] at h2
    exact h2

theorem finAt_taylorWiles_level (hF : NormFunctor.TopFin) (hm : 0 < m) (ι : Ql l ≃+* ℂ) (hJ : IsHyperspecialOutsideLevel l J S) (fd : FiniteDimensional ℚ_[l] E)
    {d : ℕ} (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (hT : TwOf Y Q Iw) (D : ℕ)
    (hD : Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1 ≤ D) :
    FinAt E (arithmeticSubgroupEmbedding l J) W (Y.D.lev (IwahoriPowerSubgroupPi Y.w m (l ^ n))) D := by
  have h := hF L m l ι hm J S E d W _ hJ fd inf_le_left
    ⟨IntegralDuality.SphericalCentralCoset.jK J Y.w (l ^ n), IntegralDuality.SphericalCentralCoset.isLev_jK hJ.lev _ _, le_K Y hm hT⟩
  exact fun j => ⟨(h j).1, fun hj => (h j).2 (lt_of_le_of_lt hD hj)⟩
end Y

theorem sig_ex {l : ℕ} [Fact l.Prime] {E : Cf l} (fd : FiniteDimensional ℚ_[l] E) (hA q : ℕ) [IsLocalRing (PS E hA)]
    (η : Fin q → PS E hA) (hη : ∀ a, η a ∈ maximalIdeal (PS E hA)) :
    ∃ σ : PS E (q * 1) →ₐ[OE E] PS E hA, ∀ i, σ (etaVariable E i) = η i := by
  obtain ⟨f, hf⟩ := (FramedDeformation.GlobalPatchedRing.PowerSeriesUniversalProperty₃.mvPowerSeries_cnl_universal_property fd (Fin (q * 1)) (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin hA))).2
    (fun k => η (finProdFinEquiv.symm k).1) (fun k => hη _)
  refine ⟨f, fun i => ?_⟩
  have := hf (finProdFinEquiv (i, (0 : Fin 1)))
  simp only [Equiv.symm_apply_apply] at this
  exact this

end TaylorWilesLevelFiniteness
end NearbyCycles
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open ReciprocityAssembly.A (hyperspecialSubgroup hyperspecialAtResidueCharLevel)

noncomputable section
namespace NearbyCycles
namespace EsymmMap

theorem esymm_map₂ {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {m : ℕ} (t : Fin m → R) (k : ℕ) :
    f (NormFunctor.elementarySymmetricValue t k) = NormFunctor.elementarySymmetricValue (fun a => f (t a)) k := by
  unfold NormFunctor.elementarySymmetricValue
  simp [map_sum, map_prod]

end EsymmMap
end NearbyCycles

namespace ChangeOfWeight
namespace CharpolyCoefficientIndex

set_option maxHeartbeats 1600000 in
theorem torZHolds : TorsionPointAllOperators := by
  intro hBig hTor hTop _ l _ E L _ _ q U Λ 𝒬 J hA _ O' _ _ LB 𝔇 W J' K' T 𝒬b ixb ιb S ι Q Y ιx Iw d s N₁ Wm I V₂ b
    g 𝔍 z₀ fd hm hgood hJJ hgld hTwB hη hY hb hLat hKillsPatchedAnnihilator hz₀
  obtain ⟨Pkb, ρR, ρ, τ, τ', hop, ho, hδt, hval, hS1, hS2, hττ, ⟨Dt, hDt⟩, 𝔇b, φb, εb, hpat, hIb⟩ := hTwB
  have vinj : ∀ n (x y : 𝒬b.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n), InvariantRing.val _ _ x = InvariantRing.val _ _ y → x = y :=
    fun n x y h => Classicality.BaseChangeEigensystem.val_inj 𝒬b _ n h
  have hsW : ∀ n a, InvariantRing.val _ _ (W.Pk.𝒟.s n a) = 𝒬.o _ n a := fun n a => by
    rw [W.Pk.hD.hs, W.Pk.hE.s, W.Pk.hC.s]
  have hsb : ∀ n a, InvariantRing.val _ _ (Pkb.𝒟.s n a) = 𝒬b.o _ n a := fun n a => by
    rw [Pkb.hD.hs, Pkb.hE.s, Pkb.hC.s]
  have hρs : ∀ n a, ρ n (W.Pk.𝒟.s n a) = Pkb.𝒟.s n a := fun n a => vinj n _ _ (by
    rw [hval, hsW, ho, hsb])
  have : IsNoetherianRing (PS E hA) := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin hA)).noeth
  have : IsAdicComplete (maximalIdeal (PS E hA)) (PS E hA) := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin hA)).complete
  obtain ⟨eV, heV⟩ := hLat.2
  have : Module.Finite (PS E hA) (PS E hA ⧸ I) :=
    Module.Finite.of_surjective (Algebra.linearMap _ _) Ideal.Quotient.mk_surjective
  have hfin : Module.Finite (PS E hA) V₂.X := Module.Finite.equiv eV.symm
  have hF : ∀ k, V₂.F k = (𝔇b.I ^ k • ⊤ : Submodule (PS E hA) V₂.X) := fun k => by rw [hIb]; exact hLat.1 k
  have hAnn := (ChangeOfWeight.annihilator_condition_holds (PS E hA) T.P.Δ Unit U 𝔇b V₂ hfin hF hIb).1
  obtain ⟨z', hz'ker, hz'⟩ := hBig l (PS E hA) (GLq L Rank.r) (W.LA.G LB.m) T.P.Δ Unit (GLLines L Rank.r) U
    (fun n => 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) (fun n => 𝒬b.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) W.Pk.𝒟 Pkb.𝒟 ρ τ τ'
    T.P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (MulEquiv.refl _) T.𝔇 T.φ T.ε 𝔇b φb εb V₂ z₀ T.pat hpat hρs hS1 hS2 hττ hAnn hKillsPatchedAnnihilator
  have hzo : ∀ o : OE E, z' (fun n => 𝔇b.s n (algebraMap (OE E) (PS E hA) o)) = o := fun o => by
    have e : ∀ n, 𝔇b.s n (algebraMap (OE E) (PS E hA) o) =
        φb n (MvPolynomial.C (ρ n (W.Pk.𝒟.s n (algebraMap (OE E) (PS E hA) o)))) := fun n =>
      (hpat.s n _).trans (congrArg (fun x => φb n (MvPolynomial.C x)) (hρs n _).symm)
    have h2 := hz' (fun n => W.Pk.𝒟.s n (algebraMap (OE E) (PS E hA) o))
    rw [show (fun n => 𝔇b.s n (algebraMap (OE E) (PS E hA) o)) =
      fun n => φb n (MvPolynomial.C (ρ n (W.Pk.𝒟.s n (algebraMap (OE E) (PS E hA) o)))) from funext e]
    exact h2.trans (hz₀ o)
  obtain ⟨σ, hσ⟩ := NearbyCycles.TaylorWilesLevelFiniteness.sig_ex fd hA q W.η hη
  have hσC : ∀ o : OE E, σ (MvPowerSeries.C o) = algebraMap (OE E) (PS E hA) o := fun o => by
    rw [← σ.commutes o, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  let β : ∀ n, (Y n).PP →+* 𝒬b.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n := fun n =>
    eval₂Hom ((𝒬b.tW _ n).comp (MvPolynomial.C.comp ((Ideal.Quotient.mk _).comp σ.toRingHom)))
      (Sum.elim (fun a => 𝒬b.tW _ n (X (ιx n a)))
        fun v => Classical.choose (Classicality.BaseChangeEigensystem.isE_ex 𝒬b (maximalIdeal (PS E hA)) n v.1 (v.2.val + 1)))
  have hβC : ∀ n x, InvariantRing.val _ _ (β n (C x)) = 𝒬b.o _ n (σ x) := fun n x => by
    show InvariantRing.val _ _ (eval₂ _ _ (C x)) = _
    rw [eval₂_C]
    rfl
  have hβX : ∀ n a, InvariantRing.val _ _ (β n (X (Sum.inl a))) = 𝒬b.op _ n (ιx n a) := fun n a => by
    show InvariantRing.val _ _ (eval₂ _ _ (X (Sum.inl a))) = _
    rw [eval₂_X]
    rfl
  have hβE : ∀ n (v : Fin q × Fin Rank.r), 𝒬b.IsElementarySymmetricInvariant _ n v.1 (v.2.val + 1) (β n (X (Sum.inr v))) := fun n v => by
    show 𝒬b.IsElementarySymmetricInvariant _ n v.1 (v.2.val + 1) (eval₂ _ _ (X (Sum.inr v)))
    rw [eval₂_X]
    exact Classical.choose_spec (Classicality.BaseChangeEigensystem.isE_ex 𝒬b (maximalIdeal (PS E hA)) n v.1 (v.2.val + 1))
  have hSees : Pkb.ℰ.Sees V₂ := fun i => ⟨i, fun x hx v => by
    rw [Pkb.hE.I, Pkb.hC.I] at hx
    rw [hLat.1 i]
    exact Submodule.smul_mem_smul hx Submodule.mem_top⟩
  have hKil : ∀ j, max Dt (Fintype.card (AutomorphicRepresentationsGL.CP L) * Rank.r ^ 2 - 1) < j →
      ((Pkb.ℰ.tw T.P V₂).cy (Y := GLLines L Rank.r) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).KillsCohomology₂ U j 1 := fun j hj => by
    have h1 := hDt j (lt_of_le_of_lt (le_max_left _ _) hj) V₂ hSees
    intro i
    filter_upwards [h1 i] with n hn x
    simpa [cR] using hn x
  have hFK : ∀ n, FinAt E (arithmeticSubgroupEmbedding l J') Wm ((Y n).D.lev (IwahoriPowerSubgroupPi (Y n).w Rank.r (l ^ n)))
      (max Dt (Fintype.card (AutomorphicRepresentationsGL.CP L) * Rank.r ^ 2 - 1)) := fun n =>
    NearbyCycles.TaylorWilesLevelFiniteness.finAt_taylorWiles_level (Y n) hTop hm ι hgood fd Wm (hY n).1 _ (le_max_right _ _)
  have hT := hTor l E L Rank.r q d (max Dt (Fintype.card (AutomorphicRepresentationsGL.CP L) * Rank.r ^ 2 - 1)) hA s N₁ U Λ 𝒬b J' S ixb W.η
    Pkb (W.LA.G LB.m) W.j T.P 𝔇b φb εb Y Q Iw ιx Wm (PS E hA ⧸ I) V₂ eV b g 𝔍 σ β z' fd hm hgood
    (NearbyCycles.TaylorWilesLevelFiniteness.generalLinearGlobalData_of_level₂ l J hgld hJJ) T.generalLinearAtP₂ hpat hIb Ideal.Quotient.mk_surjective hLat.1 heV hKil hσ
    (fun n => by
      obtain ⟨htw, hw, hϖ, hu, hix, hkill⟩ := hY n
      exact ⟨htw, hw, hϖ, hu, hix, hβC n, hβX n, hβE n, hFK n, hkill⟩)
    hb hz'ker hzo
  refine ⟨z'.comp (RingHom.pi fun n => (((φb n).toRingHom.comp MvPolynomial.C).comp (β n)).comp (Pi.evalRingHom _ n)),
    fun n => ((β n).comp (RingHom.fst _ _)).eqLocus ((ρ n).comp (RingHom.snd _ _)), ?_, ?_, ?_, ?_, ?_, fun hne => hT hne⟩
  · intro f r hfr
    have e : (fun n => φb n (MvPolynomial.C (β n (f n)))) = fun n => φb n (MvPolynomial.C (ρ n (r n))) := funext fun n => by
      have h := hfr n
      change β n (f n) = ρ n (r n) at h
      rw [h]
    show z' (fun n => φb n (MvPolynomial.C (β n (f n)))) = z₀ r
    rw [e]
    exact hz' r
  · intro n o
    show β n (C (MvPowerSeries.C o)) = ρ n (W.Pk.𝒟.s n (algebraMap (OE E) (PS E hA) o))
    exact vinj n _ _ (by rw [hβC, hval, hsW, ho, hσC])
  · intro n i
    show β n (C (etaVariable E i)) = ρ n (W.Pk.𝒟.s n (W.η i))
    exact vinj n _ _ (by rw [hβC, hval, hsW, ho, hσ])
  · intro n y a h
    show β n (X (Sum.inl y)) = ρ n (𝒬.tW _ n (X a))
    refine vinj n _ _ ?_
    rw [hβX, hval]
    show _ = ρR n (𝒬.op _ n a)
    rw [hop, h]
  · intro n v x hx
    show β n (X (Sum.inr v)) = ρ n x
    refine vinj n _ _ ?_
    rw [hβE n v, hval, hx, NearbyCycles.EsymmMap.esymm_map₂]
    congr 1
    funext a
    exact ((hδt n (v.1, a)).2).symm

end CharpolyCoefficientIndex
end ChangeOfWeight
end
end
section

namespace ChangeOfWeight
theorem autDatExHolds : T.AutDatEx := CharpolyCoefficientIndex.asmThree CharpolyCoefficientIndex.wtLatHolds CharpolyCoefficientIndex.killingIwahoriToHyperspecial_holds ReciprocityAssembly.cohomologyAnnihilator_holds CharpolyCoefficientIndex.torZHolds
theorem autDatEx2Holds : T.AutDatEx2 := CharpolyCoefficientIndex.asmThreeB CharpolyCoefficientIndex.wtLatHolds CharpolyCoefficientIndex.killingIwahoriToHyperspecial_holds ReciprocityAssembly.cohomologyAnnihilator_holds CharpolyCoefficientIndex.torZHolds
end ChangeOfWeight
end
section
namespace ChangeOfWeight.PatchingBaseLevels
theorem baseEx_of_concretePatchedFunctorExists (h : ReciprocityAssembly.A.ConcretePatchedFunctorExists) : T.BaseEx :=
  baseEx_from NormFunctor.C.tLevExM UnitaryCusps.qglEx Classicality.T.packageOfSlowGrowth_holds Classicality.SiegelCochainTowers.cEx Classicality.SiegelCochainTowers.packageExists_holds h Classicality.locExA_thm locBExHolds locPExHolds
    (fun _ _ E n fd => ReciprocityAssembly.T.powerSeriesCompleteLocal_holds E n fd) stdExHolds (FramedDeformation.GlobalPatchedRing.existsPatchedRing_holds (FramedDeformation.GlobalPatchedRing.existsUniversalFramedLift_holds FramedDeformation.repr_holds)) FramedDeformation.GlobalPatchedRing.patchedRingGeneration_holds
    (FramedDeformation.GlobalPatchedRing.patchedRingTangent_of_derivationsEqSelmer_qTr (FramedDeformation.GlobalPatchedRing.derivationsEqSelmer_holds FramedDeformation.GreenbergWiles₄.qTr_holds) FramedDeformation.GreenbergWiles₄.qTr_holds) FramedDeformation.poitouTateModPrimePow_holds rawLvHolds RefinedLimit.closed.2.1 RefinedLimit.closed.1
    RefinedLimit.closed.2.2.1 T.ellEx_holds T.transOf_holds ClassFieldsTheory.chebotarev_holds₂ autDatEx2Holds anchoredFiniteSlopeDeltaFunctor_holds anchoredPlainDeltaFunctor_holds GaloisSetting.wDenOfHolds
end ChangeOfWeight.PatchingBaseLevels
end
