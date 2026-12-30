import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.TraceDifference
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.TransportAtP
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.BlockWeights.ProductInductionLaws
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.WeightIndependence
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PotentiallyCrystalline.BlockSums
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.BlockWeights
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.Compositum
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.BlockSumField
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.LiftingTheorems
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.BoundedMatrixGroups
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.AlgebraicCharacters.LocalCharacters
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.SymmetricPowerStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.ConjugateSelfDuality
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.PrimeRepresentatives
import Gln.Reciprocity.RegularWeight.LinearAlgebra.JordanTypes.BlockKroneckerRanks
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.Existence
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.JordanTypes
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.CyclotomicSubfield
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.PlaneCubicPointCounts
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.SymmetricPowerTensor
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.BlockWeights.BlockSums
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Polytope.UnitMoves
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.SymmetricPairing
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Filtrations
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace WeightChoice
namespace LastTowerStatements
namespace CharactersOverLastTower
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData InducedTensorStatements₂

theorem max_of (g : G) (P : Ideal Zb) (h : P.IsMaximal) : (g • P).IsMaximal := by
  have := h
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_equiv _

theorem nat_mem (g : G) (P : Ideal Zb) (q : ℕ) : (q : Zb) ∈ g • P ↔ (q : Zb) ∈ P := by
  have e : g⁻¹ • (q : Zb) = q := map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) q
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, e]

theorem exists_cusp_character_over_extension {p : ℕ} [Fact p.Prime] (bcx : BcX) (sphericalLocalCompatibility₃ : SphericalLocalCompatibility₂) (hC : AlgebraicCharacterPure) {ι : Ql p ≃+* ℂ}
    {K K' N : Fld} [NumberField K] [NumberField K']
    {e : ℤ} {a : (Qb →+* Ql p) → ℤ} {θ : G → (Ol p)ˣ} {χ : Cusp K (Fin 1)} (hK : Fd K) (hK' : Fd K')
    (tw : FieldTower₃ K K') (aut : Aut K ι e (fun j => {a j}) (c1 θ) χ) (pol : IsSymmetricallyPolarised K e (c1 θ))
    (pcr : IsPotCrystallineWithWeights K (fun j => {a j}) (c1 θ))
    (htw : ∀ (K' : Fld) [NumberField K'] (χ' : Cusp K' (Fin 1)), FieldTower₃ K K' → Aut K' ι e (fun j => {a j}) (c1 θ) χ' →
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc K' P ≤ Gal N → Sph χ' P ∧ PadicHodge.D.cris 1 p K' P (c1 θ))
    (hloc : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc K' P ≤ Gal N) :
    ∃ χ' : Cusp K' (Fin 1), SemistableCompatibility.CharacterDataTowerLift.TowerCharacterProperties ι K' e a θ χ' := by
  have le := SemistableCompatibility.CharacterDataTowerLift.le_of_tower₄ tw
  obtain ⟨χ', aut', -⟩ := bcx p 1 ι K K' e (fun j => {a j}) (c1 θ) χ one_pos hK hK' le aut
    (WeightFamilyOverP.irr_one _ _)
  refine ⟨χ', aut', WeightFamilyOverP.polS_mono le pol,
    CrystallineTensorStep.isPotCrystallineWithWeights_res hK.1.fd hK'.1.fd le aut.att.1 pcr, aut'.att.1,
    fun P hP hp => (htw K' χ' tw aut' P hP hp (hloc P hP hp)).1,
    fun P hP hp => (htw K' χ' tw aut' P hP hp (hloc P hP hp)).2,
    fun Q hQ hq => ⟨SemistableCompatibility.CharacterDataTowerLift.hasJordanType_one_of_character sphericalLocalCompatibility₃ hK' aut' Q hQ hq, (hC p ι K' e a θ hK').1 χ' aut' Q hQ hq⟩⟩

end CharactersOverLastTower
end LastTowerStatements
end WeightChoice
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace WeightChoice
namespace LastTowerStatements
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

theorem charactersOverTower_holds : CharactersOverTower := by
  intro hH p n _ ι K Y e μ r c T
  let _ := T.nM; let _ := T.nM'; have := c.nM₀; have := c.nM'
  obtain ⟨χ, h⟩ := CharactersOverLastTower.exists_cusp_character_over_extension hH.bcx hH.sphericalLocalCompatibility₃ hH.characterPure c.q.bf.fd T.fdM T.twM c.ch.aut c.ch.pol c.ch.pcr
    c.ch.twr T.locN
  obtain ⟨χ', h'⟩ := CharactersOverLastTower.exists_cusp_character_over_extension hH.bcx hH.sphericalLocalCompatibility₃ hH.characterPure c.q.fd' T.fd' T.twM' c.ch'.aut c.ch'.pol
    c.ch'.pcr c.ch'.twr T.locN'
  exact ⟨χ, χ', h.aut, h.pcr, h.pol, h.rep, fun P hP hp => h.off P hP hp,
    fun P hP hp g _ => h.sph _ (CharactersOverLastTower.max_of g P hP) ((CharactersOverLastTower.nat_mem g P p).2 hp), h'.aut, h'.sph, h'.pcr,
    h'.rep, h'.pol, TensorInducedUnramified.unramified_ae_of_attached₂ h'.aut.att, fun P hP hp => (h'.off P hP hp).1⟩

end LastTowerStatements
end WeightChoice
end DeRhamReciprocity.F

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace BlockClusterCondition
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData InducedTensorStatements₂ InducedCharacterWeights PotentiallyCrystallineClusters BlockClusterWeights TensorBlockClusters BlockPermutationConjugation

theorem blkCl_of (hc : BlockSumHasTwoWeightClusters) : BlkCl := by
  rintro p N D _ I _ H ρ e τ w S γ₁ γ₂ o hD bd bc ⟨i₀, hi₀⟩ ⟨i₁, hi₁⟩ lo hi
  have hN : N = D * Fintype.card I := by
    have := Fintype.card_congr e
    simp only [Fintype.card_fin, Fintype.card_prod] at this
    rw [this, mul_comm]
  subst hN
  let f := Fintype.equivFin I
  let π : Fin (D * Fintype.card I) ≃ Fin (D * Fintype.card I) :=
    e.trans (((Equiv.prodComm _ _).trans ((Equiv.refl _).prodCongr f)).trans finProdFinEquiv)
  have hπ : ∀ s, π s = finProdFinEquiv ((e s).2, f (e s).1) := fun s => rfl
  have hb : ∀ g ∈ H, (ρ g).val = (permMatrixUnit₂ p π).val * PadicHodge.blk (fun k => (τ (f.symm k) g).val) * (permMatrixUnit₂ p π)⁻¹.val := by
    intro g hg
    rw [permMatrixUnit_conj₂]
    ext s t
    rw [Matrix.submatrix_apply, hπ, hπ, blk_apply, bd g hg s t]
    simp
  have ms : ∀ k, k ∈ Finset.univ.filter (fun k => f.symm k ∈ S) ↔ f.symm k ∈ S := fun k => by simp
  exact hc p D (Fintype.card I) H ρ (permMatrixUnit₂ p π) (fun k => τ (f.symm k)) (fun γ k => w γ (f.symm k))
    (Finset.univ.filter fun k => f.symm k ∈ S) γ₁ γ₂ o hD hb (fun k => bc _)
    ⟨f i₀, (ms _).2 (by simpa using hi₀)⟩ ⟨f i₁, fun m => hi₁ (by simpa using (ms _).1 m)⟩
    (fun k hk k' hk' => lo _ ((ms k).1 hk) _ fun m => hk' ((ms k').2 m))
    (fun k hk k' hk' => hi _ ((ms k).1 hk) _ fun m => hk' ((ms k').2 m))

end BlockClusterCondition
end DeRhamReciprocity.F
end
end
section

noncomputable section
namespace DeRhamReciprocity.F
namespace ClusteredBlockTransfer
open PotentiallyCrystallineClusters BlockClusterWeights TensorBlockClusters

theorem inducedHasTwoClustersBlockWeights_of_blockSumHasTwoWeightClusters (hc : BlockSumHasTwoWeightClusters) : InducedHasTwoClustersBlockWeights :=
  twoClusters_of_blockClusters (BlockClusterCondition.blkCl_of hc) BlockHodgeTateWeights.inducedBlockDiagonalCrystalline_holds

end ClusteredBlockTransfer
end DeRhamReciprocity.F

namespace DeRhamReciprocity.F.PotentiallyCrystallineClusters

theorem inducedHasTwoClustersBlockWeights_holds : InducedHasTwoClustersBlockWeights := ClusteredBlockTransfer.inducedHasTwoClustersBlockWeights_of_blockSumHasTwoWeightClusters TensorBlockClusters.blockSumHasTwoWeightClusters_holds

end DeRhamReciprocity.F.PotentiallyCrystallineClusters

end
end
section

noncomputable section
namespace DeRhamReciprocity.F
namespace PotentiallyCrystallineClusters

theorem blockWeightProductLaw_holds : BlockWeightProductLaw := relation_of_twoClusters_hodgeTate inducedHasTwoClustersBlockWeights_holds tensorHasTwoClusters_holds LocalHodgeTateWeightsAtEmbedding.htX_holds

end PotentiallyCrystallineClusters
namespace CrystallineProductTransfer

theorem crystallineProductTransfer_xrzt_holds : BlockWeightStatement := blockWeights_of_hypothesis PotentiallyCrystallineClusters.blockWeightProductLaw_holds

end CrystallineProductTransfer
end DeRhamReciprocity.F

end
end
section

noncomputable section
namespace DeRhamReciprocity.F
namespace CrystallineProductTransfer

theorem weightClusterArgument_holds : FillerHypotheses.WeightClusterArgument := DeRhamReciprocity.F.TensorCrystallineAssembly.weightClusterArgument_of_xrzt crystallineProductTransfer_xrzt_holds

end CrystallineProductTransfer
end DeRhamReciprocity.F

end
end
section

namespace DeRhamReciprocity.F.LocalGlobalFieldsAssembly

theorem locY_holds : DeRhamReciprocity.F.LocY :=
  DeRhamReciprocity.F.localTransferImplication_holds DeRhamReciprocity.wIn DeRhamReciprocity.F.galoisNotionsComparison_holds DeRhamReciprocity.F.automorphicNotionsComparison_holds DeRhamReciprocity.gal0E

theorem filPre_of_yStep (hY : DeRhamReciprocity.F.RankTwoBlockExtension) : DeRhamReciprocity.F.FilPre :=
  DeRhamReciprocity.F.FirstFieldsSplitting.filPre_of hY DeRhamReciprocity.avoidFieldsAndWitnesses_holds DeRhamReciprocity.kFl locY_holds DeRhamReciprocity.F.FirstFieldsAndLabels.existsFirstFields_holds
    (DeRhamReciprocity.F.FirstFieldsAndLabels.existsPlaceLabels_holds (DeRhamReciprocity.F.PlaceLabelStatements.jordanTypesAtPlaces_holds DeRhamReciprocity.F.jTa_holds) DeRhamReciprocity.F.PlaceLabelStatements.placesOverRealSubfieldPlace_holds)
    DeRhamReciprocity.F.BlockMonodromySupport.blockMonodromyOfLocalGlobal_holds

end DeRhamReciprocity.F.LocalGlobalFieldsAssembly

end
section

namespace DeRhamReciprocity.F
open FillerHypotheses PotentiallyCrystallineWeights

theorem fil_of_end (h : FilEnd) : FIL := by
  intro p n _ ι K Y e μ r hn hK hmu hav hr hu hpc hreg hw hi hs
  obtain ⟨c, L, M, iL, iM, σ, θ, a, χ, W, ν, B, π, h1, h2, h3, h4, m, h6⟩ :=
    h p n ι K Y e μ r (IsSymmetricallyPolarised K e r) hn hK hmu hav hr hu hpc hreg hw hi hs id
  exact ⟨c, L, M, iL, iM, σ, θ, a, χ, W, ν, B, π, h1, h2, h3, h4,
    ⟨m.rep, m.unr, m.geo, m.geometricCondition, m.aut, m.pol, m.sph trivial, m.span, m.mon, m.rel⟩, h6⟩
theorem polP_closed : SymmetricPairingBlocksInduction := polarisedProduct_of_symPowerProperties symA_holds ProductAutomorphyPolarization.polSym_holds ProductAutomorphyPolarization.polInd_holds
theorem exactWeightsRankTwoBlock_closed (hR : BigAutomorphicHodgeTateRegular) : ExactWeightsRankTwoBlock :=
  exactWeightsRankTwoBlock_of hR crBox (twistedSymPowerProductAutomorphic_holds filCore_holds polP_closed symmetricPowerTensor_rep_exists symA_holds jd0 jointDensityByDimension_holds jointDensityConjugation_holds jTa_holds) hodgeTateWeightsTensorSymPower_holds
theorem hypT_of (hR : BigAutomorphicHodgeTateRegular) (hY : RankTwoBlockExtension) (hP : FilPre) (hz : HodgeTateWeightsZeroOne) (hc : EvenCyclotomicPowers) (hd : PotentiallyCrystallineDescent) : HypT :=
  ⟨hP, symmetricPowerTensor_rep_exists, polP_closed, tnL_holds,
    exactWeightsConstantAssembly_holds hY avoidFieldsAndWitnesses_holds locZ (exactWeightsRankTwoBlock_closed hR) bigIrr_holds hR crBox filCore_holds hz hc hd,
    fun p _ => ⟨PhiModuleTheory.P.crystalline_character_sums_potentially_connected p, PadicHodge.localPotDiagonalizable_of_EG p (BreuilKisin.eg p), relCl_holds (PadicHodge.local_admissibility_laws p)⟩, filCore_holds, hY, exists_cyclotomic_subfield_of_degree,
    ellipticCurveWithReduction_holds, w2I_closed, jd0, jointDensityByDimension_holds, frattini_avoidFieldKeepsJointImage_holds, avoidFieldsAndWitnesses_holds, inductionTransfer_holds, AutomorphicTransferProperties.trA.1, AutomorphicTransferProperties.trA.2.1, AutomorphicTransferProperties.trA.2.2.1, chrX, algebraicCharactersSplitOverP_holds,
    chPure, kFl, hR, crBox, locZ, jTa_holds, RegularReciprocity.irrFil RegularReciprocity.basic RegularReciprocity.hodge, galoisNotionsComparison_holds, potentiallyCrystallineLaws_holds⟩
theorem fil_of_parts (hw : ClusteredWeightChoice.WeightChoiceWithClusters) (hT : WeightChoice.LastTowerStatements.LastTowerExists) (hH : HypT) : FIL :=
  fil_of_end (filEnd_of hw (CyclicStepExtension.existsSplitExtensionIrreducible_holds CyclicStepExtension.fStep_holds)
    (WeightChoice.RepresentativeChangeAssembly.towerBaseChangeClustered_of' hT WeightChoice.LastTowerStatements.charactersOverTower_holds WeightChoice.LastTowerStatements.restrictionJordanTypesOverTower_holds
      WeightChoice.LastTowerStatements.blocksCrystallineOverTower_holds)
    InducedTensorStatements₂.jordanTypeTensorInduced_holds TensorCrystallineAssembly.inducedPotentiallyCrystalline_holds ProductCrystallineReduction.symProductPotCrystalline_holds ProductCrystallineReduction.inductionPotCrystalline_holds CrystallineProductTransfer.weightClusterArgument_holds hH)
end DeRhamReciprocity.F
end
section

namespace DeRhamReciprocity.F
open PotentiallyCrystallineWeights
theorem hypT_of_yStep (hR : BigAutomorphicHodgeTateRegular) (hY : RankTwoBlockExtension) : FillerHypotheses.HypT :=
  hypT_of hR hY (LocalGlobalFieldsAssembly.filPre_of_yStep hY) (hodgeTateWeightsZeroOne_holds jd0 chPure) (evenCyclotomicPowers_holds chPure attachedRepInput_holds PolarisedDeformation.K.ch) potentiallyCrystallineDescent_holds
theorem fil_of_leaves (hR : BigAutomorphicHodgeTateRegular) (hC : BlockFamilyStatements.TowerForCurveSplit) (hI : CurveTowerCMGalois.IwahoriUnipotentBigImage) (hw : ClusteredWeightChoice.WeightChoiceWithClusters) : FIL :=
  fil_of_parts hw WeightChoice.LastTowerStatements.lastTowerExists_holds (hypT_of_yStep hR (yStep_closed hC hI))
end DeRhamReciprocity.F
end
