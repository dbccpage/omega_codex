import Gln.Functoriality.ClassesOfFields.Main
import Gln.ArtinConjecture.AllFields.EveryField.Statement

open NumberField
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace ReciprocityAllWeights

open CharactersWithLocalConditions (Fld)

theorem cls_of_head (h : ArtinAllFields.EF.Head) : ArtinSoluble.H.Cls fun _ => True := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun k K _ _ le _ _ => ArtinSoluble.H.mix le fun a ε r L _ => (h a ε r L k).2 K⟩
  all_goals intros; trivial

theorem exactInduction_of_head (h : ArtinAllFields.EF.Head) (k K : Fld) [NumberField k] [NumberField K] (le : k ≤ K) (π : AutomorphicRepresentationsGL.UC K) :
    ∃ S : TotallyRealAndCMFunctoriality.FormalIsobaricSum k, TotallyRealAndCMFunctoriality.Unitary S ∧ TotallyRealAndCMFunctoriality.IsInd le (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π) (TotallyRealAndCMFunctoriality.isobaricLocalParameters S) := by
  obtain ⟨S, unitary, finite, real, -⟩ := (cls_of_head h).class_conditions_hold.c1 k K le trivial trivial π
  exact ⟨S, unitary, finite, fun v => by first | exact real v | convert real v⟩

theorem forms_of_cls {𝒞 : Fld → Prop} (c : ArtinSoluble.H.Cls 𝒞) (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
    (a : AdmissibleClasses.P.Y.AdM 𝒞 K) (a' : AdmissibleClasses.P.Y.AdM 𝒞 K') : RamanujanSelberg.C1 K K' ∧ RamanujanSelberg.BaseChangeExists K K' := by
  have Y := c.cuspidalityCriterionFrame_holds
  letI := AdmissibleClasses.P.Y.cl 𝒞
  haveI := AdmissibleClasses.P.Y.number_field_class_frame_of_criterion_frame Y
  have H := ArtinSoluble.H.Cls.exactTransferInputs_holds
  obtain ⟨k, k', _, _, _, s, σ, hle, hi, hc, -⟩ := H.model₂ K K'
  obtain ⟨hA, hB⟩ := AdmissibleClasses.P.SO.InfinityTypeLifts.weakBaseChange_infinitesimal_and_satake_pow H.I H.Z H.ws H.syA H.qe H.cmp AdmissibleClasses.P.SO.twF AdmissibleClasses.P.SO.M.arthur_clozel_induction_baseChange AdmissibleClasses.P.SO.M.infinitesimal_character_cyclic_lifts_holds H.inftc ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds
    Y.mix hle (a k s) (a' k' σ)
  obtain ⟨t1, t6⟩ := H.automorphicTransferInputs_holds.t16 H.automorphicTransferInputs_holds.tr k k' K K' s σ hc
  have e := (H.automorphicTransferInputs_holds.e2 H.automorphicTransferInputs_holds.dn H.automorphicTransferInputs_holds.up H.automorphicTransferInputs_holds.isobaricSumRealization₂ H.automorphicTransferInputs_holds.rkl H.automorphicTransferInputs_holds.rks K).2.2.2.2.2 K'
  exact ⟨e.1 (t1 (SolubleTowers.SolubleClosureModels.r1 H.I H.wXa H.plD hle hi hA)), e.2 (t6 (SolubleTowers.SolubleClosureModels.r6 H.plD hle hi hB))⟩

theorem induction_baseChange_of_head (h : ArtinAllFields.EF.Head) (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] :
    RamanujanSelberg.C1 F K ∧ RamanujanSelberg.BaseChangeExists F K :=
  forms_of_cls (cls_of_head h) F K (fun _ _ _ => trivial) fun _ _ _ => trivial

theorem tensor_of_head (h : ArtinAllFields.EF.Head) (F : Type) [Field F] [NumberField F] : SolubleTowers.TensorProductWithTemperedFactor F :=
  ((cls_of_head h).forms F fun _ _ _ => trivial).2.1

end ReciprocityAllWeights
