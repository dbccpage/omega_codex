import Gln.Reciprocity.AllWeights.AutomorphicForms.Transfers.ExactStatement
import Gln.Reciprocity.AllWeights.AutomorphicForms.Transfers.InductionBaseChangeTensor

open NumberField
set_option backward.isDefEq.respectTransparency false

theorem ReciprocityAllWeights.products_of_cls {𝒞 : CharactersWithLocalConditions.Fld → Prop} (c : ArtinSoluble.H.Cls 𝒞) (K : Type) [Field K] [NumberField K] (a : AdmissibleClasses.P.Y.AdM 𝒞 K) : RamanujanSelberg.C2 K := by
  let := AdmissibleClasses.P.Y.cl 𝒞
  have := AdmissibleClasses.P.Y.number_field_class_frame_of_criterion_frame c.cuspidalityCriterionFrame_holds
  have H := ArtinSoluble.H.Cls.exactTransferInputs_holds
  have e2 := H.automorphicTransferInputs_holds.e2 H.automorphicTransferInputs_holds.dn H.automorphicTransferInputs_holds.up H.automorphicTransferInputs_holds.isobaricSumRealization₂ H.automorphicTransferInputs_holds.rkl H.automorphicTransferInputs_holds.rks K
  obtain ⟨k, _, ⟨s⟩⟩ := AutomorphicRepComparison.models.1 K
  have t := H.automorphicTransferInputs_holds.transportAlongFieldIso₂ H.automorphicTransferInputs_holds.tr k K s
  exact e2.1 (t.1 (AdmissibleClasses.P.ExactLifts₂.LowRankTransfers.r2_fld H (AdmissibleClasses.P.Y.second_assembled_auxiliary_statement H c.cuspidalityCriterionFrame_holds) AdmissibleClasses.P.SO.M.infta (a k s) (c.cuspidalityCriterionFrame_holds.tensorSpherical k (a k s))))

theorem ReciprocityAllWeights.exact_of_head (h : ArtinAllFields.EF.Head) : GeneralLinearForms.Transfers.Exact := fun K _ _ =>
  ⟨ReciprocityAllWeights.products_of_cls (ReciprocityAllWeights.cls_of_head h) K fun _ _ _ => trivial, fun L _ _ _ => ReciprocityAllWeights.induction_baseChange_of_head h K L⟩
