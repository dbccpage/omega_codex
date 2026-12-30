import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.Assembly
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.CharacterNorm
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.FaithfulTensorCharacters
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.EquidistributedCharacters
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.CompactGroupLimit
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.ComponentGroupTransfer
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.ConjugacyClassBijection
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.ComponentConjugations
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.TensorConstituentsLevi
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.FrobeniusDensity
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.GenericGaloisGroup
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.ComponentPairs
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.GaloisFibreProduct
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.ArtinSummand
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.SumWithArtin
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.TensorConstituents
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.ComponentField
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.ImageClosureProjections
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.FactorThroughImage
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.ParameterExistence
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.FrobeniusEquidistribution
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.FiniteLevelClasses
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.Chebotarev
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.MeansOverPlaces
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.Moments
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.NormalisedTwist
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.AlgebraicSums
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.FrobeniusClasses
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.Main
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.GaloisMain
import Gln.Results.Clauses.LFunctions.Poles.Main
import Gln.Results.Clauses.LFunctions.Varieties.Main
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Main

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Name

theorem heads {D : LocalLanglandsTheory.Datum} (h : D.IsLanglands) (k : CharactersWithLocalConditions.Fld) [NumberField k] : In D k :=
  have N := GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers
  have T := Joint.s_twists cusp_form_definitions_comparison_holds galois_rep_definitions_comparison_holds N poles_main.2.2.2.1 Joint.s_means k
  have S := Joint.s_sums globalCorrespondence cusp_form_definitions_comparison_holds Joint.s_means (Joint.s_moments cusp_form_definitions_comparison_holds galois_rep_definitions_comparison_holds N) D h k
  ⟨h, globalCorrespondence.2.2 D h k, S, (Joint.s_algebraic cusp_form_definitions_comparison_holds galois_rep_definitions_comparison_holds N.1 SatoTateMaximalCompact.result.2.2.2.1 SatoTateMaximalCompact.result.2.2.2.2.2 Variety.result.2.2.2.1 D h k T S).1, T,
    Joint.s_classes globalCorrespondence D h k, isobaricReciprocity, SatoTateMaximalCompact.result.2.2.2.1⟩

theorem satoTateEquidistribution_holds : SatoTateEquidistribution := satoTateEquidistribution_of_dense_exists s_dense s_exists
theorem level : St_level := s_level (s_alike s_tw s_norm s_tensor) (s_parts s_flag) s_form s_factor satoTateEquidistribution_holds
theorem big : St_big := s_big s_generic s_dense s_near

theorem result : Result := ⟨globalCorrespondence, fun D h k _ =>
  have I := heads h k
  ⟨SatoTateMaximalCompact.GeometricRepresentations₃.nonempty_algEquiv _ _, I.sums, I.algebraic, fun n => ⟨fun ℓ _ σ R g => ⟨I.law k ℓ _ n R g, (s_exists k n ℓ σ R D I g).1⟩, fun ρ =>
    (s_field D k I n ρ).imp fun _ => Exists.imp fun _ F => ⟨F, fun ℓ _ σ R A B c _ g m u p M => (s_gal D k c).elim fun γ e =>
      agree s_generic s_dense s_near big s_artin (s_step s_generic s_near) (s_fibre s_generic) (s_sum s_generic) satoTateEquidistribution_holds level s_limit s_over s_classes (s_align s_tw)
        GeneralLinearForms.Unique.t_same I F e g ((s_exists k n ℓ σ R D I g).2 A B ρ c γ m u p e) M⟩⟩⟩⟩

end MainClauses.ArithmeticGeometry.Name
