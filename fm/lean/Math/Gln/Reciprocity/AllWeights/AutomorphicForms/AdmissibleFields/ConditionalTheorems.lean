import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.UnramifiedCrystallinePlaces
import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.FieldHypothesesInstances
import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.GaloisRepresentationExistence
import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.HypothesisClasses
import Gln.Reciprocity.FontaineMazur.Automorphy.Weights.Main

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.Parameters

theorem ReciprocityAllWeights.AdmissibleFields₃.theoremOne_of (fields : ReciprocityAllWeights.AdmissibleFields₃.Fields) (transfers : ReciprocityAllWeights.AdmissibleFields₃.Transfers) (claim : ReciprocityAllWeights.AdmissibleFields₃.Claim) : ReciprocityAllWeights.AdmissibleFields₃.LanglandsReciprocityTotallyRealCM := by
  obtain ⟨_, c, _⟩ := ReciprocityAllWeights.AdmissibleFields₃.classes
  exact ⟨LocalCoefficients.recs c.supercuspidal, fun F _ h => (ReciprocityAllWeights.AdmissibleFields₃.At.ofRealOrCM fields transfers h).over
    (ReciprocityAllWeights.AdmissibleFields₃.existence_of_claim fields transfers claim F (fields.realOrCM F h)) GlobalDeRham.arithmeticRepresentationsAreDeRham FontaineMazurTheory.hodgeTateWeightsDescend⟩

theorem ReciprocityAllWeights.AdmissibleFields₃.theoremTwo_of (fields : ReciprocityAllWeights.AdmissibleFields₃.Fields) (transfers : ReciprocityAllWeights.AdmissibleFields₃.Transfers) (exact : ReciprocityAllWeights.AdmissibleFields₃.Exact) (claim : ReciprocityAllWeights.AdmissibleFields₃.Claim) :
    ReciprocityAllWeights.AdmissibleFields₃.LanglandsReciprocityAdmissibleFields := by
  obtain ⟨_, c, _⟩ := ReciprocityAllWeights.AdmissibleFields₃.classes
  exact ⟨LocalCoefficients.recs c.supercuspidal, fun F _ h => (ReciprocityAllWeights.AdmissibleFields₃.At.ofAdmissible fields transfers exact h).over
    (ReciprocityAllWeights.AdmissibleFields₃.existence_of_claim fields transfers claim F h) GlobalDeRham.arithmeticRepresentationsAreDeRham FontaineMazurTheory.hodgeTateWeightsDescend⟩
