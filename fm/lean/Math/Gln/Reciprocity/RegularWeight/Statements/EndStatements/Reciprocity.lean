import Gln.Reciprocity.RegularWeight.Statements.EndStatements.LocalGlobalCompatibility
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.RankTwo
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.PolarisedForms
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.PotentiallySemistable
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.CrystallineFrobenius
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.MonodromyCorollaries
open scoped NumberField
open DworkFamily.St NumberField
namespace RegularReciprocity.St
def OddCases (k : Kind) : Prop := ∀ (p n : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] (μ : (Qb →+* Ql p) → Multiset ℤ)
  (ρ : Rep p n), IsTotallyRealOrCM F → RegGeom k F μ ρ → Irr F ρ → PolAny F ρ →
  (Odd n ∨ (n = 2 ∧ IsTotallyReal F) ∨ Module.finrank ℚ F = 1 ∨ (IsCMField F ∧ Module.finrank ℚ F = 2)) → Pol F ρ
def Reciprocity : Prop :=
  (RegularGlobalReciprocity .dR ∧ RegularGlobalReciprocity .pst ∧ ReciprocityBijection .dR ∧ ReciprocityBijection .pst ∧ AutomorphyPotCrystalline ∧ PotCrystallineBijection) ∧
  ((∀ k, FontaineMazurIrreducible k) ∧ GaloisRepExistsConjUnramified ∧ GaloisRepExistsAlmostEverywhere ∧ GaloisRepresentationIrreducible ∧ GaloisRepresentationGeometric .pst ∧ GaloisRepresentationGeometric .dR ∧ GaloisRepresentationCrystalline ∧ GaloisRepresentationUnique ∧ StrongMultiplicityOneForAttached) ∧
  (∀ k, PureHodgeTateWeights k ∧ OddSign k ∧ OddTwo k ∧ OddCases k) ∧
  (CrystallineFrobeniusMatch ∧ CrystallineFrobeniusUnramifiedOverP ∧ LocalGlobalSemisimpleAtP ∧ LocalGlobalMonodromyZero ∧ LocalComponentsWellDefined) ∧
  (L1 ∧ FontaineMazurPotSemistableCases ∧ FontaineMazurDeRhamCases ∧ FontaineMazurSymmetricMonodromy ∧ (∀ k, FontaineMazurPureWeights k ∧ FontaineMazurTotallyRealSymmetric k ∧ FontaineMazurPrimeRank k ∧ FontaineMazurGL2TotallyReal k) ∧
    GaloisRepPotSemistable ∧ GaloisRepresentationRankTwo .pst ∧ GaloisRepresentationRankTwo .dR ∧ GaloisRepresentationPolarised .pst ∧ GaloisRepresentationPolarised .dR) ∧ PadicMonodromyTheorem
end RegularReciprocity.St
