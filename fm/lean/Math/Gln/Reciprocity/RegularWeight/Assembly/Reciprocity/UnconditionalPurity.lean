import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.UnconditionalStatements
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.MonodromyTheorem
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.RankTwoIdentities
namespace ReciprocityAssembly
open RegularReciprocity RegularReciprocity.St
theorem l4pureAll : ∀ k : Kind, FontaineMazurPureWeights k
  | .pcr => l4pureD.1
  | .pst => purity_deRham_and_potSemistable.2
  | .dR => purity_deRham_and_potSemistable.1
theorem r1b : (L1 ∧ FontaineMazurPotSemistableCases ∧ FontaineMazurDeRhamCases ∧ GaloisRepExistsConjUnramified ∧ GaloisRepExistsAlmostEverywhere ∧ FontaineMazurPureWeights .pcr ∧ FontaineMazurPureWeights .pst ∧ FontaineMazurPureWeights .dR ∧ FontaineMazurSymmetricMonodromy ∧ GaloisRepresentationCrystalline ∧ GaloisRepPotSemistable ∧
    GaloisRepresentationRankTwo .pst ∧ GaloisRepresentationRankTwo .dR ∧ GaloisRepresentationPolarised .pst ∧ GaloisRepresentationPolarised .dR ∧ LocalGlobalMonodromyZero ∧ LocalComponentsWellDefined ∧ GaloisRepresentationUnique ∧ StrongMultiplicityOneForAttached) ∧ PadicMonodromyTheorem ∧
    (∀ k, FontaineMazurTotallyRealSymmetric k) ∧ (∀ k, FontaineMazurPrimeRank k) ∧ ∀ k, FontaineMazurGL2TotallyReal k :=
  ⟨r1, ReciprocityAssembly₂.mono, fun k => ReciprocityAssembly₂.l4real (l4pureAll k), fun k => ReciprocityAssembly₂.l4prime (l4pureAll k),
    fun k => ReciprocityAssembly₂.l4two (ReciprocityAssembly₂.l4prime (l4pureAll k))⟩
end ReciprocityAssembly
