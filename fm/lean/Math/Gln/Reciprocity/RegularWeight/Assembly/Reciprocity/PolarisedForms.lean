import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.TotallyRealCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Comparison.BergerTheorem
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.RankTwoGeometric
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.Statement
namespace RegularReciprocity.ReciprocityAssembly₂
open St
theorem galoisRep_polarised_potSemistable_and_deRham (g : NonPolarizableAndCovers.PolarisedFormDeRham True) : GaloisRepresentationPolarised .pst ∧ GaloisRepresentationPolarised .dR :=
  ⟨PolarisedGeometricWeights₂.l3pol basic w0Laws fun p _ F ι π w n ρ a b c d e f s u m =>
      let ⟨μ, x, y⟩ := g p F ι π w n ρ a b c d e f s u m
      ⟨μ, bergerUp berger p n F μ ρ (let ⟨i, _⟩ := a; i.to_finiteDimensional) x, y trivial⟩,
    PolarisedGeometricWeights₂.l3pol basic w0Laws fun p _ F ι π w n ρ a b c d e f s u m =>
      let ⟨μ, x, y⟩ := g p F ι π w n ρ a b c d e f s u m
      ⟨μ, x, y trivial⟩⟩
end RegularReciprocity.ReciprocityAssembly₂
