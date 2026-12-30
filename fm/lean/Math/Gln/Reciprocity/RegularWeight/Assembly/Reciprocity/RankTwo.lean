import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.TotallyRealCharacters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.RankTwoGeometric
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.RegularAlgebraicForms
namespace RegularReciprocity.ReciprocityAssembly₂
open St
theorem galoisRep_rank_two {k : Kind} (l3 : GaloisRepExistsAlmostEverywhere) (g : NonPolarizableAndCovers.GeometricInRank k False 2) : GaloisRepresentationRankTwo k :=
  RankTwoGeometric.l3two basic hodge w0Laws w0Calc w0Skel (hPart k) l3 fun p _ F ι π w ρ a b c d e f u m =>
    let ⟨μ, h, _⟩ := g p F ι π w ρ a b c d (fun x => x.elim) e f u m
    ⟨μ, h⟩
end RegularReciprocity.ReciprocityAssembly₂
