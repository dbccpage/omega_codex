import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.Main
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.ParahoricLifting
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.StronglyIrreducible
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.PrincipalUnitRoots
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.ReciprocityFullCompatibility
section
namespace ReciprocityAssembly
theorem localGlobalFullAtP_holds : RegularReciprocity.St.LocalGlobalFullAtP := atP SemistableCompatibility.ParahoricLifting.potentialAutomorphyLifting_holds
end ReciprocityAssembly
end
section
namespace RegularReciprocity.Top
open RegularReciprocity.St
theorem reciprocityB : RegularReciprocity.St.ReciprocityCompatibleAtP :=
  ⟨reciprocity, ReciprocityAssembly.localGlobalFullAtP_holds,
    ReciprocityAssembly₂.bigExist_of (SemistableCompatibility.I.ellipticBlockGeneral_of_galM ReciprocityAssembly.galM_false) (NonPolarizableAndCovers.End.geometric_potSemistable_and_deRham (World.potentialAutomorphyAvoiding_pst (ReciprocityAssembly.potentialAutomorphy_deRham_of_weightChange ReciprocityAssembly.weight))).2, ReciprocityAssembly₂.notAllDeR⟩
theorem reciprocityC_of (h : EichlerShimuraIwahori.CharpolyFrobeniusIwahori) : RegularReciprocity.St.ReciprocityCompatibleEverywhere := ⟨reciprocityB, away ReciprocityAssembly.weight h⟩
end RegularReciprocity.Top
end
