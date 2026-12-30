import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.LocalGlobalAtP
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.LocalGlobalAwayFromP
namespace RegularReciprocity.Top
open RegularReciprocity.St
theorem reciprocityC : RegularReciprocity.St.ReciprocityCompatibleEverywhere :=
  ⟨reciprocityB, ReciprocityAssembly.r2c.1, ReciprocityAssembly.r2c.2.1, ReciprocityAssembly.r2c.2.2.1, ReciprocityAssembly.r2c.2.2.2.1⟩
end RegularReciprocity.Top
