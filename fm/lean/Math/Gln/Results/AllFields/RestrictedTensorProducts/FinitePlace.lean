import Gln.Results.AllFields.RestrictedTensorProducts.Steps
import Gln.Functoriality.Statements.PadicGroups.ParabolicInduction.SphericalLine
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.FlathDecomposition

theorem localFin : LocalFin := fun F _ _ n v σ => by
  have g := LocalCorrespondence.GenericIrreducibleCharacters.good σ
  refine ⟨⟨g.2.1, g.2.2⟩, fun f hf => ?_, fun y y' h h' h0 => ?_⟩
  · obtain ⟨c, e⟩ := (LocalHarmonicAnalysis.Jac.glD v _).schur g.1 g.2 f fun a => LinearMap.ext (hf a)
    exact ⟨c, fun y => LinearMap.congr_fun e y⟩
  · rw [(RamanujanSelberg.hkL F n v).1] at h h'
    exact InducedModule.SphericalLine₃.sph_line σ.rp g y y' h0 h h'

end MainClauses.ArithmeticGeometry.FlathDecomposition
