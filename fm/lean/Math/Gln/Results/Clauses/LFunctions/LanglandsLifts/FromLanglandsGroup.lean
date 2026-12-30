import Gln.Results.Clauses.LFunctions.LanglandsLifts.Assembly
import Gln.Results.Clauses.LFunctions.LanglandsLifts.BrauerNesbittUnitary
import Gln.Results.Clauses.LFunctions.LanglandsLifts.ArchimedeanParameters
import Gln.Results.Clauses.LFunctions.LanglandsLifts.ArtinFactor
import Gln.Reciprocity.LocalLanglands.Compatibility.LocalGlobal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Lift
open LocalLanglandsTheory AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)

theorem grandRiemann_of (G : LanglandsGroup) (po : GrandRiemannWithPoles) : GrandRiemann := G.elim fun D h =>
  have r := localGlobal.2 D h
  glue ⟨compatibilityPrerequisites_holds, h, s_weil D, fun k => s_reps D k _, s_reps, fun k _ => lawsTranslation_holds compatibilityPrerequisites_holds D (s_weil D) k (h k _), s_circle, s_seg, s_bridge, s_chars, s_wt, s_factor⟩
    r.1 s_unitary r.2.2.functoriality s_inf s_artin r.2.2.rootNumber po

end MainClauses.ArithmeticGeometry.Lift
