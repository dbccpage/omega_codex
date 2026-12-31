import Gln.Reciprocity.RegularWeight.Statements.EndStatements.LocalGlobalCompatibility
open scoped NumberField
open DworkFamily.St
namespace RegularReciprocity.St
def LocalGlobalFullOfKind (k : Kind) : Prop := ForAllLoc fun p _ _ F _ ι _ ρ rc v σ i s => (p : 𝓞 F) ∉ v.asIdeal → (∃ μ, RegGeom k F μ ρ) →
  IsWeilDeligneAwayFromP ι ρ i (rc _ _ σ) s
end RegularReciprocity.St
