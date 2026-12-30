import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GlobalReciprocity
open DworkFamily.St
namespace RegularReciprocity.St
def GaloisRepresentationRankTwo (k : Kind) : Prop := ForAllRegularAlgebraic fun p _ F _ ι f e => f.n = 2 →
  ∃ (ρ : Rep p f.n) (μ : _), RegGeom k F μ ρ ∧ Irr F ρ ∧ AttachedAlmostEverywhere ι f.φ e ρ
end RegularReciprocity.St
