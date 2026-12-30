import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GlobalReciprocity
open DworkFamily.St
namespace RegularReciprocity.St
def GaloisRepPotSemistable : Prop := ForAllRegularAlgebraic fun p _ F _ ι f e => ∀ ρ : Rep p f.n, IsRep F ρ → IsSemisimpleOver F ρ → AttachedAlmostEverywhere ι f.φ e ρ → IsUnramifiedAlmostEverywhere F ρ ∧
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → LocAt .pst F P ρ ∧ ∀ j, Ind j P → IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ)
end RegularReciprocity.St
