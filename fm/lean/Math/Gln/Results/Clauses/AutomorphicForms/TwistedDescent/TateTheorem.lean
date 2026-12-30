import Gln.Results.Clauses.AutomorphicForms.TwistedDescent.IntermediateStatements
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.Main
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.CompactLanglandsGroup
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.AlgebraicHeckeCharacters
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.HilbertNinetyDescent
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.ModuloCentre

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Twist
open LocalLanglandsTheory
open GeneralLinearForms.Unique (Cpt)

theorem tate (s : St_split) : Tate := fun k _ c hc co => by
  obtain ⟨W, γ, ov, types, hil, -⟩ := Name.exists_compact_langlands_group (fun _ h k _ => Name.heads h k) Name.s_make
  have : SecondCountableTopology GQ := (⟨GaussianFoundations.Motives.GalQ⟩ : Cpt).sc
  have : TotallyDisconnectedSpace (⟨GQ⟩ : Cpt) := inferInstanceAs (TotallyDisconnectedSpace GQ)
  exact s ⟨GQ⟩ (CharactersWithLocalConditions.Gal k) c (Name.Finite.descend (Γ := ⟨GQ⟩) γ (ContinuousMonoidHom.id _) ov types hil Function.injective_id
    IsOpenMap.id.isOpen_range) k.fixingSubgroup_isOpen hc co

end MainClauses.ArithmeticGeometry.Twist
