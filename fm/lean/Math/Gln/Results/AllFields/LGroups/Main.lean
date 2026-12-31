import Gln.Results.Clauses.GaloisRepresentations.LGroup.Main
import Gln.Results.AllFields.LGroups.FunctorialityLHomomorphisms
import Gln.Results.AllFields.LGroups.ReciprocityLHomomorphisms
import Gln.Results.AllFields.LGroups.ComplexConjugation
import Gln.Results.AllFields.LGroups.HodgeTateCocharacter
import Gln.Results.AllFields.LGroups.Multipliers
import Gln.Results.AllFields.LGroups.Signs
import Gln.Results.AllFields.LGroups.AsaiEulerFactors

set_option autoImplicit false

open MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations in
theorem MainClauses.ArithmeticGeometry.lGroupsMore : Words ∧ LGroupsMainTheorem :=
  have L := lGroups.2
  have H := lHomomorphisms LGroupGaloisRepresentations.algebraic representations transfers_holds
  ⟨words, L, H, adicLHomomorphisms L H, LGroupGaloisRepresentations.conjugation, LGroupGaloisRepresentations.cocharacter L, multipliers L poles_main isobaricReciprocity, signs L, asaiFactors L⟩
