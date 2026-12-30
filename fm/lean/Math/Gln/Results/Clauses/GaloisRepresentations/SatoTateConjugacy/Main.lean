import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.Assembly
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.IsomorphismModuloCentre
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.HilbertNinetyComponents
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.CentralQuotient
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.ImageCondition
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.RigidImageCases
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.OpenSubgroupRestriction
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.ExtendConjugation
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.EquidistributionSurjective
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.DirectSums
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.FiniteQuotient
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.MotivicAtInfinity
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.AlgebraicIsobaricRealisation
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.WeilPurity
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.AlgebraicHeckeCharacters
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.InducedRestriction
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.ImaginaryQuadraticFields
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.IdentityComponentCharacters
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.FixingSubgroup
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.TorusCharacterBasis
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.CompactLanglandsGroup
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.HilbertNinetyIdeleClasses
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.AlgebraicSubgroup

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Name

theorem whole : Whole := ⟨result, fun D h k _ => ⟨s_cases D k (heads h k),
  conjugate (s_carry s_tw (s_whole s_abel (s_cover s_hilbert) s_cond)) (s_motivic s_exists) s_realise (s_blocks s_generic)
    (s_torus s_generic s_make s_induce (s_blocks s_generic) (s_types s_generic s_field (s_fibre s_generic) (s_weil s_realise)) (s_fixed s_generic s_field (s_fibre s_generic)))
    (s_tate s_generic s_quadratic s_finite (exists_compact_langlands_group (fun _ h k _ => heads h k) s_make)) s_plus (s_down s_generic s_dense s_near s_fill) (fun k _ => heads h k) k⟩⟩

end MainClauses.ArithmeticGeometry.Name
