import Gln.Results.Clauses.AutomorphicForms.Functoriality.AlgebraicRepresentations

set_option autoImplicit false

namespace SectionsAndComplements.Close.FunctorialLifts
scoped instance (priority := high) topologicalRingComplex : IsTopologicalRing ℂ := inferInstance
scoped instance (priority := high) topologicalRingMatrix (n : ℕ) : IsTopologicalRing (Matrix (Fin n) (Fin n) ℂ) := inferInstance
end SectionsAndComplements.Close.FunctorialLifts
