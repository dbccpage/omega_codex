import Gln.Results.AllFields.LGroups.EulerAsaiFrobeniusPowers
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.AutomorphicInduction

set_option autoImplicit false

open MainClauses.ArithmeticGeometry.Dict.Induced in
theorem MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations.asaiFactors (L : LGroupGaloisRepresentationsTheorem) : AsaiFactors :=
  let ⟨D, h⟩ := L.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  Euler.factors ⟨mem_gal', exists_frobenius, power_sums (Pairs.base h) (LocalLanglandsTheory.localGlobal.2 D h).1, orbits⟩ L
