import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.ZariskiClosure
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.TensorRepresentations
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.UnitaryPart
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.JordanDecomposition
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.BurnsideBlocks
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.JacobsonRadical
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.KleinInequality
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.HarmonicForm
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.HarmonicAdjoint
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.HarmonicOperations
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.Mostow
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.HaarMean
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.CartanFixedPoint
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.SelfAdjointGroups
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.ClosedImage
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.CompactLifting
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.DiagonalBlocks
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.Main
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.AlgebraicExtension
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.WeylCriterion
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.PureElements
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.BlockMatrixClosure
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.MixedTraces
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.MixedAssembly

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

theorem good : St_Good :=
  have sqrt := st_sqrt zariskiClosureProperties_holds st_part (st_jordan zariskiClosureProperties_holds st_part)
  st_good zariskiClosureProperties_holds (mostowSelfAdjoint_of_parts zariskiClosureProperties_holds st_tens st_blocks (st_harmonicSum (st_harmonic st_klein)) (st_ops st_tens) st_adjoint)
    (st_selfAdj zariskiClosureProperties_holds sqrt (st_cartan zariskiClosureProperties_holds (st_compact zariskiClosureProperties_holds) sqrt)) st_split (st_image zariskiClosureProperties_holds)
    (st_step zariskiClosureProperties_holds (st_compact zariskiClosureProperties_holds) (st_lift zariskiClosureProperties_holds (st_compact zariskiClosureProperties_holds)))

theorem law : St_Law :=
  st_law zariskiClosureProperties_holds st_part good
    (st_core zariskiClosureProperties_holds st_tens st_part (st_jordan zariskiClosureProperties_holds st_part) good (st_extend zariskiClosureProperties_holds st_tens (st_compact zariskiClosureProperties_holds) st_blocks)
      (st_weyl zariskiClosureProperties_holds st_tens (st_compact zariskiClosureProperties_holds)))
    (st_pairs zariskiClosureProperties_holds st_part (st_jordan zariskiClosureProperties_holds st_part)) st_arith

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
