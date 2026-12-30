import Gln.ZilberPink.MumfordTateComplexity.Assembly
import Gln.ZilberPink.MumfordTateComplexity.TraceDivisibility.Conclusion
import Gln.ZilberPink.MumfordTateComplexity.Descent.LeastTrace
import Gln.ZilberPink.MumfordTateComplexity.Descent.Congruences
import Gln.ZilberPink.MumfordTateComplexity.Descent.ConjugatePoints
import Gln.ZilberPink.MumfordTateComplexity.Descent.ReducedPairSizes
import Gln.ZilberPink.MumfordTateComplexity.Descent.PointCount
import Gln.ZilberPink.MumfordTateComplexity.Descent.AdmissibleAlgebras
import Gln.ZilberPink.MumfordTateComplexity.RationalMatrixSpaces
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.TwistedTranslations
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.GaussianGrowth
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.SmallnessAlongLine
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.LinesInLatticeClosure
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.RationalSubspaceVanishing
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.OrbitStableTower
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.GreedyBasis
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.HadamardBound
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.LiouvilleBound
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.DeterminantArgument
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.TorsionAutomorphismMatrices
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.GaloisClosure
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.ThetaTorsionValues
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.GaloisActionTheta
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.TwoTorsionCosets
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.DyadicVanishing
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.AuxiliaryParameter
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.LeastSubspaceVanishing
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.AlternatingFormIntegrality
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.Main
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.Theta.Series
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.Theta.Density
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.Theta.ColumnBounds
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.Estimate.Projectors
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.Estimate.PairMatrices
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.Fields.Embeddings
import Gln.ZilberPink.MumfordTateComplexity.PeriodTheorem.ReductionModuloLevel

set_option autoImplicit false
namespace SiegelZilberPink.MumfordTateComplexityBound

theorem leaves : Leaves where
  hA1 := MumfordTateComplexity.A1_holds
  hA2 := MumfordTateComplexity.A2_holds
  hA3 := MumfordTateComplexity.small_along_line_of_integer_zeros
  hA4 := MumfordTateComplexity.span_integer_vectors_or_line_in_closure
  hA5 := MumfordTateComplexity.vanishing_on_rational_complex_subspace
  hB1 := MumfordTateComplexity.B1_holds
  hB2 := MumfordTateComplexity.B2_holds
  hB3 := MumfordTateComplexity.hadamard_bound_of_gramSchmidt
  hB4 := MumfordTateComplexity.liouville_bound_galois_number_field
  hB5 := MumfordTateComplexity.determinant_argument_finite_symmetries
  hC0 := MumfordTateComplexity.C0_holds
  hC1 := MumfordTateComplexity.C1_holds
  firstComplexityImplication := MumfordTateComplexity.C2a_of
  secondComplexityImplication := MumfordTateComplexity.C2b_of
  thirdComplexityCondition := MumfordTateComplexity.translate_cover_and_twoTorsion_count
  hC2 := MumfordTateComplexity.C2_of
  hC3 := MumfordTateComplexity.C3_holds
  hC4 := MumfordTateComplexity.C4_of
  hC5 := MumfordTateComplexity.C5_of
  hThmP := MumfordTateComplexity.period_theorem_of_inputs
  hD0 _ := MumfordTateComplexity.d0
  hD3 := MumfordTateComplexity.D.d3
  hD5 := MumfordTateComplexity.d5
  hR1 := MumfordTateComplexity.r1
  hZ1 := MumfordTateComplexity.Z.z1
  hZ2 := MumfordTateComplexity.Z.z2
  hK0 _ := MumfordTateComplexity.k0
  hLemN := MumfordTateComplexity.traceDivisibilityBound_holds
  hE1 := MumfordTateComplexity.e1
  hE2 _ _ := MumfordTateComplexity.e2
  hE3 := MumfordTateComplexity.e3
  hE4 := MumfordTateComplexity.e4
  hE5 := MumfordTateComplexity.e5
  hF0 := MumfordTateComplexity.f0
  hF1 := MumfordTateComplexity.f1
  hF2 := MumfordTateComplexity.f2
  hD1 := d1
  complexityFourthStepOfParts := d1b
  hD2 := d2
  hG1 := g1
  hG2 := g2
  hG3 := g3
  hG4 := g4
  hG5 := g5
  hG6 := g6
  hG9 := g9
  hG7 := T.g7
  hG8 := T.g8
  hT1 := T.t1
  hK1 := T.k1
  hT2 := T.t2
  firstDescentImplication := T.t3a
  secondDescentImplication := T.t3b
  hT3 := T.t3
  hT4 := T.t4
  hT5 := T.t5
  hT6 := T.t6
  estimateOfInputs₂ := estimateOfInputs_holds
  hLemT := descentAlongIdealOfInputs_holds
  hCX := complexityBoundOfInputs_holds

theorem part3 (f : Frame) : EST ∧ DescentAlongIdeal ∧ (ThetaHouseBound → SiegelComplexityBound) := join leaves f

theorem period_theorem : MumfordTateComplexity.PeriodTheoremStatement := leaves.hThmP leaves.hA1 (leaves.hC2 leaves.hA1 (leaves.hA3 leaves.hA2)
  (leaves.hB5 leaves.hB1 leaves.hB2 leaves.hB3 leaves.hB4) leaves.hC1 (leaves.firstComplexityImplication leaves.hA1)
  (leaves.secondComplexityImplication leaves.hC0 (leaves.firstComplexityImplication leaves.hA1)) leaves.thirdComplexityCondition) leaves.hC3
  (leaves.hC4 leaves.hA1 (leaves.hA5 leaves.hA4)) (leaves.hC5 leaves.hA1)

end SiegelZilberPink.MumfordTateComplexityBound
