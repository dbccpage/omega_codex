import Mathlib
import Gln.ZilberPink.Khovanskii.Main
import Gln.ZilberPink.ModularCurvesEffective.Pieces.Basic
import Gln.ZilberPink.ModularCurvesEffective.Orbits.OrbitBound
import Gln.ZilberPink.ModularCurvesEffective.Counting.PointCount
import Gln.ZilberPink.ModularCurvesEffective.Khovanskii.Main
import Gln.ZilberPink.ModularEffective.Relations.LowCase
import Gln.ZilberPink.ModularEffective.Relations.Tree
import Gln.ZilberPink.ModularEffective.Germs.Rational
import Gln.ZilberPink.ModularEffective.Logarithms.Main
import Gln.ZilberPink.ModularEffective.Geometric.GenericPoint
import Gln.ZilberPink.ModularEffective.Geometric.BaseChange
import Gln.ZilberPink.ModularEffective.Counting.Constants
import Gln.ZilberPink.ModularEffective.Counting.Descent
import Gln.ZilberPink.ModularEffective.Counting.PilaWilkie
import Gln.ZilberPink.ModularEffective.Counting.Main
import Gln.ZilberPink.ModularEffective.Counting.IteratedBound
import Gln.ZilberPink.ModularEffective.Finiteness
import Gln.ZilberPink.ModularEffective.Complexity.DegreeBound
import Gln.ZilberPink.ModularEffective.Differential.Lemmas
import Gln.ZilberPink.ModularEffective.Differential.RamanujanDerivatives

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularEffective.Final

theorem leaves_of (wz : DifferentialDeformationProperty → RationalStatement → ModularLogarithms → EffectiveModularPolynomials → ZilberPinkAuxStatement) : Leaves :=
  ⟨rel_holds, lift_holds, effectiveDefinitionProperty_of_rel_of_lift, jet_holds, emb_holds, differentialDeformationProperty_of, tay_holds, rat_holds, log_holds, phi_holds, wz,
    C.weaklyOptimalDegreeBound_of_primeRelationsBaseChange C.primeRelationsBaseChange_holds, fork_holds, cst_holds, low_holds, cnt_holds, pw_of, fin_holds, acc_holds, k2_holds,
    core_true_of_accumulationSpecialization, k1_holds, o1_holds, tree_holds, largeGaloisOrbitBound_imp_complexityBound, top_of, num_of⟩

theorem geo_and_pilaWilkie_and_optimalBound_of_leaves (l : Leaves) : WeaklyOptimalDegreeBound ∧ PW ∧ OptimalSubvarietyBoundOfAbc :=
  have h := KhovanskiiBound.Final.leaves
  ⟨(pilaWilkie_and_optimalSubvarietyBound_of l).1, (pilaWilkie_and_optimalSubvarietyBound_of l).2 h.alg h.reg (h.hyp h.alg (h.lowDimApproximation₂ h.alg (h.step h.alg h.exit h.lan)) h.det h.reg)
    ModularCurvesEffective.K.Final.J5_holds ModularCurvesEffective.matrixEntryBound_holds (ModularCurvesEffective.largeGaloisOrbitBound_of (ModularCurvesEffective.jInvariant_numerical_estimates_of ZilberPinkModular.Z.ramanujan_differential_equations))⟩

end ModularEffective.Final
