import GroupTheory.PolycyclicRecognition.Geometry.AbelianLieModel
import GroupTheory.PolycyclicRecognition.Algebra.AbelianDynkinInput
import GroupTheory.PolycyclicRecognition.Algebra.NilpotentIdealDerivation
import GroupTheory.PolycyclicRecognition.Algebra.PolynomialDerivationAction
import GroupTheory.PolycyclicRecognition.Geometry.NilpotentDerivationFlowDerivative
import GroupTheory.PolycyclicRecognition.Geometry.NilpotentSemidirectGroup
import GroupTheory.PolycyclicRecognition.Geometry.NilpotentLieExistenceConstruction

/-! # Concrete steps in nilpotent Lie model construction

The abelian case, codimension-one splitting, polynomial derivation actions
and the actual semidirect tangent bracket give model existence by dimension
induction. Only finite BCH on the already constructed smaller models remains
an input.
-/
