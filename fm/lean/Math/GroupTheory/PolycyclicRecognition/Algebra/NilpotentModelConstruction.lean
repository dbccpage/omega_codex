import group_theory.polycyclic_recognition.geometry.AbelianLieModel
import group_theory.polycyclic_recognition.algebra.AbelianDynkinInput
import group_theory.polycyclic_recognition.algebra.NilpotentIdealDerivation
import group_theory.polycyclic_recognition.algebra.PolynomialDerivationAction
import group_theory.polycyclic_recognition.geometry.NilpotentDerivationFlowDerivative
import group_theory.polycyclic_recognition.geometry.NilpotentSemidirectGroup
import group_theory.polycyclic_recognition.geometry.NilpotentLieExistenceConstruction

/-! # Concrete steps in nilpotent Lie model construction

The abelian case, codimension-one splitting, polynomial derivation actions
and the actual semidirect tangent bracket give model existence by dimension
induction. Only finite BCH on the already constructed smaller models remains
an input.
-/
