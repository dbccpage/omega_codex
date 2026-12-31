import Gln.GaussianModel.Foundations.Graphs.Normalisation
import Gln.GaussianModel.Foundations.Graphs.ProfileDivisors
import Gln.GaussianModel.Foundations.Graphs.CodeModulus

namespace GaussianFoundations
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} (c : Curve L Z) [MovingDivisors c] [PurePlaces c] [Fibres c]

theorem Graphs.nonempty : Nonempty (Graphs c) := by
  obtain ⟨I⟩ : Nonempty (Isolated c) := inferInstance
  obtain ⟨_⟩ := I.normalised
  let _ : Graphs.Core c := ⟨I.movingDiv_graph⟩
  exact ⟨I.graphs⟩

end GaussianFoundations
