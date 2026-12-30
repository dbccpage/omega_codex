import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Main
import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.Main

namespace GaussianFoundations.SlidingFunctions

instance : Systems.Calculus := by
  obtain ⟨L, _, _, _, Θ, F, G⟩ := exists_ground
  obtain ⟨Z, M, h⟩ := G.extension
  exact Systems.calculus (G.tower (h Z M le_rfl).choose)

end GaussianFoundations.SlidingFunctions
