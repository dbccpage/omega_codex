import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.Models
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.InscribedPolytopes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.ChartApproximation

namespace FormsAsCovers.Summit.Main
open Filter

variable (G : Given)

theorem inscribed : ∀ᶠ C in choices G, C.total.NearlyContainsPolytopes := eventually_choices.2 fun X => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ _ =>
  .of_forall fun _ => .of_forall fun _ => .of_forall fun _ _ _ => (X.T.eventually_inscribes.filter_mono Counted.aligned_le).mono fun _ h => .of_forall fun _ _ _ => h

end FormsAsCovers.Summit.Main
