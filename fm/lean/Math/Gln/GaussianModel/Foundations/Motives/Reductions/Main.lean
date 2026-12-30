import Gln.GaussianModel.Foundations.Motives.Reductions.Stalks.RegularStalk
import Gln.GaussianModel.Foundations.Motives.Reductions.Stalks.TrivialValuation

namespace GaussianFoundations.Motives
open Local.Build
variable {L : Lin} [World L] [Sheaves L] [Places L]

theorem Local.exists_model (v : L.Place) : ∃ M : Model v, ∀ a, Complete (M.lin a) :=
  (em (RegularPlace v)).elim (fun ⟨_, o⟩ => (regularStalk_isAt o).exists_model) fun n => (trivialStalk_isAt n).exists_model

noncomputable instance : Locals L := Classical.choice <| by choose M c using Local.exists_model (L := L); exact ⟨M, c⟩

end GaussianFoundations.Motives
