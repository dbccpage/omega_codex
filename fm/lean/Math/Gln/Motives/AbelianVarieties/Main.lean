import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Main
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Main

namespace AbelianMotives
open ShtukaTheory

theorem theoremB_of_model (h : ModelExists) (K : Abelian.AbelianVarietyHypotheses) : Abelian.TheoremB 2 :=
  Abelian.theoremB (h.imp fun _ h => h.1)
    (fun _ => (Positive.exists_positive h).imp fun _ h => ⟨h.1, h.2.1, fun _ => h.2.2 _⟩) K

end AbelianMotives
