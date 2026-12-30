import Gln.GaussianModel.RankTwo.GlobalSurface
import Gln.GaussianModel.RankTwo.Heights.Main
import Gln.GaussianModel.RankTwo.SecondReduction.Main
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ValuationExtension.RetractionInequality.Main
import Gln.GaussianModel.RankTwo.Congruence.Fibre.FarSubsystems
import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.FarSide
import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.Types.Main

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Points Congruence Filter

theorem Stage.far (X : Stage) : X.Far := fun 𝒦 φ => by
  have := X.swaps
  obtain ⟨j, ready⟩ := Heights.typical_ready X.Q X.R X.same X.moves
  obtain ⟨F, ⟨_, fine, reduces⟩, ready, pairs⟩ := ((Integers.reduces X.R X.Q X.same X.moves X.finite X.part).out.and_eventually
    (ready.and (Fibre.typical_hasPairs X.Q X.R j X.same X.moves))).exists
  obtain ⟨𝒢, -, 𝒜, h⟩ := ready fine
  obtain ⟨𝓒, frames, models⟩ := reduces _ 𝒜.good.embeds
  refine Huge.hasFarSide X.Q X.same (h.main X.same) ((pairs 𝒜 (h.fits one_pos) frames models φ).hasTypes _ ?_ fun _ => rfl) 𝒦
  exact (Points.Main.typical X.R X.Q X.same X.moves).mono fun _ t f g => (t f g.embeds).fits

end RankTwoForms
