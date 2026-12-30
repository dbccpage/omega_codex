import Gln.GaussianModel.Foundations.Integers.Basic
import Gln.GaussianModel.Foundations.Motives.Readings.Defs
import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.AllNumberFields
import Gln.GaussianModel.MaassForms.HardSubspace.Separating

namespace LanglandsGroupTheory
open GaussianFoundations Maass

structure Equipped (L : Lin) [World L] : Prop where
  matrices : ∃ τ : Scale, Nonempty (AllFields τ L)
  readings : Motives.HasReadings L
  separating : Maass.HardSubspace₂.Separating (Neutral : Class L)

end LanglandsGroupTheory
