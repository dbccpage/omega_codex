import Gln.GaussianModel.LanglandsGroup.Transfer
import Gln.GaussianModel.LanglandsGroup.Constants.Main
import Gln.GaussianModel.LanglandsGroup.CountableCovers.Main
import Gln.GaussianModel.LanglandsGroup.Germs.Main
import Gln.GaussianModel.LanglandsGroup.HardSubspaces.HardFieldExists
import Gln.GaussianModel.LanglandsGroup.AmbientFields.Main
import Gln.GaussianModel.LanglandsGroup.PrimeDivisors.Main
import Gln.GaussianModel.LanglandsGroup.SplitPrimes.Main
import Gln.GaussianModel.LanglandsGroup.SlopeSteps.Main
import Gln.GaussianModel.LanglandsGroup.Tangent.Main

namespace LanglandsGroupTheory.Main
open GaussianFoundations GaussianFoundations.Integers

theorem theorem1 : Statement.HardFieldTransfer := theorem1_of_claims

theorem theorem3 : Statement.FieldOfGerms := theorem3_of_claims

theorem theorem4 : Statement.CountablyManyCovers := fun L _ _ Θ => by
  refine ⟨(CountablyMany.countable Θ).mono ?_, CountablyMany.exists_absolute Θ⟩
  rintro F ⟨G, _, _, _, _, _, lie, ⟨E⟩⟩
  obtain ⟨Z, N, -, l, e, -⟩ := (fieldOfIntegers.2 L Θ).1.acts E lie
  exact ⟨Z, N, l, e⟩

theorem frobenius {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} (N : Cover Θ Z) : Statement.FrobeniusFacts N :=
  ⟨exists_frobenius N, .id N, @fun _ _ => likely_isFrobenius N⟩

theorem hard_exists : Statement.ExistsHardField := Hard.exists_large_hard_constants

end LanglandsGroupTheory.Main
