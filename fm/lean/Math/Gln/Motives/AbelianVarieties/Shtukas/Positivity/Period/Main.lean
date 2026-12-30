import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.Parameters
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.Sign
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.FixedVectorPeriod
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.LinearForms.Main
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.Means.Main

namespace ShtukaTheory.Positive
open Setting

theorem periodsExist (W : HeightedPlaceSystem) [StateTheory] [HeightAverageLaws] [ElementFunctorNoiseTheory] [Chebotarev] [W.HasShtukas] [Shtuka.HasCross W]
    (count : Count.CountTheorem) : PeriodsExist W := by
  intro I m X K F p cover prime notMem
  let S := Digits.choice I X K F p cover prime notMem
  have : S.HasAverages := Means.hasAverages S <| .of_forall fun i => by
    simpa [S, Digits.choice] using Index.pow_digits_le (I := I) one_lt_two zero_le_three i
  exact ⟨S.flags, Digits.basic S S.basic_graph, S.not_wild, fun tame =>
    ⟨Digits.periodic S (Means.twoAdicPartFormula_holds S) tame, Digits.sign S S.adjoint (S.hasVector count) tame⟩⟩

end ShtukaTheory.Positive
