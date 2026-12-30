import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Existence
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.FrobeniusTranslation
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.ShortCondition
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.OutgoingMorphisms
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.HorizontalShift
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.LocalStructure
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.EveryPrime
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.ChangeOfModulus
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.RepresentationHasShtuka

namespace ShtukaTheory.Shtuka
variable [Chebotarev] [HeightAverageLaws] [StateTheory] [ElementFunctorNoiseTheory] [Nakayama] [ShortTheorem] (W : HeightedPlaceSystem) [W.HasScaling]

instance hasSteps : HasSteps W where
  steps hV hs l := ⟨(HasCore.core hV hs l).toOut hV hs l, local_of hV hs l, fun j _ => HasHorizon.shifts j hV hs l⟩

instance hasShtukas : W.HasShtukas where
  facts := facts
  zFacts := zFacts
  changes := changes W

example : Statement.RepresentationHasShtuka W := theoremD W

end ShtukaTheory.Shtuka
