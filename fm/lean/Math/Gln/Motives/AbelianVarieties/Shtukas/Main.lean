import Gln.Motives.AbelianVarieties.Shtukas.Scaling.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Galois.Main
import Gln.Motives.AbelianVarieties.Shtukas.State.Main
import Gln.Motives.AbelianVarieties.Shtukas.Noise.Main
import Gln.Motives.AbelianVarieties.Shtukas.Average.Main
import Gln.Motives.AbelianVarieties.Shtukas.Chart.Nakayama
import Gln.Motives.AbelianVarieties.Shtukas.Chart.ShortAverage
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Main
import Gln.Motives.AbelianVarieties.Shtukas.Packing.CountTheorem
import Gln.Motives.AbelianVarieties.Shtukas.LangTheorem.Main
import Gln.Motives.AbelianVarieties.Shtukas.FixedLattice.Main
import Gln.Motives.AbelianVarieties.Shtukas.Theta.Main

namespace ShtukaTheory

attribute [instance] elementFunctorNoiseTheory_holds

instance (W : HeightedPlaceSystem) [W.HasScaling] : W.HasLang := Lang.hasLang Count.countTheorem

instance (W : HeightedPlaceSystem) [W.HasScaling] : W.HasSpeed := W.hasSpeed

end ShtukaTheory
