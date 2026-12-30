import Gln.Motives.AbelianVarieties.Shtukas.FixedLattice.StationaryPlaces
import Gln.Motives.AbelianVarieties.Shtukas.FixedLattice.QuadraticFormOfPrime

namespace ShtukaTheory

theorem HeightedPlaceSystem.hasSpeed [StateTheory] [ElementFunctorNoiseTheory] [HeightAverageLaws] (W : HeightedPlaceSystem) [W.HasShtukas] [W.HasLang] : W.HasSpeed where
  dagger := Speed.dagger
  frob := Speed.frob_bdd
  still_of_negligible h := Speed.still_of_negligible h
  still := Speed.IsProduct.still
  fixed a b c d e f g h i j k :=
    let ⟨x, τ, fx, le⟩ := Speed.fixed a b c d e f g h i j k
    ⟨x, τ, fx, by simpa using Finset.sum_le_card_nsmul .univ _ _ fun j _ => le j⟩
  factor := Speed.factor
  gram := Speed.gram
  form := Speed.form

end ShtukaTheory
