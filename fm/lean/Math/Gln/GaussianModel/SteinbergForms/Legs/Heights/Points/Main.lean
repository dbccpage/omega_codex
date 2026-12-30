import Gln.GaussianModel.SteinbergForms.Legs.Heights.Points.FarNeighbours
import Gln.GaussianModel.SteinbergForms.Legs.Heights.Points.InertPrimeExchange

namespace SteinbergForms.Legs
open GaussianFoundations Maass Theta Heights

instance claims [Datum] {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) [HasAdic W] : Claims W where
  isPoint _ _ _ _ p _ _ := isPoint W _ p _
  neighbour a _ B := precedes_neighbour W a B
  mixed a := precedes_mixed W a
  exchange h := exists_exchange W (by obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h <;> simp [Set.symmDiff_def])
  sharp := reduces_sharp W

end SteinbergForms.Legs
