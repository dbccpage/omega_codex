import Gln.Motives.AbelianVarieties.Model.BaseHypothesis
import Gln.Motives.AbelianVarieties.Model.BaseSystem
import Gln.Motives.AbelianVarieties.Model.Stages
import Gln.Motives.AbelianVarieties.Model.Tables
import Gln.Motives.AbelianVarieties.Shtukas.Model.CategoryWithReadings
import Gln.Motives.AbelianVarieties.Shtukas.Scaling.ExactLawDepthZero
import Gln.Motives.AbelianVarieties.Shtukas.Scaling.GaloisOrbit
import Gln.Motives.AbelianVarieties.Shtukas.Average.Main
import Gln.Motives.AbelianVarieties.Shtukas.Theta.Matrix.Main

namespace AbelianMotives
open ShtukaTheory ShtukaTheory.ModelOverPrimes MeasureTheory

theorem Base.exists_placeSystem_scaling_counts (B : Base) {P : GaussianFoundations.Integers.PrimePlace B.L → Prop} (h : ∀ᵐ ω ∂allPlaces B.zones.D, P ω) :
    ∃ (S : Sites B.zones.D) (𝒲 : HeightedPlaceSystem) (_ : 𝒲.In S), (∀ ω ∈ S.good, P ω) ∧ 𝒲.HasScaling ∧ Scaling.TheoremC 𝒲 ∧ Theta.HasCounts 𝒲 := by
  obtain ⟨Q, q, st⟩ := B.tied.hasTables.hasStages
  obtain ⟨S, s⟩ := exists_sites B.zones.D ((ae_allPlaces _).1 (h.and q))
  obtain ⟨T, ⟨J⟩⟩ := B.exists_system
  obtain ⟨𝒲, ⟨I⟩⟩ := J.exists_embedded_placeSystem S
  have := st S (fun ω m => (s ω m).2) 𝒲 I
  exact ⟨S, 𝒲, I, fun ω m => (s ω m).1, this.hasScaling, this.theoremC, Theta.hasCounts I B.mx⟩

end AbelianMotives
