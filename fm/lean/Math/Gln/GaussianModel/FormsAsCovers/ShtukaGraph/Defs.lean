import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.PlacesWithBands
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.IntersectionNumbers
import Gln.GaussianModel.AllRanks.Units.Defs

namespace FormsAsCovers.Graph
open Grand Grand.Limit

structure IsChains {n : ℕ} [HasField n] {P : Type} [Divisors P] (c : P → Chain n) : Prop where
  fixed (p : P) : (c p).IsFixed
  unit (φ : Test (Fin n) ℝ) : (fun p => (c p).G φ) ∈ units P
  bound : ∃ k C, ∀ (φ : Test (Fin n) ℝ) p, |(c p).G φ| ≤ C * φ.gauge k * majorant p

class PairPlaces (n : outParam ℕ) [HasField n] (P : Type) extends Meets (2 * frank n - 1) P where
  pair : P → Pair n
  chains (P) : IsChains fun p => (pair p).chain
  dets (P) : IsChains fun p => (pair p).det
  exists_exponent {u : P → ℝ} : u ∈ units → ∃ φ, ∀ p, u p = (pair p).val φ
  size {H : P → ℝ} : IsConvex H → ∃ C, ∀ φ : Exponent (base n), deg (cl (fun p => |(pair p).det.val φ|) * cl H ^ (2 * frank n - 1)) ≤ C * φ.val.chebNorm

export PairPlaces (pair)

end FormsAsCovers.Graph
