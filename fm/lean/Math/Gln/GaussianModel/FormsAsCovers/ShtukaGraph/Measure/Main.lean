import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Measure.JointPlaces
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.JointPlaces

namespace FormsAsCovers.Graph
open GaussianFoundations Grand
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (J : Joined L n) {S : Set (Pair n)}

theorem Joined.sized : Sized J.numbers := ⟨J.Q, J.polytope, J.big, J.exists_gauge, J.exists_cheb⟩

theorem Joined.discard [Subsingleton (NumberField.InfinitePlace (Fld n))] (null : ∀ (P : Type) [PairPlaces n P], ∀ᶠ p in almost P, pair p ∈ S) :
    LivesOn J.numbers (Pair.val '' S) ∧ ∃ (P : Type) (_ : PairPlaces n P), Realises P J.numbers S := J.sized.discard J.livesOn null

end FormsAsCovers.Graph
