import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Main
import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.ModeratePlaces

namespace FormsAsCovers.Graph
open GaussianFoundations Grand NumberField
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))]

variable (n) in
def whole : Set (Pair n) := {p ∈ tropical n | Boundary.Bars.Whole p.chain}

theorem Joined.equation_whole [IsGauss (Fld n)] (J : Joined L n) (two : 2 ≤ frank n) :
    LivesOn J.numbers (Pair.val '' whole n) ∧ ∃ (P : Type) (_ : PairPlaces n P), Realises P J.numbers (whole n) := by
  choose s m e using fun j => (FarHeightComposite.forall_heights (P := fun h => ∃ s ∈ J.𝓖.sights, h = s.height)).2 (fun s m => ⟨s, m, rfl⟩) _ (Place.listed_mem j)
  obtain ⟨P, _, r⟩ := J.sized.exists_places (J.livesOn_of fun S _ =>
    Value.ae_fixed_whole (funext e) S fun j ψ => (J.𝓖.agrees (m j) ψ).mono_left Nat.hyperfilter_le_atTop)
  have := r.lives (T := whole n) ((almost_tropical P two).mono fun p t => ⟨t, r.mem p⟩)
  exact ⟨this, J.sized.exists_places this⟩

end FormsAsCovers.Graph
