import Gln.Motives.AbelianVarieties.Shtukas.Gluing.GluingTheorem
import Gln.Motives.AbelianVarieties.Shtukas.Gluing.Entries
import Gln.Motives.AbelianVarieties.Shtukas.Gluing.Points.Main
import Gln.Motives.AbelianVarieties.Shtukas.Theta.Homomorphisms.Main

namespace ShtukaTheory.Gluing
open Filter Theta

variable (W : HeightedPlaceSystem) [StateTheory] [ElementFunctorNoiseTheory] [HeightAverageLaws] [Theta.Theorem W]

instance lists : Lists W where
  out {ℓ _ ι ι' κ _ _ _ _ _ X X' _ _ I M _ _ _ _ Y x x' f g K} p low hx hx' := fun ⟨a, hK⟩ cov => by
    obtain ⟨d, onto⟩ := bdd_of_onto (f := fun k i => f i k) hx hx' (low_β (W := W)) (fun k => cov.mono fun _ h => (h.hom k).1) hK
      .one p (cov.mono fun _ h _ _ => h.onto)
    obtain ⟨d', into⟩ := bdd_of_into (f := fun k i => g i k) hx' hx low (fun k => cov.mono fun _ h => (h.hom k).2) hK
      .one p (cov.mono fun _ h _ _ => h.into)
    have load := HeightedPlaceSystem.load_above (W := W) (I := I) p (.of_forall fun _ => one_pos)
    filter_upwards [onto, into, load.isLattice (Theta.Theorem.props hx low).low,
      load.isLattice (Theta.Theorem.props hx' low_β).low] with ω onto into l l' c b h
    exact ⟨_, into _ _ c (b + d) l' fun j => onto _ _ (fun i => onTate M (g i j) ∘ₗ c i) b l (h j)⟩

instance gluing : Gluing.Theorem W := theorem_of W

instance entries : Entries W := entries_of W

end ShtukaTheory.Gluing
