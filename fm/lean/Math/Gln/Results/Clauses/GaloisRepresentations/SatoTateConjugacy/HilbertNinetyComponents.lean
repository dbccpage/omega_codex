import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.Steps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.HilbertNinetyTorus

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Name

theorem s_hilbert : St_hilbert := by
  intro G Γ _ γ hγ hΓ ⟨_, _, _, W, s, a, θ, _, hW, _, hfix, hθ, hb⟩
  let α : G →* Equiv.Perm (Fin s) := MonoidHom.mk' (fun g => a ⟨g, trivial⟩) fun g h => map_mul a ⟨g, trivial⟩ ⟨h, trivial⟩
  refine Hilbert.main G Γ γ hγ hΓ (W := W) (α := α) (θ := θ)
    ⟨hW, fun g i => hfix ⟨g, trivial⟩ i, fun i => (hθ i).1, fun i => (hθ i).2.1, fun i w hw => ((hθ i).2.2 w hw).1, fun i w hw g => ((hθ i).2.2 w hw).2 ⟨g, trivial⟩⟩ fun χ => hb χ fun x hx => ?_
  rw [show x = 1 from Subtype.ext hx, map_one]

end MainClauses.ArithmeticGeometry.Name
