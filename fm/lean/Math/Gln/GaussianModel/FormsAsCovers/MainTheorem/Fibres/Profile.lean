import Gln.GaussianModel.FormsAsCovers.Period.Shtukas

namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Period
open Grand.Limit (Divisors)

variable {F P ι : Type} [Field F] [NumberField F] [Divisors P] {Y : GaussianFoundations.Flow} {B : Boxes F Y ι} {𝒯 : AddSubmonoid (Y → ℝ)} (D : Base B (total P) 𝒯)

def HasProfile (J : ι) (U : P → ℝ) (ψ : Y → ℝ) : Prop :=
  ∃ ω, Profile ω ∧ ∀ ε > 0, ∃ k, ∀ p, 0 < D.fibre J p → |U p - D.order p ψ| ≤ ε * D.order p ω + k * D.special (B.prime J) p

end FormsAsCovers.Summit.Fibres
