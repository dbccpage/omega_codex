import Gln.GaussianModel.RankTwo.TameSystems.Defs

namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass
variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {ι ι' κ : Type} [Fintype ι] [Fintype ι']

structure Morphism (V : Variety Ω ι) (V' : Variety Ω' ι') (l : κ → ι) (r : κ → ι') (σ : PartialFieldEmb V.field Ω') : Prop where
  left : l.Injective
  right : r.Injective
  const {α : Type} [Finite α] {X : Ω.Sub α} : V.const X → V'.const (σ X)
  field {α : Type} [Finite α] {X : Ω.Sub α} : V.field X → V'.field (σ X)
  tilt {X : Ω.Sub Unit} {Λ : ℝ} (a) : V.field X → 0 ≤ Λ → tiltHt Λ ((V'.height (r a)).emb (σ X)) = tiltHt Λ ((V.height (l a)).emb X)
  other {X : Ω.Sub Unit} {Λ : ℝ} {i} : (∀ a, r a ≠ i) → V.field X → 0 ≤ Λ → tiltHt Λ ((V'.height i).emb (σ X)) = 0

end RankTwoForms.Hybrid
