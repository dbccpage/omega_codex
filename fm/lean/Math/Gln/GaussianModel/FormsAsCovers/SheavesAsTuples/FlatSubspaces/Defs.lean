import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.Hensel

namespace FormsAsCovers.Tuples
open GaussianFoundations
open GaussianFoundations.Galois (SitedFieldEmbedding)

def HasPrecompactConjugates {k L : Lin} [Sited k] [Sited L] (j : SitedFieldEmbedding k L) (Y : L.Sub Unit) : Prop :=
  ∀ ε > 0, ∃ N, ∀ (Ω : Lin) [Tensor Ω] [Complete Ω] (i : SitedFieldEmbedding k Ω) (σ : Fin N → SitedFieldEmbedding L Ω), (∀ a, (σ a).comp j = i) →
    ∃ a b, a ≠ b ∧ dist (σ a Y) (σ b Y) ≤ ε

end FormsAsCovers.Tuples
