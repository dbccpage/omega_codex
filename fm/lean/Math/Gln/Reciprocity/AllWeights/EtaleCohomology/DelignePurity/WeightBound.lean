import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.ParityZetaMultiplicities
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.SignedMultisets
import Gln.Reciprocity.AllWeights.Schemes.Bertini.HyperplaneReductions
import Gln.Reciprocity.AllWeights.Schemes.Bertini.DiscreteValuationRing
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.InductionStep

noncomputable section

open AlgebraicGeometry

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

local notation "Qb" => AlgebraicClosure ℚ

variable {ℓ : ℕ} {R K : Type} [CommRing R] [Field K] {φ : R →+* Qb} {res : R →+* K} {g : Gal(Qb/ℚ)}

variable (𝓣 : Theory ℓ) {X : Scheme.{0}} {f : X ⟶ Spec (.of R)} {d : ℕ} {A : ℕ → Multiset ℂ}


theorem Theory.norm_le (zeta : ZetaRiemann) (h : IsVariety d f) (δ : IsDatum ℓ φ res g) (i : ℕ) :
    ∀ α ∈ 𝓣.E f φ g i, ‖α‖ ≤ √(Nat.card K) ^ (i + 1) :=
  HyperplaneSectionBound.norm_le 𝓣 zeta d R K φ res g X f h δ i

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
