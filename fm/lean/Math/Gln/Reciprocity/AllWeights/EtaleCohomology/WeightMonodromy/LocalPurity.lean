import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.Defs
import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.PurityDefs

noncomputable section

open Filter Topology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {ℓ r p : ℕ} [Fact ℓ.Prime] [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))

def IsLocallyPure (ρ : Gal(PadicAlgCl p/F) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℕ) : Prop :=
  ∀ (Φ : Gal(PadicAlgCl p/F)) (j : ℕ), 0 < j → HasDegree F j Φ → ∃ N : Matrix (Fin r) (Fin r) (PadicAlgCl ℓ), IsNilpotent N ∧
    (∃ τ, HasDegree F 0 τ ∧ (ρ τ).val = IsNilpotent.exp N) ∧
    (∀ᶠ τ in 𝓝 (1 : Gal(PadicAlgCl p/F)), HasDegree F 0 τ → ∃ c : PadicAlgCl ℓ, (ρ τ).val = IsNilpotent.exp (c • N)) ∧
    N * (ρ Φ).val = ((p ^ j : ℕ) : PadicAlgCl ℓ) • ((ρ Φ).val * N) ∧ ReciprocityAllWeights.WeightMonodromy₂.IsPure (ρ Φ).val N (p ^ j) w

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
