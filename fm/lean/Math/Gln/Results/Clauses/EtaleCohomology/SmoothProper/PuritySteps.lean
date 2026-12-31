import Gln.Results.Clauses.EtaleCohomology.SmoothProper.DirectSummandSteps
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.Statement

set_option autoImplicit false

noncomputable section

open ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Proper

def St_Away : Prop := ∀ (p ℓ r r' w : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p)) (ρ : Gal(PadicAlgCl p/F) →* GL (Fin r) (PadicAlgCl ℓ))
  (ρ' : Gal(PadicAlgCl p/F) →* GL (Fin r') (PadicAlgCl ℓ)), IsSummand ρ ρ' → IsLocallyPure F ρ' w → IsLocallyPure F ρ w

def IsSummandOn {p r r' : ℕ} [Fact p.Prime] (H : Subgroup (PadicHodge.Γ p)) (L : PadicHodge.LRep p r) (L' : PadicHodge.LRep p r') : Prop :=
  ∃ (S : Matrix (Fin r') (Fin r) (PadicAlgCl p)) (T : Matrix (Fin r) (Fin r') (PadicAlgCl p)), T * S = 1 ∧
    ∀ g ∈ H, (L' g).val * S = S * (L g).val ∧ T * (L' g).val = (L g).val * T

def PadicPurityOfSummands : Prop := ∀ (p r r' : ℕ) [Fact p.Prime] (H : Subgroup (PadicHodge.Γ p)) (L : PadicHodge.LRep p r) (L' : PadicHodge.LRep p r'), IsSummandOn H L L' →
  (PadicHodge.SSt H L' → PadicHodge.SSt H L) ∧ ∀ w, IsPureAtP H L' w → IsPureAtP H L w

end MainClauses.ArithmeticGeometry.Proper
