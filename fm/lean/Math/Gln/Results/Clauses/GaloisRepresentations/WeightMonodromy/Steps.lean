import Gln.Results.Clauses.GaloisRepresentations.WeightMonodromy.Statement

set_option autoImplicit false

open NumberField

namespace MainClauses.ArithmeticGeometry.WeightMonodromyEveryPrime

def St_move : Prop := ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ))
  (C : Matrix (Fin r) (Fin r) (PadicAlgCl ℓ) → Matrix (Fin r) (Fin r) (PadicAlgCl ℓ) → ℕ → Prop),
  (∀ (T : GL (Fin r) (PadicAlgCl ℓ)) Φ N q, C Φ N q → C (T.val * Φ * T⁻¹.val) (T.val * N * T⁻¹.val) q) →
  (∀ v, (∃ V, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R v V) ∧ ∀ V, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R v V → ∀ Φ : (WeilDeligneTheory.ptV F v).W, WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P Φ = -1 →
    C (V.ρ Φ) V.N (Ideal.absNorm v.asIdeal)) → AtEveryPrime R C

end MainClauses.ArithmeticGeometry.WeightMonodromyEveryPrime
