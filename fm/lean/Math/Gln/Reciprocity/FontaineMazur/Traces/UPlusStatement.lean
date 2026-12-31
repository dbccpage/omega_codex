import Gln.Reciprocity.FontaineMazur.Traces.Model
import Gln.Reciprocity.FontaineMazur.Primes.Frobenius

open Finset NumberField
open scoped BigOperators

namespace FontaineMazurTheory.Traces

def UPlus : Prop :=
  ∃ C : ℕ, ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] (first : ℕ) (γ : ℝ),
    C ≤ first → (∀ p ∈ Primes.ramified F, p < first) → 2 ≤ γ → first ≤ γ → logRootDiscr F ≤ γ →
    ∃ (M : Model) (φ : ∀ p, M.Place p → Gal(F/ℚ)),
      (∀ p : ℕ, p.Prime → first ≤ p → ∀ f : Gal(F/ℚ) → ℝ,
        𝔼 v, f (φ p v) = ∑ g, Primes.law F p g * f g) ∧
      ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (act : Gal(F/ℚ) →* Equiv.Perm Ω) (x : M.Point Ω),
        M.IsMark x → M.HasFibres C first γ (fun p v => act (φ p v)) x

end FontaineMazurTheory.Traces
