import Gln.Reciprocity.FontaineMazur.Traces.Galois.Inertia

open NumberField Filter

namespace FontaineMazurTheory.DeRham

def AreSmallIntegers {k : Type} [Field k] (a : ℕ → k) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (ι : E →+* k) (exceptions : Set ℕ),
    (∃ c < (1 : ℝ), ∀ᶠ X : ℝ in atTop, ({p ∈ exceptions | (p : ℝ) ≤ X}.ncard : ℝ) ≤ X ^ c) ∧
    ∀ ε > (0 : ℝ), ∀ᶠ p : ℕ in atTop, p.Prime → p ∉ exceptions →
      ∃ b : 𝓞 E, ι b = a p ∧ house (b : E) ≤ Real.exp ((p : ℝ) ^ ε)

variable {Ω n : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [Fintype n] [DecidableEq n] {ℓ : ℕ}
  [Fact ℓ.Prime] (M : Gal(Ω/ℚ) →* Matrix n n ℤ_[ℓ])

structure HasIntegralTraces : Prop where
  continuous : Continuous M
  unramified : ∃ first, Traces.Galois.UnramifiedFrom first M.ker
  traces : AreSmallIntegers fun p => ((M (Primes.frob Ω p)).trace : ℚ_[ℓ])

structure HasIntegralTwist : Prop where
  continuous : Continuous M
  unramified : ∃ first, Traces.Galois.UnramifiedFrom first M.ker
  traces : ∃ t : ℕ, AreSmallIntegers fun p => (p : ℚ_[ℓ]) ^ t * ((M (Primes.frob Ω p)).trace : ℚ_[ℓ])

def IsCoefficient {K : Type} [Field K] [NumberField K] [Algebra K Ω] (f : Gal(Ω/K) → PadicAlgCl ℓ) : Prop :=
  f ∈ Submodule.span (PadicAlgCl ℓ) (Set.range fun (a : n × n) (g : Gal(Ω/K)) =>
    algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (M (AlgEquiv.restrictScalarsHom ℚ g) a.1 a.2))

end FontaineMazurTheory.DeRham
