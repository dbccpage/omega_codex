import Gln.Reciprocity.FontaineMazur.Local.Parameters.EulerFactors
import Gln.Reciprocity.FontaineMazur.Automorphy.Completion.LocalTerms

noncomputable section

open MeasureTheory Filter FontaineMazurTheory.Automorphy.Completion

namespace FontaineMazurTheory.Local.Parameters.Parameter

variable {Ω : Type} [Field Ω] [CharZero Ω] {𝔔 : ∀ p, PrimeAbove Ω p} (P : Parameter 𝔔)

def realTerm (u : ℝ) : ℂ := (P.gamma.map fun μ => Complex.exp (-μ * u)).sum

structure Shows {K : Type} [Group K] [SheetGroup K] (law : Cover.FrobeniusLaw K) (χ : K → ℂ) : Prop extends IsCharacter χ where
  eq : ∀ᶠ p : Nat.Primes in cofinite, ∀ j, ∫ k, χ (k ^ j) ∂law.measure p = P.powerSum p j

end FontaineMazurTheory.Local.Parameters.Parameter
