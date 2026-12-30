import Gln.GaussianModel.Foundations.Statement.RiemannHypothesisMotives
import Gln.GaussianModel.Foundations.Statement.SlidingFunctions

namespace GaussianFoundations.SlidingFunctions.Consequences
open GaussianFoundations.Motives Filter MeasureTheory
open Integers (placesOver Cover)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {F : Frobenii Θ.primes} {Z Z' : Flow} {ℓ : ℕ} [Fact ℓ.Prime]

def commonKernel (T : Frobenius Θ.primes Z) (ι : ℚ_[ℓ] →+* ℂ) : Set Z :=
  {z | ∃ g : T.above ⊥, g = z ∧ ∀ (S : SlidingFunctions.System ⊥ ℓ) (U : Motive S ι) (w π), T.Realises U w π → π g = 1}

structure IsQuotient (ι : ℚ_[ℓ] →+* ℂ) (N : Cover Θ Z') (𝒢 : Lift Z'.ker) (E : Extension Θ F Z) (q : Onto Z Z') : Prop where
  restriction : Restriction E.toCover N q
  kernel (z) : q z = 1 ↔ z ∈ commonKernel E.toFrobenius ι
  galois (z) (g : Z'.ker) : q z = g → 𝒢.galois g = E.galois z
  trace {S : SlidingFunctions.System ⊥ ℓ} {U : Motive S ι} {w π} {π' : 𝒢.above ⊥ →ₜ* Matrix.unitaryGroup (Fin U.d) ℂ} :
    E.Realises U w π → 𝒢.Matches U.ρ π' → ∀ g g', q g.1 = g'.1.1 → (π' g').1.trace = (π g).1.trace

variable (F) in
structure IsFieldOfMotives (ι : ℚ_[ℓ] →+* ℂ) (N : Cover Θ Z') (𝒢 : Lift Z'.ker) : Prop where
  group : 𝒢.IsOneGroup ι
  frobenius {Y : Flow} (q : Onto Z' Y) : Y.Lie → ∀ᶠ p : Nat.Primes in cofinite, ∀ᵐ v ∂placesOver Θ.primes p,
    (∃ θ ∈ N.act.periods v, Z'.pos θ = Real.log p) ∧ ∀ θ ∈ N.act.periods v, Z'.pos θ = Real.log p → IsConj (q θ) (q (Z'.real (Real.log p) * 𝒢.frob p))
  unique {Z : Flow} (E : Extension Θ F Z) : (∀ (S : SlidingFunctions.System ⊥ ℓ) (U : Motive S ι), ∃ w π, E.Realises U w π) → ∃ q, IsQuotient ι N 𝒢 E q

variable (Θ F) in
def HasFieldsOfMotives : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ), ∃ (Z : Flow) (N : Cover Θ Z) (𝒢 : Lift Z.ker), IsFieldOfMotives F ι N 𝒢

def FieldOfMotives : Prop := ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L) (Θ : Integers.Theta L) (F : Frobenii Θ.primes),
  Integers.Large L ∧ Appendix Θ F ∧ (∃ (Z : Flow) (E : Extension Θ F Z), E.Theorems) ∧ HasFieldsOfMotives Θ F

end GaussianFoundations.SlidingFunctions.Consequences
