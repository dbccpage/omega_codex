import Gln.GaussianModel.Foundations.Integers.Basic
import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.Defs

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter
open Maass.Legs (CoverPoint)

variable {L L' : Lin} [World L] [World L'] {Θ : Integers.Theta L} {Θ' : Integers.Theta L'} {Z Z' : Flow}

def IsAbsolute (N : Cover Θ Z) : Prop := IsClosure Θ.field N.field

structure IsFrobenius (N : Cover Θ Z) (p : Nat.Primes) (z : Z) : Prop where
  pos : Z.pos z = Real.log p
  point : ∃ (Ω : Lin) (_ : Tensor Ω) (x : CoverPoint N Ω), z ∈ x.periods ∧ Z.HasLength x.periods (Real.log p)

structure IsMorphism (N' : Cover Θ' Z') (N : Cover Θ Z) (f : Z' →ₜ* Z) : Prop where
  pos (z) : Z.pos (f z) = Z'.pos z
  frobenius {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (π : Z →ₜ* H) : NoSmallSubgroups H →
    ∀ᶠ p in cofinite, ∀ z z', IsFrobenius N p z → IsFrobenius N' p z' → ∃ g, π (f z') = π (g * z * g⁻¹)

def SameGroup (Θ : Integers.Theta L) (Θ' : Integers.Theta L') : Prop :=
  ∀ ⦃Z Z' : Flow⦄ ⦃N : Cover Θ Z⦄ ⦃N' : Cover Θ' Z'⦄, IsAbsolute N → IsAbsolute N' → ∃ e : Z ≃ₜ* Z', IsMorphism N N' e

end LanglandsGroupTheory
