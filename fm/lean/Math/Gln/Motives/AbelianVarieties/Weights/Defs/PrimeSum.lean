import Gln.Motives.Weights.Statement

namespace Weights
open Weights.Statement Filter Polynomial

def PrimeSumTheorem (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] (d w : ℕ) (Q : Place K → M[X])
    (ρ : Reps ℓ K M d) (S : Finset (Place K)), IsSystem Q ρ → HasWeight Q S w →
    ∃ m : ℕ, (∀ ι, m = if Even w then multiplicityOf (ρ ι) (χPow ℓ (w / 2 : ℕ)) else 0) ∧ ∀ e : M →+* ℂ,
      ∃ C : ℕ, (fun x : ℝ => (∑ᶠ (v : Place K) (_ : ResidueFieldSize v ≤ x),
          (rootsIn e (Q v)).sum * (Real.log (ResidueFieldSize v) / (ResidueFieldSize v : ℝ) ^ (w / 2 : ℝ) : ℝ)) - m * x)
        =O[atTop] fun x : ℝ => √x * Real.log x ^ C

def TraceSumTheorem (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] (w : ℕ) (a : Place K → M)
    (V : (M →+* PadicAlgCl ℓ) → Type) [∀ ι, AddCommGroup (V ι)] [∀ ι, Module (PadicAlgCl ℓ) (V ι)]
    [∀ ι, FiniteDimensional (PadicAlgCl ℓ) (V ι)] (ρ : ∀ ι, Representation (PadicAlgCl ℓ) (NumberFieldGaloisGroup K) (V ι)),
    (∀ ι, IsNumberFieldGaloisRepresentation (ρ ι)) →
    (∀ ι, ∀ᶠ v in cofinite, ∀ σ, IsFrobeniusAt v σ → LinearMap.trace _ _ (ρ ι σ) = ι (a v)) →
    (∃ C : ℝ, ∀ᶠ v in cofinite, IsIntegral ℤ (a v) ∧ ∀ e : M →+* ℂ, ‖e (a v)‖ ≤ C * (ResidueFieldSize v : ℝ) ^ (w / 2 : ℝ)) →
    ∃ m : ℕ, (∀ ι, m = if Even w then multiplicityOf (ρ ι) (χPow ℓ (w / 2 : ℕ)) else 0) ∧ ∀ e : M →+* ℂ,
      ∃ C : ℕ, (fun x : ℝ => (∑ᶠ (v : Place K) (_ : ResidueFieldSize v ≤ x),
          e (a v) * (Real.log (ResidueFieldSize v) / (ResidueFieldSize v : ℝ) ^ (w / 2 : ℝ) : ℝ)) - m * x)
        =O[atTop] fun x : ℝ => √x * Real.log x ^ C

end Weights
