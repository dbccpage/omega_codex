import Gln.GaussianModel.Foundations.Integers.Basic
import Gln.GaussianModel.Foundations.Integers.FinitenessCriterion.Defs

noncomputable section
namespace GaussianFoundations.Integers
open Filter Topology Galois

class PrimeNumbers : Prop where
  out (f : ℝ → ℝ) : Continuous f → HasCompactSupport f →
    Tendsto (fun t => ∑' p : Nat.Primes, Real.log p / p * f (Real.log p - t)) atTop (𝓝 (∫ t, f t))

class CodeSymmetries : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (θ : Classes D Z) {ι : Type} [Finite ι]
    {A : Z → L.Sub ι} : θ.IsCode A → ∃ (Z' : Flow) (i : Z' →ₜ* Z) (ρ : Acts Z' (fieldOf A)) (θ' : Classes D Z'),
      Function.Injective i ∧ (∀ u, Z.pos (i u) = Z'.pos u) ∧ Set.range i = symmetries A ∧ (∀ u z, ρ u (A z) = A (z * i u)) ∧
      θ'.given = θ.given ∧ θ'.length = θ.length ∧ (∀ ε > 0, HoldsForMostPlaces D fun x => x ∈ θ.given → dist (i (θ'.cls x)) (θ.cls x) ≤ ε) ∧
      ∀ (κ : Type) [Finite κ] (B : L.Sub κ), fieldOf A B → θ'.IsCode fun u => ρ u B

class LowTwists : Prop where
  closure {L : Lin} [World L] [HasCopies L] (Θ : Theta L) : Above Θ .line → ∃ N, IsClosure Θ.field N
  heights {L : Lin} [World L] [HasCopies L] {Θ : Theta L} {Z : Flow} (N : Cover Θ Z) {B : L.Sub Unit} {ε : ℝ} : N.field B → 0 < ε →
    ∃ A, N.field A ∧ dist B A < ε ∧ FiniteHeight fun u => N.act u A

class Rigidity : Prop where
  out {L : Lin} [World L] [HasCopies L] {Θ : Theta L} {Z : Flow} (N : Cover Θ Z) (τ : PartialFieldEmb Θ.field L) :
    (∀ (ι : Type) [Finite ι] (X : L.Sub ι), Neutral X → τ X = X) → (∀ t, N.field (τ (Θ.A t))) → ∃ s, ∀ t, τ (Θ.A t) = Θ.A (t + s)

class Interpolation : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : Theta L} (F : Above Θ .line) (θ : Classes Θ.primes .line) :
    (∀ (ι : Type) [Finite ι] (B : L.Sub ι), F.field B → θ.IsCode fun u => F.act u B) → FiniteDegreeCondition Θ.field F.field ∧ SeparabilityCondition Θ.field F.field

class RationalDivisors : Prop where
  out {L : Lin} [World L] [HasCopies L] {Θ : Theta L} {Z : Flow} [Finite Z.ker] (N : Cover Θ Z) {F : SubField L} : constants L < F → F ≤ N.field →
    (∀ (ι : Type) [Finite ι] (t) (X : L.Sub ι), F X → F (N.act (Z.real t) X)) → FiniteDegreeCondition F N.field ∧ SeparabilityCondition F N.field

end GaussianFoundations.Integers
