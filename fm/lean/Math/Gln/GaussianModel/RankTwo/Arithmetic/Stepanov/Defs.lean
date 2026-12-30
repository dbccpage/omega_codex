import Gln.GaussianModel.MaassForms.RemoteFields.Depth.Defs
import Gln.GaussianModel.RankTwo.Square.ModerateSize.Defs

noncomputable section
namespace RankTwoForms.Arithmetic
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Maass Filter Topology MeasureTheory Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] (P : SubField L) {ι : Type} [Finite ι]

def Stepanov.weights (σ : ℝ) : Measure (PrimePlace L) :=
  ∑ p ∈ primesIn 2 (σ - 2), (volume.withDensity fun v => .ofReal (Q.unit (p, v) / (2 * p))).map (Prod.mk p)

structure Legs where
  𝒰 : Ultrafilter ℕ
  σ : ℕ → LogLeg
  D : ℕ → ℝ
  tendsto : Tendsto D 𝒰 atTop
  moderate : ∀ ε > 0, ∀ᶠ n in 𝒰, D n ≤ exp (ε * (σ n).1)

namespace Legs
variable (Λ : Legs)

structure IsFar (Z : ℕ → L.Sub ι) : Prop where
  bdl (n) : Bdl (Z n)
  low : ∀ ε > 0, ∀ᶠ n in Λ.𝒰, ht (Z n) ≤ ε * (Λ.D n * exp (Λ.σ n).1)

def Stacks : Prop :=
  ∀ (α β : Type) [Finite α] [Finite β] (Y : α → ℕ → L.Sub Unit) (Z : β → ℕ → L.Sub Unit) (T : α → Set Site) (S : Set Site), S.Countable →
    (∀ a, T a ⊆ S) → (∀ a n, On (T a) (Y a n)) → (∀ a, ∃ A, Q.Rational P Λ.𝒰 (fun n => (Λ.σ n).1) A ∧ (ulim Λ.𝒰 fun n => A n (posn (Λ.σ n))) = ulim Λ.𝒰 (Y a)) →
    (∀ b, Λ.IsFar (Z b)) → ∀ ε > 0, ∃ V : α → (FieldUltrapower Λ.𝒰 L).Sub Unit, ∀ a,
      (∃ A, Q.Rational P Λ.𝒰 (fun n => (Λ.σ n).1) A ∧ (ulim Λ.𝒰 fun n => A n (posn (Λ.σ n))) = V a) ∧ (∃ B, Λ.IsFar B ∧ ulim Λ.𝒰 B = V a) ∧ On (T a ∪ Sᶜ) (V a) ∧
      |rk (V a) - rk (ulim Λ.𝒰 (Y a))| ≤ ε ∧
      (∀ (g : Equiv.Perm Site) a', (∀ s ∉ S, g s = s) → perm g (ulim Λ.𝒰 (Y a)) ≤ ulim Λ.𝒰 (Y a') → exc (perm g (V a)) (V a') ≤ ε) ∧
      ∀ b, ∀ h > 0, ∀ᶠ n in Λ.𝒰,
        ∫ x, Remote.meetAt x.2 (h * (Λ.D n * Q.unit x)) (Y a n) (Z b n) ∂Stepanov.weights Q (Λ.σ n).1 ≤ rk (V a ⊓ ulim Λ.𝒰 (Z b)) + ε

end Legs
end RankTwoForms.Arithmetic
