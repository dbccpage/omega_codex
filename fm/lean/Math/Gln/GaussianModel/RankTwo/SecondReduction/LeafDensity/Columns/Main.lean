import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Columns.LongColumnBound
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Columns.TypicalPrime

namespace RankTwoForms.Integers.Dense
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Columns

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] [ValuedLimits] [HasCopies L] {W : AllFields τ L} (Λ : Planes.Levels W) (Y : Coordinate W)
  {Θ : Theta L} (Q : Square Θ) [Q.Crossings] [Q.Pointwise] [Q.Taylor] [Q.HasMembers Y] [Points.Levels.Reciprocal Θ Y.toRules]

include Q in
theorem typical_longColumns (same : ∀ p, Θ.primes.div p = W.primes.div p) : ∀ᶠ F in typicalFar W, ∀ [Far.Principal F] {α : Type} [Fintype α] {p : α → Equiv.Perm Site},
    (Pairwise fun a b => Disjoint (p a '' Y.sites) (p b '' Y.sites)) → (∀ a, Disjoint Λ.sites (p a '' Y.sites)) → ∀ m,
      LongColumns Λ (plain F Y.toRules p m) (1 / 2 ^ Fintype.card α) :=
  (typical_mirrors Λ Y same Q).mono fun _ h _ _ _ _ d o m => (h ⟨d, o⟩ m).longColumns (isPlain_plain d o _) (isPlain_plain d o _)

end RankTwoForms.Integers.Dense
