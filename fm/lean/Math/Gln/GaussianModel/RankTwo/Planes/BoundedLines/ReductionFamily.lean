import Gln.GaussianModel.Foundations.Defs.TensorSubobjectAxioms

namespace RankTwoForms.Planes
open GaussianFoundations Lin.Sub
variable {L : Lin} [World L] {J : Type} {Λ : J → Lin} [∀ j, Ranked (Λ j)]

structure Liouville (S : Finset J) (Δ : J → ℝ) (φ : ∀ j, Spec L (Λ j)) : Prop where
  nonneg : ∀ j ∈ S, 0 ≤ Δ j
  rk_perm : ∀ j ∈ S, ∀ {ι κ : Type} [Finite ι] [Finite κ] (g) (f : Mat ι κ) (X : L.Sub ι), rk ((φ j (perm g X)).map f) = rk ((φ j X).map f)
  sum_le {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub ι} : Bdl X →
    ∑ j ∈ S, Δ j * (rk (X.map f) - rk ((φ j X).map f)) ≤ ht X - ht (X ⊓ ker f) - ht (X.map f)

end RankTwoForms.Planes
