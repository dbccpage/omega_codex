import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Conversion.FromTupleRows

namespace FormsAsCovers.Summit.Robustness.Compare

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Set
open Transport (ground)
open Products.Rough (dm)

variable {P K : Type} [Grand.Limit.Divisors P] [OpField K] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {M : RamanujanBound.GrMod (X.self.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {n : Deg H → ℕ}

structure BaseSurjectionDatum (ι : ∀ a, M.obj a →ₗ[Kᵐᵒᵖ] Fin (n a) → K) (N : Bool → ∀ a, Submodule Kᵐᵒᵖ (M.obj a)) (U : ∀ a, Submodule Kᵐᵒᵖ (M.obj a)) (T : Set (Deg H)) (O : Order X H)
    (V : Deg H → ∀ b, Submodule Kᵐᵒᵖ (M.obj b)) : Prop where
  row : ∀ a ∈ T, ∀ x > (0 : ℝ), ∀ b, a + x • O.Z = b → LiesOn (.range TestsBoundedBy.odd ∪ TestsBoundedBy.even '' O.taken) ((V a b).map (ι b)) ∧ N true b ⊓ N false b ≤ V a b ∧ dm (V a b) = dm (U a) ∧
    ∀ η, IsNearIsoToQuotients ⊤ (U a) (N · a) η → IsNearIsoToQuotients ⊤ (V a b) (N · b) η
  exact : ∀ a ∈ T, ∀ a' ∈ T, Covers.Cvx (a' - a) → ∀ s ∈ X.self.all.sec ↑(a' - a), ∀ x > (0 : ℝ), ∀ b b', a + x • O.Z = b → a' + x • O.Z = b' →
    Rk ((V a b).map (hit M b b' s)) (V a' b') ≤ Rk ((U a).map (hit M a a' s)) (U a')
  base : ∀ a ∈ T, ∀ x > (0 : ℝ), ∀ y ≥ (0 : ℝ), ∀ b b', a + x • O.Z = b → b + y • O.Z = b' → ∀ δ > 0, ∀ θ > 0, ∀ᶠ f in comap (ground X.self) (X.self.nearby ↑(y • O.Z)),
    f ∈ O.base → Lies O.takenᶜ f → Leaks O.p δ θ (ground X.self f) (V a b) (V a b')

end FormsAsCovers.Summit.Robustness.Compare
