import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Relations.BaseTransport

namespace FormsAsCovers.Summit.Robustness.Compare

open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms
open Products.Rough (dm)

variable {P K : Type} [Grand.Limit.Divisors P] [OpField K] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex}

variable (X H) in
structure Wish (J : Type) where
  (rows steps : Finset (Deg H))
  poles : Set (Deg H)
  letter : J → Deg H × Deg H × X.self.Ring

open Pointwise in
def Wish.all {J} (w : Wish X H J) : Set (Deg H) := ↑w.rows + w.poles

structure Facts {J} (w : Wish X H J) {M : RamanujanBound.GrMod (X.self.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {W : Bool → _} (g : ∀ j, M ⟶ W j) (U : ∀ a, Submodule Kᵐᵒᵖ (M.obj a)) (m η : ℝ) : Prop where
  onto (j a : _) : Function.Surjective ((g j).app a).hom
  windows : ∀ u ∈ w.steps, ∃ x : Fin (d + 1) → Subring.center X.self.Ring, (∀ i, (x i).1 ∈ X.self.all.sec u) ∧ ∀ j, ∀ a ∈ w.rows, Link.kos Rk (W j) (X.self.all.cen u <| x ·) u a ≤ .ofReal η
  size (j : Bool) : ∀ a ∈ w.rows, dm (⊤ : Submodule Kᵐᵒᵖ ((W j).obj a)) ≤ m
  fills (G : Products.GradedSubmodules M) : ∀ u ∈ w.steps, ∀ a ∈ w.rows, letI gap b := Rk ⊤ (G.1 b ⊔ ((g true).app b).hom.ker ⊓ ((g false).app b).hom.ker)
    gap (a + (d + 1) • u) ≤ .ofReal η + (d + 1) * gap (a + d • u)
  ties : ∀ a ∈ w.all, IsNearIsoToQuotients ⊤ (U a) (fun j => ((g j).app a).hom.ker) (.ofReal η)
  exact (i : J) : letI s := w.letter i; Rk ((U s.1).map (hit M s.1 s.2.1 s.2.2)) (U s.2.1) ≤ .ofReal η

end FormsAsCovers.Summit.Robustness.Compare
