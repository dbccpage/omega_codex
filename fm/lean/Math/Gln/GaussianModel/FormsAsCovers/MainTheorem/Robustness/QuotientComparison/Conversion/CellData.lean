import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Comparison.LatticeQuotients

namespace FormsAsCovers.Summit.Robustness.Compare

open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Values Set
open Grand.Limit (Divisors)
open Transport (fixed ground IsAmple)
open RamanujanBound (GrMod)
open Products.Rough (ex dm)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex}

variable (X H) in
structure Order where
  (k p Z : Deg H)
  ample : IsAmple (X.self.all.rich H) k
  first : Finset (Deg H)
  𝒵 : Set (Deg H)
  taken : Set Site
  base : Set X.F
  letters : Set (Deg H × X.F)
  units : Set (Deg H × X.F)

def Order.rows (O : Order X H) : Set (Deg H) := image2 (· + · • O.Z) O.first (Icc (0 : ℝ) 1)

structure LatticeWithQuotients (O : Order X H) (𝕋 : Summit.Near.EvenSiteBaseChange X.self) (W : Bool → GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)) (C η θ : ℝ) where
  Γ : Bed H 𝕋
  M : GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)
  ι (a : Deg H) : M.obj a →ₗ[𝕋.base.Cᵐᵒᵖ] Fin (Γ.n a) → 𝕋.base.C
  of : Γ.R.IsRowMatrixModel M ι
  g (j : Bool) : M ⟶ W j
  U (a : Deg H) : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a)
  w : Fin (d + 1) → Subring.center X.self.Ring
  lies (a : Deg H) : LiesOn (.range TestsBoundedBy.odd ∪ TestsBoundedBy.even '' O.taken) ((U a).map (ι a))
  sides (j : Bool) : ∀ a ∈ O.rows, LiesOn (.range TestsBoundedBy.odd) (((g j).app a).hom.ker.map (ι a)) ∧ Link.kos Rk (W j) (axesOf O.ample w).cen O.k a ≤ .ofReal η ∧
    ex ⊤ (((Products.GradedSubmodules.gen (M := M) (a := O.k) ⊤).1 a).map ((g j).app a).hom) ≤ η ∧ C * dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((W j).obj a)) ≤ 1
  ties : ∀ a ∈ O.rows, IsNearIsoToQuotients ⊤ (U a) (fun j => ((g j).app a).hom.ker) (.ofReal η) ∧
    ∀ j, Rk ⊤ (U a ⊓ (Products.GradedSubmodules.gen (M := M) (a := O.k) ⊤).1 a ⊔ ((g j).app a).hom.ker) ≤ .ofReal η + .ofReal η
  kills (j : Bool) : ∀ a ∈ O.rows, ∀ z ∈ O.𝒵, (W j).act a (a + z) (X.self.all.of z 1) = 0
  units (j : Bool) {f : X.F} : ∀ a ∈ O.rows, ∀ b ∈ O.rows, (b - a, f) ∈ O.units → ex ⊤ ((W j).act a b (X.self.all.of (b - a) (fixed _ f))).hom.range ≤ η ∧
    dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((W j).obj a)) ≤ dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((W j).obj b)) + η
  letters {f : X.F} : ∀ a ∈ O.rows, ∀ b ∈ O.rows, (b - a, f) ∈ O.letters → RespectsRatios O.p θ (.ofReal η) (ground X.self f) (U a) (U b)
  base : ∀ a ∈ O.rows, ∀ x ≥ (0 : ℝ), a + x • O.Z ∈ O.rows → ∀ δ > 0, ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ f in comap (ground X.self) (X.self.nearby ↑(x • O.Z)),
    f ∈ O.base → Lies O.takenᶜ f → RespectsRatios O.p θ (.ofReal δ) (ground X.self f) (U a) (U (a + x • O.Z))

end FormsAsCovers.Summit.Robustness.Compare
