import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Algebra

noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language HomologicalComplex

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R]

def IsExact [Module ℝ G] (A : Rich 𝔸) (h : G) (M : GrMod 𝒜 (ModuleCat.{0} R)) : Prop := ∀ ⦃g⦄, IsAmple A g → ∃ 𝔸' : Axes 𝒜 r, 𝔸'.h = g ∧ 𝔸.NoZero (.range 𝔸'.x) ∧
  ∀ ⦃a⦄, Dom A h a → Dom A h (a + (r + 1) • g) → Summit.Model.IsExactAt 𝔸' M a

variable [BigLength R]

variable (𝔸) in
structure Rounding (Δ : Set G) (M : GrMod 𝒜 (ModuleCat.{0} R)) where
  K : GradedComplex 𝒜 R
  fin : isFin _ ((𝔸.Q R).obj K)
  saturated : ∀ a ∈ Δ, 𝔸.Saturated K a
  acyclic : ∀ a ∈ Δ, ∀ j ≠ 0, IsZero ((K.homology j).obj a)
  π : K.homology 0 ⟶ M
  iso : ∀ a ∈ Δ, IsIso (π.app a)

abbrev Rounding.cx {Δ : Set G} {M : GrMod 𝒜 (ModuleCat.{0} R)} (L : Rounding 𝔸 Δ M) : 𝔸.Mod R := ⟨_, L.fin⟩

structure Seed (M : GrMod 𝒜 (ModuleCat.{0} R)) (a b g : G) (η : ℝ) where
  (Z W : GrMod 𝒜 (ModuleCat.{0} R))
  k : ℕ
  γ : Fin k → (Z ⟶ W)
  z : Fin k → Subring.center B
  u : Bool → (W ⟶ M)
  graph : elen (W.obj b) ≤ elen (M.obj b) + .ofReal η
  pair : elen (Z.obj b) ≤ 2 * elen (M.obj (b + g)) + .ofReal η
  first : ∃ l, elen (M.obj a) ≤ erank ((γ l ≫ u true).app a) + .ofReal η
  onto : letI f c := ∑ l, (γ l ≫ u c).app a ≫ M.act a (a + g) (z l); 2 * elen (M.obj (a + g)) ≤ erank (biprod.lift (f true) (f false)) + .ofReal η

end FormsAsCovers.Summit.Transport
