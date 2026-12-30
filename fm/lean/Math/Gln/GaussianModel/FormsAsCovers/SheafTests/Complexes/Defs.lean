import Gln.GaussianModel.AllRanks.Complexes.Devissage
import Mathlib.Geometry.Convex.Cone.Pointed

namespace FormsAsCovers.Tests
open RamanujanBound RamanujanBound.Axes
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} [Module ℝ G]

variable (𝔸) in
structure Ample where
  nef : PointedCone ℝ G
  mem : 𝔸.h ∈ nef
  absorbs (g : G) : ∃ c : ℝ, c • 𝔸.h - g ∈ nef
  sections {g} : g ∈ nef → ∃ s : Fin (r + 1) → Form 𝒜, (∀ i, (s i).g = g) ∧ 𝔸.NoZero (.range fun i => (s i).x)

variable (𝔸) in
structure Cox (P : Type) extends Ample 𝔸 where
  ord : G →ₗ[ℝ] P → ℝ
  injective : Function.Injective ord
  eqn : G → B
  eqn_mem {g} : 0 ≤ ord g → eqn g ∈ 𝒜 g
  central {g} : 0 ≤ ord g → ∀ y, Commute (eqn g) y
  eqn_zero : eqn 0 = 1
  eqn_add {g g'} : 0 ≤ ord g → 0 ≤ ord g' → eqn (g + g') = eqn g * eqn g'
  apart {g g'} : ord g ⊓ ord g' = 0 → 𝔸.NoZero {eqn g, eqn g'}

variable (𝔸) in
def RegularFrom (n₀ : ℕ) : Prop := ∀ n ≥ n₀, 𝔸.Good (Grand.selfMod 𝒜) (n • 𝔸.h)

end FormsAsCovers.Tests
