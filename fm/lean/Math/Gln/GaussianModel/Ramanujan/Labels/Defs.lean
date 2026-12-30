import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Group.Action
import Mathlib.Data.Matrix.Basic

namespace RamanujanBound

structure Coords {Γ Ω G : Type} [SMul Γ Ω] [MeasurableSpace Ω] [Monoid G] (a : Γ → Ω → G) (F : Type) [NormedField F] where
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  ρ : G →* Matrix ι ι ℚ
  u : Ω → ι → F
  measurable (i) : @Measurable Ω F _ (borel F) (u · i)
  smul (γ ω i) : u (γ • ω) i = ∑ j, (ρ (a γ ω) i j : F) * u ω j

attribute [instance] Coords.fintype Coords.decEq

structure AdelicCoords (Γ Ω : Type) [Group Γ] [MulAction Γ Ω] [MeasurableSpace Ω] where
  G : Type
  [group : Group G]
  [countable : Countable G]
  a : Γ → Ω → G
  measurable (γ g) : MeasurableSet {ω | a γ ω = g}
  cocycle (γ δ ω) : a (γ * δ) ω = a γ (δ • ω) * a δ ω
  real : Coords a ℝ
  adic (ℓ : ℕ) [Fact ℓ.Prime] : Coords a ℚ_[ℓ]
  integral (g) : ∃ n, ∀ (ℓ : ℕ) [Fact ℓ.Prime], n ≤ ℓ → ∀ i j, ‖((adic ℓ).ρ g i j : ℚ_[ℓ])‖ ≤ 1

attribute [instance] AdelicCoords.group AdelicCoords.countable

class IsAdelic (Γ Ω : Type) [Group Γ] [MulAction Γ Ω] [MeasurableSpace Ω] : Prop extends StandardBorelSpace Ω, MeasurableConstSMul Γ Ω where
  out : ∃ c : AdelicCoords Γ Ω, ∀ ω ω', c.real.u ω = c.real.u ω' → (∀ (ℓ : ℕ) [Fact ℓ.Prime], (c.adic ℓ).u ω = (c.adic ℓ).u ω') → ω = ω'

end RamanujanBound
