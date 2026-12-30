import Gln.GaussianModel.RationalPoints.Construction.Plane.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction.Plane
open Matrix
variable {I C : Type*} [Fintype I] [Preorder C] (m : Side → ℝ)

variable (I) in
abbrev Mats := Side → Matrix I I ℝ

def Mats.Pos (X : Mats I) : Prop := ∀ σ, (X σ).PosSemidef

def outerProductOnSide (σ : Side) (s t : I → ℝ) : Mats I := Pi.single σ (vecMulVec s t)

def value (X g : Mats I) : ℝ := ∑ σ, (g σ * X σ).trace

def second (μ : Mixture (Mats I)) (X X' : Mats I) : ℝ := μ.eval fun g => value X g * value X' g

def bracket (μ : Mixture (Mats I)) (X X' : Mats I) : ℝ := μ.eval fun g => ∑ σ, (g σ * X σ * g σ * X' σ).trace / m σ

variable (I C) in
structure System where
  m_pos (σ) : 0 < m σ
  heat : C → Mats I → ℝ
  law : C → Mixture (Mats I)
  base : Mixture (Mats I)
  err : Mixture (Mats I)
  law_symm (c) : ∀ g ∈ (law c).support, ∀ σ, (g σ).IsSymm
  base_symm : ∀ g ∈ base.support, ∀ σ, (g σ).IsSymm
  err_pos : ∀ g ∈ err.support, g.Pos
  continuous (c) : ContinuousOn (heat c) {X | X.Pos}
  instabilitySmul (c X) {t : ℝ} : 0 ≤ t → heat c (t • X) = t ^ 2 * heat c X
  sqrt_subadditive (c) {X X' : Mats I} : X.Pos → X'.Pos → √(heat c (X + X')) ≤ √(heat c X) + √(heat c X')
  instabilityMono {c c'} {X : Mats I} : c ≤ c' → X.Pos → heat c X ≤ heat c' X
  second_mono {c c'} (X) : c ≤ c' → second (law c) X X ≤ second (law c') X X
  law_le (c) {X : Mats I} : X.Pos → second (law c) X X ≤ heat c X
  base_le (c) {X : Mats I} : X.Pos → second base X X ≤ heat c X
  bogomolov (c) {X X' : Mats I} : X.Pos → X'.Pos →
    let β Y := second base X' Y - bracket m base X' Y + bracket m (law c) X' Y - second err X' Y
    heat c X + 2 * β X + β X' ≤ heat c (X + X')
  settle (c) {X' : Mats I} {ε : ℝ} : X'.Pos → 0 < ε → ∃ c' ≥ c, heat c' X' ≤ heat c X' + ε ∧ ∀ X : Mats I, X.Pos →
    √(heat c X' - second (law c) X' X') ≤
      √(heat c X - second (law c) X X) + √(second (law c') (X' - X) (X' - X) - second (law c) (X' - X) (X' - X)) + ε

namespace System
variable {m} (Y : System I C m)

def loss (c : C) (s : I → ℝ) : ℝ := ∑ σ, let X := outerProductOnSide σ s s
  (Y.heat c X - second (Y.law c) X X) + (Y.heat c X - second Y.base X X) + second Y.err X X

end System
end GaussianFoundations.Points.Construction.Plane
