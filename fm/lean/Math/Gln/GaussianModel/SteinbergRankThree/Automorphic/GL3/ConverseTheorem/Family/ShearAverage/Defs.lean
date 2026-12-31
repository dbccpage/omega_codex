import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Defs

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory Matrix

variable {k : Type} [Field k] [NumberField k] {n r m : ℕ}

structure IsCompactWhittaker (ψ : AddChar (Adele k) Circle) (F : G k n → ℂ) : Prop where
  whittaker : IsWhittaker ψ F
  continuous : Continuous F
  compact : CompactMod (Uni k n) F

variable (k) in
def adeleCell : Set (Adele k) := Classical.epsilon fun s =>
  MeasurableSet s ∧ IsCompact (closure s) ∧ ∀ x, ∃! a : k, principal k a + x ∈ s

variable (k) in
def cellMeasure (m r : ℕ) : Measure (Fin m → Fin r → Adele k) :=
  ProbabilityTheory.cond volume {y | ∀ i j, y i j ∈ adeleCell k}

variable (k n) in
def intBox : Set (G k n) := {g | ∀ i j, IsInt (g i j) ∧ ‖(g i j).1‖ ≤ 2}

variable (k n) in
def quotSupp (y : ℝ) : Set (G k n) := {g | (∃ u ∈ Uni k n, u * g ∈ intBox k n) ∧ Real.exp (-y) ≤ absDet g}

variable (k n) in
def heightLE (R : ℝ) : Set (G k n) := {g | ∃ M : ℕ, 0 < M ∧ M ≤ R ∧ ∀ i j,
  IsInt ((M : Adele k) * g i j) ∧ IsInt ((M : Adele k) * (g⁻¹ : G k n) i j) ∧ ‖(g i j).1‖ ≤ R ∧ ‖((g⁻¹ : G k n) i j).1‖ ≤ R}

structure IsFramed (y : ℝ) (h : G k r) (z : Fin r → Adele k) (g : G k (m + 1)) : Prop where
  nonneg : 0 ≤ y
  row (j) : IsInt (z j) ∧ ‖(z j).1‖ ≤ 2
  lastRow (j) : IsInt (g (Fin.last m) j) ∧ ‖(g (Fin.last m) j).1‖ ≤ 2
  le_absDet : Real.exp (-y) ≤ absDet h * absDet g
  absDet_le : absDet h * absDet g ≤ 4 ^ (r + (m + 1))
  quotient : ∃ u ∈ Uni k (m + 1), u * g ∈ intBox k (m + 1)
  sub : ∃ γ ∈ global k r, ∃ a ∈ intBox k r, γ * h * a ∈ supp k r y

end AutomorphicGLn.Family
