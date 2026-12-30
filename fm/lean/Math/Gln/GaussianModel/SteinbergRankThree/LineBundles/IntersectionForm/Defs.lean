import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.TameLines
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.BuildingVertices
import Gln.GaussianModel.SteinbergRankThree.Lamination.Space
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.InvariantMean

noncomputable section
namespace SteinbergRankThree.Bundles
open Half Lam Set Filter MeasureTheory

variable [Datum] {P Λ H : Type} [Leaf P] [Group Λ] [MulAction Λ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Λ H]

structure Line.NefFor (μ : Line P Λ H) (p : Polarisation P Λ) : Prop where
  nef : μ.Nef
  tame : μ.Tame p

theorem Line.NefFor.add {μ ν : Line P Λ H} {p} (a : μ.NefFor p) (b : ν.NefFor p) : (μ + ν).NefFor p := ⟨a.1.add b.1, a.2.add b.2⟩

structure IsTopForm (p : Polarisation P Λ) (A : Set (H × P)) (B : (H → P → ℝ) → Line P Λ H → Line P Λ H → ℝ) : Prop where
  swap {δ ε ν} : IsVertical Λ δ → IsVertical Λ ε → ν.Tame p → B δ (vert Λ ε) ν = B ε (vert Λ δ) ν
  comm {δ μ ν} : IsVertical Λ δ → μ.Tame p → ν.Tame p → B δ μ ν = B δ ν μ
  add {δ ε μ ν} : IsVertical Λ δ → IsVertical Λ ε → μ.Tame p → ν.Tame p → B (δ + ε) μ ν = B δ μ ν + B ε μ ν
  add_line {δ μ μ' ν} : IsVertical Λ δ → μ.Tame p → μ'.Tame p → ν.Tame p → B δ (μ + μ') ν = B δ μ ν + B δ μ' ν
  nonneg {δ μ ν} : IsVertical Λ δ → 0 ≤ δ → μ.NefFor p → ν.NefFor p → 0 ≤ B δ μ ν
  support {δ μ ν} : IsVertical Λ δ → 0 ≤ δ → (∀ p ∈ A, δ p.1 p.2 = 0) → μ.Tame p → ν.Tame p → B δ μ ν = 0
  trivial {δ μ ν} : IsVertical Λ δ → 0 ≤ δ → μ.TrivialOn p {x | 0 < δ x.1 x.2} → ν.Tame p → B δ μ ν = 0
  trivial₂ {δ ε ν} : IsVertical Λ δ → IsVertical Λ ε → 0 ≤ δ → 0 ≤ ε → ν.TrivialOn p {x | 0 < δ x.1 x.2 ∧ 0 < ε x.1 x.2} →
    B δ (vert Λ ε) ν = 0

def cornerForm (B : (H → P → ℝ) → Line P Λ H → Line P Λ H → ℝ) (a b c δ : H → P → ℝ) : ℝ :=
  B δ (vert Λ b) (vert Λ c) + B δ (vert Λ (a - a ⊓ b ⊓ c)) (vert Λ c) + B δ (vert Λ (a - a ⊓ b ⊓ c)) (vert Λ (b - a ⊓ b ⊓ c))

def typeHat (k : ZMod 3) : Hs → ℝ := Vertex.affine fun v => if v.type = k then 1 else 0

def centreHat : Hs → ℝ := typeHat 0 ⊓ typeHat 1 ⊓ typeHat 2

def NormLe (A : Set (H × P)) (L : (H → P → ℝ) →ₗ[ℝ] ℝ) (C : ℝ) : Prop := ∀ φ M, 0 ≤ M → (∀ p ∈ A, |φ p.1 p.2| ≤ M) → |L φ| ≤ C * M

end SteinbergRankThree.Bundles
