import Gln.GaussianModel.SteinbergRankThree.Generation.Defs
import Gln.GaussianModel.SteinbergRankThree.Generation.Nakayama.Main
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Defs

noncomputable section

namespace SteinbergRankThree.CoordinateGeneration
open Maass Half Lam Filter
open scoped NNReal

variable [Datum]

def cellGap (x : Point) (S : Set Gt) (g : G) (z : Hs) : ℝ≥0 := ∏ᶠ y ∈ cellPoints x S g, gap y z

structure Trial extends Plot where
  move : U → G
  V : Set Gt
  isOpen : IsOpen V
  bounded : IsCompact (closure V)
  sparse : Sparse graphSpread V
  wide : graphCostWidth < width
  profile : Profile 𝔾
  profile_le (v : Gt) : profile v ≤ V.indicator 1 v

def Trial.cell (t : Trial) (u : t.U) : Set Gt := {v | v * (G.toGt (t.move u))⁻¹ ∈ t.V}

abbrev Trial.test (t : Trial) (r : ℝ) : Test 𝔾 := ⟨t.U, fun u => G.toGt (t.move u), r * (t.width + 1), t.profile⟩

def Suffice {m : ℕ} (t : Fin m → Trial) (R₀ : ℕ) (E : Set Gt) (b : ℕ) : Prop :=
  ∃ C w c : ℕ, ∀ R T : ℕ, ∃ R', ∀ z ∈ region Hs R₀, ∀ 𝕜 : Coef, 𝕜.Has z → ∀ g : Factor m → G, ∃ I : Ideals (fun i => (t i).toPlot) 𝕜 C,
    (∀ i u, I.cell i u = cellGap (point z) ((t i).cell u) (g (some (.inl i)))) ∧
    (∀ i u y, I.graph i u (y none) (y (some (.inr i))) = graphGap none (some (.inr i)) ((t i).cell u) g y) ∧
    ∀ 𝓡 : Finset (Hs → ℝ≥0), (∀ ρ ∈ 𝓡, NefOn 𝕜 (region Hs R') ρ) → ∀ᶠ n : ℕ in atTop, ∀ σ ∈ Submonoid.closure (𝓡 : Set (Hs → ℝ≥0)),
      I.Covers R R' n (σ * (cellGap (point z) E (g none) ^ b * canon ^ w) ^ n) (σ * (canon ^ w) ^ n) (ℓ ^ (c * n)) ((ℓ : ℝ≥0)⁻¹ ^ (T * n))

end SteinbergRankThree.CoordinateGeneration
