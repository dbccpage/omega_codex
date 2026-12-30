import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.IsogenyTwist

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam MeasureTheory
open scoped NNReal

variable [Datum] [TatePeriod] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]

variable (σ P Γ H) in
def twists : Submonoid (Cocycle σ P Γ × (σ → H → P → ℝ≥0)) := .closure {x | ∃ t, (∃ μ : Line P Γ H, μ.Nef ∧ (μ.cocycle t, μ.weight t) = x) ∨
  (∃ u : Character P Γ, (u.cocycle t, u.weight t) = x) ∨ (1, bulk t) = x}

def twistLattice (L : Label K P Γ H) [IsFoliation P Γ H] (j : Cocycle σ P Γ) (ρ : σ → H → P → ℝ≥0) (x : twists σ P Γ H) : Submodule (UnitBallSubring₆ K) L.Fun :=
  L.lat (j * x.1.1) (ρ * x.1.2)

end SteinbergRankThree.Bundles
