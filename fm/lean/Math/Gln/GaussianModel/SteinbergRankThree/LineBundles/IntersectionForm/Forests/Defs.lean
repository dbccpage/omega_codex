import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.FlatGraphs.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.WeightLattice

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam MeasureTheory Function Filter
open scoped NNReal

variable [Datum] {σ : Scale} {P Δ H ι : Type} [Leaf P] [Group Δ] [MulAction Δ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Δ H]

def Map.Slide.Level {b : Map P Δ H Hs Γ G} {α : Type*} (m : b.Slide) (f : P → α) : Prop := ∀ z y, spread (b.leaf z) y = 1 → f (m.toFun z y) = f z

variable (P Δ H) in
structure Branch where
  (a b : Map P Δ H Hs Γ G)
  ψ : Gt → ℝ
  edge : IsLogEdge ψ
  slide : b.Slide
  fixed (z y) : a.leaf (slide.toFun z y) = a.leaf z
  slide_slide (z y y') : slide.toFun (slide.toFun z y) y' = slide.toFun z y'
  level : slide.Level height

def Branch.weight (e : Branch P Δ H) : σ → H → P → ℝ≥0 := logWeight e.a e.b e.ψ

def IsForest (e : ι → Branch P Δ H) (d : ι → ℕ) : Prop := ∀ c k, k ≠ c → d k ≤ d c → ∀ z y,
  (e k).a.leaf ((e c).slide.toFun z y) = (e k).a.leaf z ∧ (e k).b.leaf ((e c).slide.toFun z y) = (e k).b.leaf z

def OnChart (𝕜 : Coef) (Y : Set P) (ω : P → ℝ≥0) (θ : P → Cl) (μ : P → ℝ≥0) (f : P → Cl) : Prop :=
  ∀ ε > (0 : ℝ≥0), ∀ᶠ k : ℕ in atTop, θ ^ k * f ∈ Sec 𝕜 Y (μ * ω ^ k) ⊔ Sec 𝕜 Y (ε • ω ^ k)

def HasDivision (𝕜 : Coef) (Y : Set P) (ω : P → ℝ≥0) (θ : P → Cl) (W : (P → ℝ≥0) → Prop) (ρ : P → ℝ≥0) : Prop :=
  ∃ A, IsLinear 𝕜 A ∧ (∀ B : ℝ≥0, ∀ f ∈ Sec 𝕜 Y (B • ρ), OnChart 𝕜 Y ω θ 0 (A f)) ∧
    ∀ μ, W μ → NefOn 𝕜 Y μ → NefOn 𝕜 Y (μ * ρ) → ∀ f ∈ Sec 𝕜 Y μ, OnChart 𝕜 Y ω θ μ (A f) ∧ OnChart 𝕜 Y ω θ (μ * ρ) (f - A f)

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [IsFoliation P Δ H]

def _root_.SteinbergRankThree.Lam.Label.Divides (L : Label K P Δ H) (j : Cocycle σ P Δ) (ρ τ : σ → H → P → ℝ≥0) (E : Finset ι) (w : ι → σ → H → P → ℝ≥0) : Prop :=
  ∀ s ∈ L.lat j (ρ * τ), s ∈ ⨆ c ∈ E, L.T j (ρ * w c) → s ∈ ⨆ c ∈ E, L.lat j (ρ * τ * w c)

end SteinbergRankThree.Bundles
