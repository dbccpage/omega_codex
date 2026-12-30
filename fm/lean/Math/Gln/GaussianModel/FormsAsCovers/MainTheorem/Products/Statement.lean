import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.Statement

noncomputable section

namespace FormsAsCovers.Summit.Products

open Grand Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage First

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H}

variable (F) in
structure IsAffineTestFamily (𝓢 : Profiles) (τ₁ t₂ τ₂ : 𝓢.Ψ → ι → Transport.Test H) : Prop where
  mean {ψ n p χ} : 𝓢.IsMean (n := n) ψ p χ → τ₁ ψ = ∑ i, p i • τ₁ (χ i) ∧ τ₂ ψ = ∑ i, p i • τ₂ (χ i)
  bounds : ∀ᶠ q in atTop, ∃ A, ∀ ψ, F.Bounds (grid q 1 0 1) (τ₁ ψ) A ∧ F.Bounds (grid q 0 1 1) (t₂ ψ) A ∧
    ∀ τ ∈ [t₂ ψ, τ₂ ψ, fun n => t₂ ψ n ∘ₗ Rough.shift (F.one.deg n)], F.Bounds (grid q 1 1 1) τ A

variable (ν : Bool → ι → PolyFun (Deg H) →ₗ[ℝ] ℝ) (E : Stage F)

def IsWellBehaved {Ψ : Type} (t : Ψ → ι → Transport.Test H) : Prop := ∃ D : ι → Deg H,
  (∀ n, 0 ≤ (D n).1 ∧ Model.Over.Kills (E.M n) (D n) ∧ Transport.Dom (X.self.all.rich H) (F.deg First.ray n) (D n)) ∧ ∀ ψ, Cancels F ν D (t ψ)

def signal (τ : ι → Transport.Test H) (g : Point) (n : ι) : ℝ :=
  τ n (Rough.shift (F.deg g n) (lifted (ν true n) (E.sheaf n).cx - lifted (ν false n) (E.sheaf n).cx)) / E.unit n

end FormsAsCovers.Summit.Products
