import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.LimitTerms
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RiemannRoch02
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.Volumes

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations Maass Hodge Surface.Var Filter Topology

noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {u : ℕ → ℝ} {β : Profile G}

def Ample (good : Profile G → Set G → Profile G → Prop) : Prop :=
  ∀ g, ∀ V ∈ 𝓝 g, ∃ W ∈ 𝓝 g, ∃ t > 0, ∀ᶠ β in thin G, ∀ ψ : Profile G, ψ ≠ 0 → tsupport ψ ⊆ W → ψ.peak ≤ t → good β V ψ

namespace Pair

variable (p : Pair v u β)

abbrev diagonal (ψ : Profile G) (n : ℕ) : Ω.Sub Unit := (p.T n).D (p.T' n) (u n • ψ)

def Full (good : Set G → Profile G → Prop) (f : G → ℝ) (r r' : ℕ → Root Ω G P) : Prop := ∀ V ψ c, IsCompact V → good V ψ → 0 ≤ c → (∀ g ∈ V, c ≤ f g) →
  ∀ c' < c, ∀ᶠ n in hyperfilter ℕ, c' * ψ.area ≤ p.corank (p.diagonal ψ) r r' n

end Pair

variable [IsRich Ω] [v.Pointed]

def mixed (y : v.variety.Cl) (a b : ℕ) : v.variety.Cl := (a : ℝ) • ((2 : ℝ)⁻¹ • v.H + y) + (b : ℝ) • ((2 : ℝ)⁻¹ • v.H - y)

structure Pair.Ready (p : Pair v u β) (𝓛 : LeafFamily v) (good : Set G → Profile G → Prop) (d : ℕ) (y y' : v.variety.Cl) (Q Q' : ℕ → Set Site)
    (r r' : ℕ → ℕ → ℕ → Root Ω G P) (X : ℕ → Ω.Sub Unit) : Prop where
  apart : p.Apart Q Q'
  left : Counts 𝓛 u β p.T Q d (y ⬝ y) r
  right : Counts 𝓛 u β p.T' Q' d (y' ⬝ y') r'
  full {a b a' b'} : Numbers.Deep d (a + 2) (b + 2) → Numbers.Deep d a' b' →
    p.Full good (jointVolume (mixed y a b) (mixed y' a' b')) (r (a + 2) (b + 2)) (r' a' b')
  leafy : p.HasExactLeafNets 𝓛 X ∧ p.swap.HasExactLeafNets 𝓛 X
  whole : p.HasExactLeafNets 𝓛 p.whole ∧ p.swap.HasExactLeafNets 𝓛 p.whole

def signed (d : ℕ) (Φ : ℕ → ℕ → ℕ → ℕ → ℝ) : ℝ := Φ (d + 1) d (d + 1) d - Φ (d + 1) d d (d + 1) - Φ d (d + 1) (d + 1) d + Φ d (d + 1) d (d + 1)

structure Small (y : v.variety.Cl) : Prop where
  prim : v.H ⬝ y = 0
  add : Variety.Nef ((2 : ℝ)⁻¹ • v.H + y)
  sub : Variety.Nef ((2 : ℝ)⁻¹ • v.H - y)

end

end SteinbergRankThree.Picard.Modules
