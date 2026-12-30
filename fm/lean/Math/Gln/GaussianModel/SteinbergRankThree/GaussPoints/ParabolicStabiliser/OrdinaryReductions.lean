import Gln.GaussianModel.SteinbergRankThree.GaussPoints.ParabolicStabiliser.FrobeniusFixedPoints

namespace SteinbergRankThree.Gauss.Parabolic
open Filter Topology GaussianFoundations.Motives

variable [Datum] {p : ℕ} [Fact p.Prime] (s : Split ℚ_[p]) (ι : Qbar →+* PadicAlgCl p) (O : Set G)

def strip (V : Set G) (j : ℕ) : Set G := V ∩ (slopeAt s ^ j * · * (slopeAt s ^ j)⁻¹) ⁻¹' V

abbrev periodic (n : ℕ) : Set CMPoint := slice {x : Periodic s ι | x.γ ∈ O} n

def Bezout (f : CMPoint → ℝ) : Prop := ∀ W ∈ 𝓝 (1 : G), ∀ c > 0, ∀ r r', r < r' → ∀ n : ℕ → ℕ, StrictMono n →
  ¬∀ i, Many W (c * (p : ℝ) ^ (6 * n i))
    {y ∈ periodic s ι O (n i) | f (G.toGt (slopeAt s ^ n i) • y) ≤ r ∧ ∀ j < i, r' ≤ f (G.toGt (slopeAt s ^ n j) • y)}

def Jacobian {I : Type*} (f : I → CMPoint → ℝ) (N : ℕ) : Prop := ∀ W ∈ 𝓝 (1 : G), ∀ c > 0, ∃ R V, IsCompact V ∧
  ∀ (j) (k : Fin R → G.level N) (tests : Finset I), ∀ ε > 0, ∀ᶠ n in atTop, ∀ Y ⊆ periodic s ι O n, Many W (c * (p : ℝ) ^ (6 * n)) Y →
    ∃ y ∈ Y, ∃ i i', i ≠ i' ∧ ∃ w ∈ strip s V j, ∃ w' ∈ strip s V j, ∀ t ∈ tests,
      |f t (G.toGt (k i * w) • y) - f t (G.toGt (k i' * w') • y)| ≤ ε

variable {T : Type*} [TopologicalSpace T] [MulAction G T] (τ : CMPoint → T)

def limits : Set T := {ζ | MapClusterPt ζ (typical s ι ⊓ 𝓟 {x | x.γ ∈ O}) (τ ·.y)}

structure Laws {I : Type*} (f : I → C(T, ℝ)) (N : ℕ) : Prop where
  integral : s.Integral
  unit : ‖(N : ℚ_[p])‖ = 1
  equivariant (g y) : τ (G.toGt g • y) = g • τ y
  separates (z w) : (∀ t, f t z = f t w) → z = w
  move (g : G) (t) : ∃ t', ∀ z, f t' z = f t (g • z)
  compact : IsCompact O
  nhds : ∀ γ ∈ G.level N, O ∈ 𝓝 γ
  small : ∀ γ ∈ O, ∃ r, ∃ u ∈ G.level N, G.real r * u = γ
  many : ∀ γ ∈ levi s, ∀ V ∈ 𝓝 γ, ∃ W ∈ 𝓝 (1 : G), ∃ c > 0, ∀ᶠ n in atTop, Many W (c * (p : ℝ) ^ (6 * n)) (periodic s ι V n)
  real : ∀ ζ ∈ limits s ι O τ, ∀ r, G.real r • ζ = ζ
  conj : ∀ ζ ∈ limits s ι O τ, ∀ ζ' ∈ limits s ι O τ, ∃ u ∈ G.level N, u • ζ = ζ'
  comm : ∀ ζ ∈ limits s ι O τ, ∀ ζ' ∈ limits s ι O τ, ∀ k : G, k • ζ = ζ' ↔ k • slopeAt s • ζ = slopeAt s • ζ'
  inertia : ∃ J : T → Subgroup G, (∀ g h z, h ∈ J z → g * h * g⁻¹ ∈ J (g • z)) ∧ ∀ ζ ∈ limits s ι O τ,
    IsClosed (J ζ : Set G) ∧ slopeAt s ∈ Subgroup.normalizer (J ζ : Set G) ∧ (∀ k, k • ζ = ζ → slopeAt s * k * (slopeAt s)⁻¹ * k⁻¹ ∈ J ζ) ∧
      ∃ C, IsCompact C ∧ ∀ g ∈ J ζ, g ∈ levi s → g ∈ C
  bezout (t) : Bezout s ι O fun y => f t (τ y)
  jacobian : ∃ N : ℕ, ‖(N : ℚ_[p])‖ = 1 ∧ Jacobian s ι O (fun t y => f t (τ y)) N

end SteinbergRankThree.Gauss.Parabolic
