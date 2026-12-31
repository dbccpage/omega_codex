import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Potential.SheetMean
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.PotentialAxioms
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Graph.GaussPositions

namespace SteinbergForms.Canonical.Graph
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling SteinbergForms.Atom
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Cover.Points (step)
open scoped MatrixGroups NNReal

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I}
  {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O} {b : O → Leaf.Roots SteinbergRankThree.Half.Cl} (j : ℕ) (Y : Filled Γ V out b)

structure Sound : Prop where
  stationary : Y.Stationary
  irreducible : Y.Irreducible
  sized : Sized Y
  potentials : Potentials Y
  poles : ∃ 𝒜, Poles Y 𝒜
  slack : ∃ e : O → ℝ, (∀ o, 0 < e o) ∧ Tendsto (e <| out ·) 𝒰 (𝓝 0)

open Classical in
def HasShare (N Ω : Set (G × SL(n, ℚ_[ℓ]))) (σ : ℝ) : Prop := ∃ (F : Finset (G × SL(n, ℚ_[ℓ]))) (p : _ → ℝ≥0), (∀ g ∈ F, ∀ i j, ‖g.2.1 i j‖ ≤ 1) ∧ ∑ g ∈ F, p g = 1 ∧
  ∀ u ∈ N, σ ≤ ∑ g ∈ F, if u * g ∈ Ω then (p g : ℝ) else 0

structure Tubes (M : ℝ) (W : Set (G × SL(n, ℚ_[ℓ]))) (σ C : ℝ) where
  T : Y.Pt → ℝ → Set Y.Pt
  anti (y) : Antitone (T y)
  tidy : ∀ᶠ y in Y.gauss.mean.ae, ∀ x ∈ T y 1, Tidy Y x
  spot : ∀ᶠ y in Y.gauss.mean.ae, ∀ x ∈ T y 1, ∃ u ∈ W, ∃ c : SL(n, ℚ_[ℓ]), Matrix.diagonal (step j) * c.1 = u.2.1 * .diagonal (step j) ∧
    Spot (rung M) Y (.diagonal (step j)) x (position j Y M y * (u.1, c))
  deep : ∀ U ∈ 𝓝 1, ∀ a, ∃ s : Finset (G × SL(n, ℚ_[ℓ])), ↑s ⊆ W ∧ ∀ᶠ y in Y.gauss.mean.ae, ∀ᶠ c in atTop, ∀ x ∈ T y (C * c), ∃ u ∈ s, Meets Y U a c (Y.toric.move u y) x
  circles : ∀ᶠ y in Y.gauss.mean.ae, ∀ v ∈ integralFormColengthConeCost Y.toFibre, ∀ d ∈ defects Y.toFibre, ∀ {α θ Θ s : ℝ} {c : ℕ}, 0 < θ → s ∈ Set.Icc (1 : ℝ) c → θ * c ≤ Θ * s →
    (∀ᶠ x in Y.large, x ∈ T y c → Θ * (α - d x) ≤ v Θ x) → ∀ᶠ x in Y.large, x ∈ T y s → θ * (α - d x) ≤ v θ x
  bernstein : ∀ v ∈ integralFormColengthConeCost Y.toFibre, ∀ θ > 0, ∃ m : Y.Pt → ℝ, Bdd m ∧ 0 ≤ m ∧ Y.gauss.mean m ≤ Y.gauss.mean (v θ) ∧ ∀ᶠ y in Y.gauss.mean.ae,
    ∀ δ > 0, ∀ f, Y.Integral (.std n fun _ => δ) f → ∀ d ∈ defects Y.toFibre, ∀ t, (∀ᶠ x in Y.large, x ∈ T y 1 → t ≤ v θ x + (cost θ (f x) + d x)) →
      σ * (t - C * (δ + m y)) ≤ C * Y.gauss.mean fun x => cost θ (f x) + d x

variable (Γ) in
def HasTubes : Prop := ∃ N ∈ 𝓝 (1 : G × SL(n, ℚ_[ℓ])), ∀ N₀ ∈ 𝓝 1, ∃ C ≥ 1, ∀ Ω W σ, IsCompact Ω → IsOpen W → Ω ⊆ W → W ⊆ N → 0 < σ → HasShare N₀ Ω σ →
  Nearby j Γ fun Y M => Sound Y → Nonempty (Tubes j Y M W σ C)

end SteinbergForms.Canonical.Graph
