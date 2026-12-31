import Gln.GaussianModel.SteinbergForms.Lamination.Main
import Gln.GaussianModel.SteinbergForms.Model.Restriction.OpenSubgroupCells02
import Gln.GaussianModel.SteinbergForms.Model.Group
import Gln.GaussianModel.SteinbergForms.Minors.Nets.IntersectionNumbers

namespace SteinbergForms.Minors.Modules
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology MeasureTheory
open SteinbergRankThree (AdicField)

variable [Datum] {σ : Scale} {K Ω : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι κ : Type} [MulAction G P]
  [Fintype ι] [Fintype κ]

def Roomy (S : Frames K 𝔾 Lam.Point) : Prop := ∃ X : Variety K 𝔾 Lam.Point, X.frames = Lam.frames K ∧ Lam.Sparse Lam.graphSpread X.nhd ∧
  Lam.rate * Lam.unitThicknessEdgeWidthCost < X.bound ∧ S.nhd ⊆ interior X.nhd ∧ X.bound < S.bound

variable (K) in
structure Over (S : Variety Ω G P) where
  f : OpenHom G 𝔾
  X : Variety K 𝔾 Lam.Point
  frames_eq : X.frames = Lam.frames K
  subset : X.nhd ⊆ f.range
  roomy : Roomy X.toFrames
  ext : (f.variety X subset).Ext S

def NearNumbers (χ : Poly ι →ₗ[ℝ] ℝ) (p : κ × Fin 2 → ι) (k : (κ → LeafGroup) → ℝ) : Prop :=
  letI Good (e : κ → Edge ι) := ∀ i, volume (frontier (e i).U) = 0 ∧ (e i).a = p (i, 0) ∧ (e i).b = p (i, 1)
  (∀ u, ∀ ε > 0, ∃ N : κ → Set LeafGroup, (∀ i, N i ∈ 𝓝 (u i)) ∧ ∀ e, Good e → (∀ i, (e i).U ⊆ N i) →
    |χ (∏ i, divisor (e i) ^ (2 * m)) - k u * ∏ i, volume.real (e i).U| ≤ ε * ∏ i, volume.real (e i).U) ∧
  ∃ N ∈ 𝓝 (1 : LeafGroup), ∀ e, Good e → (∀ i, ∃ u, ∀ g ∈ (e i).U, u⁻¹ * g ∈ N) →
    ∀ q ∈ canonicalLineAlgebra ι, ∀ j : κ → ℕ, (∀ i, 1 ≤ j i ∧ j i ≤ 2 * m) → (∃ i, j i < 2 * m) → χ (q * ∏ i, divisor (e i) ^ j i) = 0

def Relates {r : ℕ} (e : LeafGroup → ℝ) (c : Equiv.Perm (Fin r) → ℝ) : Prop := ∀ χ (k : Equiv.Perm (Fin r) → (Fin r → LeafGroup) → ℝ), IsCycle χ →
  (∀ π, HasNumbers χ (fun i => ![Sum.inl i.1, .inr (π i.1)] i.2) (k π)) → (∀ π, Measurable (k π) ∧ ∃ C, ∀ u, |k π u| ≤ C) →
    ∑ π, c π * ∫ u, (∏ i, e (u i)) * k π u = 0

end SteinbergForms.Minors.Modules
