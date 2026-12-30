import Gln.GaussianModel.TensorProducts.LocalCalculus.Defs

noncomputable section
namespace GaussianTensorProducts
open Grand.Limit

variable {I P ι : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R : ι → ℝ}

variable (R) in
structure IsLinear (u : ι → P → ℝ) : Prop where
  size : BoundedSize R u
  unit : ∃ a b : ι → ℝ, Bounded R a ∧ Bounded R b ∧ ∀ i, (fun p => u i p - a i * z p - b i * z' p) ∈ units P

namespace Theory
variable (𝒯 : Theory R P)

structure IsCycle (ϑ B : ι → P → ℝ) (tube : ι → Set P) (X : ι → Loc P) : Prop where
  test : 𝒯.IsTest ϑ X
  homog (i) : Homog (half n - 1) (X i)
  lives : 𝒯.Lives tube fun i => cut (ϑ i) * X i
  hodge : ∃ v, 𝒯.Good v ∧ 𝒯.Vertical v ∧ 𝒯.Null fun i => cut (ϑ i) * X i * (dv (𝒯.hodge i) - dv (v i))
  actual : 𝒯.Actual B
  nonneg (i p) : 0 ≤ B i p
  near : 𝒯.Near ϑ B
  le : ∃ L, IsLinear R L ∧ ∀ i p, B i p ≤ L i p

structure Seed (J : Type) where
  (ϑ B : J → ι → P → ℝ)
  tube : J → ι → Set P
  X : J → ι → Loc P
  convex (i) : IsConvex (𝒯.hodge i)
  size : BoundedSize R 𝒯.hodge
  cycle (j) : 𝒯.IsCycle (ϑ j) (B j) (tube j) (X j)
  flat (j) : 𝒯.Null fun i => cut (ϑ j i) * dv (ϑ j i)
  legs : ∃ Q : ι → ℝ, Bounded R Q ∧ ∀ j i p (q : ℕ), q.Prime → Q i ≤ q → 0 < zp' q p → 0 < B j i p → 0 < zp q p
  large : ∃ Q : ι → ℝ, Bounded R Q ∧ ∀ i p (q : ℕ), q.Prime → Q i ≤ q → 0 < zp q p → p ∈ 𝒯.good i
  K : Type
  [fintype : Fintype K]
  killer : J → K → ι → P → ℝ
  good (j k) : 𝒯.Good (killer j k)
  kills (j k) : 𝒯.Null fun i => cut (ϑ j i) * X j i * dv (killer j k i)
  ratio : ι → ℝ
  bounded : Bounded R ratio

attribute [instance] Seed.fintype

@[simps] def side (H Γ : ι → P → ℝ) : Theory R P := ⟨𝒯.good, fun i p => 𝒯.hodge i p + H i p, Γ⟩

variable {𝒯} {J : Type}

structure Seed.Fits (s : 𝒯.Seed J) (𝒮 : Theory R P) (Γ Ω : ι → P → ℝ) : Prop where
  good : 𝒮.good = 𝒯.good
  mild : 𝒯.Below 𝒯.roof Γ
  upright : 𝒮.Vertical Γ
  deep : ∃ Q : ι → ℝ, Bounded R Q ∧ ∀ j i, ∀ p ∈ 𝒯.good i, p ∈ s.tube j i → Ω i p < s.ϑ j i p →
    |𝒯.roof i p| ≤ s.ratio i * s.ϑ j i p ∧ |𝒮.roof i p| ≤ Q i * s.ϑ j i p
  compare (j) : ∃ (F u v : ι → P → ℝ) (c : s.K → ι → ℝ), (∀ i, F i ∈ units P) ∧ BoundedSize R F ∧ (∀ k, Bounded R (c k)) ∧
    (𝒯.side 𝒮.hodge Γ).Good u ∧ (𝒯.side 𝒮.hodge Γ).Good v ∧ (∀ i, ∀ p ∈ 𝒯.good i, 0 ≤ u i p ∧ 0 ≤ v i p) ∧
    𝒮.Vertical (fun i => (s.tube j i).indicator fun p => u i p + v i p) ∧
    𝒯.Below (fun i p => 𝒮.hodge i p - F i p - ∑ k, c k i * s.killer j k i p - u i p + v i p) Γ
  gap : ∃ F : ι → P → ℝ, (∀ i, F i ∈ units P) ∧ BoundedSize R F ∧ 𝒮.Vertical (fun i p => min (𝒮.hodge i p - 𝒯.hodge i p - F i p) 0) ∧
    ∀ j, ∃ (b : ι → P → ℝ) (Y : ι → Loc P) (Q δ : ι → ℝ), Bounded R Q ∧ (∀ i, 0 < Q i) ∧ Negligible R δ ∧ (𝒯.side 𝒮.hodge Γ).Slim b ∧
      (∀ i, ∀ p ∈ 𝒯.good i, p ∈ s.tube j i →
        min (s.ϑ j i p) ((𝒮.hodge i p - 𝒯.hodge i p - F i p) / Q i - |𝒮.roof i p|) ≤ b i p + δ i * majorant p) ∧
      (𝒯.side 𝒮.hodge Γ).Lives (fun i => {p | ∃ q : ℕ, q.Prime ∧ q ≤ Q i ∧ 0 < zp q p}) Y ∧
      (𝒯.side 𝒮.hodge Γ).Null fun i => cut (b i) * (cut (s.ϑ j i) * s.X j i) - Y i

structure Seed.Apart (s : 𝒯.Seed J) (𝒮 : Theory R P) (t : Bool → ι → ℝ) (Ω : ι → P → ℝ) : Prop where
  bounded (σ) : Bounded R fun i => Real.exp |t σ i|
  convex (i) : IsConvex (𝒮.hodge i)
  size : BoundedSize R 𝒮.hodge
  linear : IsLinear R Ω
  nonneg (i p) : 0 ≤ Ω i p
  zero (i) : ∀ p ∉ 𝒮.good i, Ω i p = 0
  invariant (i u p) : Ω i (GaussianTensorProducts.flow u p) = Ω i p
  fits (σ) : ∃ Γ, s.Fits (𝒮.flow fun i => -t σ i) Γ Ω
  separate : ∃ (U : ι → P → ℝ) (δ : ι → ℝ), IsLinear R U ∧ 𝒮.Vertical U ∧ Negligible R δ ∧ ∀ σ j i p, Ω i p < 3 * s.B j i (GaussianTensorProducts.flow (t σ i) p) →
    s.B j i (GaussianTensorProducts.flow (t σ i) p) ≤ (bif σ then U i p else -U i p) + δ i * majorant p

end Theory
end GaussianTensorProducts
