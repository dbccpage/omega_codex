import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Topology

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H α κ : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]

structure IsScalar (Z : α → Set H) (f : α → σ → P → Cl) : Prop where
  measurable (a) : MeasurableSet (Z a)
  isMult (a) : IsMult (f a)
  coef : ∃ 𝕜, ∀ a, ∀ᶠ i in σ.𝒰, IsFn 𝕜 (f a i)
  small {C} (R t) : IsCompact C → ∀ᶠ a in cofinite, (Z a ∩ C).Nonempty → ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ‖f a i z‖₊ ≤ size t i

def Cuts.scalar (L : Cuts K P H) (Z : α → Set H) (f : α → σ → P → Cl) : L.End :=
  Classical.epsilon fun Φ : L.End => ∀ s, HasSum (fun a => L.only (Z a) (L.mul (f a) s)) (Φ s)

namespace Cocycle

variable (j : Cocycle σ P Γ)

def Permutes (Z : α → Set H) (f : α → σ → P → Cl) : Prop :=
  ∀ γ : Γ, ∃ e : α ≃ α, ∀ a, Z (e a) = γ • Z a ∧ ∀ᶠ i in σ.𝒰, ∀ z, f (e a) i z = j γ i z * f a i (γ⁻¹ • z)

def orbit (θ : σ → P → Cl) (γ : Γ) (i : σ) (z : P) : Cl := j γ i z * θ i (γ⁻¹ • z)

def translate (γ : Γ) (ρ : σ → H → P → ℝ≥0) (i : σ) (g : H) (z : P) : ℝ≥0 := ‖j γ i z‖₊ * ρ i (γ⁻¹ • g) (γ⁻¹ • z)

structure Decays (τ : σ → H → P → ℝ≥0) : Prop extends IsWeight τ where
  small {C : Set H} (R t) : IsCompact C →
    ∀ᶠ γ : Γ in cofinite, ∀ᶠ i in σ.𝒰, ∀ g ∈ C, γ⁻¹ • g ∈ C → ∀ z ∈ region P R, j.translate γ τ i g z ≤ size t i

structure Patches (Z : κ → Set H) (Y : κ → Set P) (μ τ : κ → σ → P → ℝ≥0) (δ : ℝ) : Prop where
  pos : 0 < δ
  measurable (k) : MeasurableSet (Z k)
  bounded (k) : ∃ R, Y k ⊆ region P R
  ge (k) : ∃ t, ∀ᶠ i in σ.𝒰, ∀ z ∈ Y k, size t i ≤ μ k i z
  decays (k) : j.Decays fun i (_ : H) => τ k i
  small {γ : Γ} (k k') : γ ≠ 1 → (∃ g ∈ Z k, γ • g ∈ Z k') →
    ∀ᶠ i in σ.𝒰, ∀ z ∈ Y k', ‖j γ i z‖₊ * τ k i (γ⁻¹ • z) ≤ size (-δ) i * μ k' i z

end Cocycle

namespace Label

variable (L : Label K P Γ H) (j : Cocycle σ P Γ)

def Decays (φ : L.Fun) : Prop := Summable fun γ : Γ => L.act j γ φ

def series (φ : L.Fun) : L.Fun := ∑' γ : Γ, L.act j γ φ

end Label

end SteinbergRankThree.Lam
