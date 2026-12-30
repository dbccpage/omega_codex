import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.Subnorm

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms Filter Topology Set MeasureTheory
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt)
open Chow (HasFlatMinorants analyticOn weak)
open scoped MatrixGroups
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {G I O : Type} [Group G] [TopologicalSpace G]

namespace Typical
variable (Γ : Subgroup (G × SL(n, ℚ_[ℓ]))) (𝒰 : Ultrafilter I)

def Touched (V : Set (Pt n)) (ε : ℝ) (f : Pt n → ℝ) : Prop :=
  ∀ x ∈ V, ∃ ψ : Pt n → ℝ, HasFlatMinorants (analyticOn V) (weak (analyticOn V)) (ψ ·.1) ∧ f x ≤ ψ x + ε ∧ ∀ z ∈ V, ψ z ≤ f z

structure Gauge (𝒜 : Set (Set (Pt n))) (C : Set G) (B : Set (Pt n)) (ε : ℝ) (f : G × Pt n → ℝ) : Prop where
  mem (x) : f x ∈ Icc 0 1
  inv : ∀ γ ∈ Γ, ∀ g z, f (γ.1 * g, γ.2 • z) = f (g, z)
  near : ∃ U ∈ 𝓝 1, ∃ r > 0, ∀ x ∈ C ×ˢ B, ∀ y ∈ C ×ˢ B, x.1⁻¹ * y.1 ∈ U → Cells.apart x.2 y.2 ≤ r → f x ≤ f y + ε
  touched : ∀ V ∈ 𝒜, V ⊆ B → ∀ g ∈ C, Touched V ε fun z => f (g, z)

def IsRank (R : (I → G × Pt n) → ℝ) (S : Set (I → G × Pt n)) (ρ : ℝ) : Prop := ∀ C B, IsCompact C → Leaf.Bounded B →
  ∃ 𝒜 ∈ Leaf.Potential.fine B, ∀ ε > 0, ∃ f : ℕ → G × Pt n → ℝ, (∀ k, Gauge Γ 𝒜 C B ε (f k) ∧ ∀ x ∈ C ×ˢ B, f k x ≤ ρ + ε) ∧
    ∀ x, (∀ᶠ i in 𝒰, x i ∈ C ×ˢ B) → (∀ k, ∀ᶠ i in 𝒰, f k (x i) ≤ R x + ε) ∧ (x ∈ S → ∀ᶠ k in atTop, ∀ᶠ i in 𝒰, ρ - ε ≤ f k (x i))

def Anchored (disc : I → Set (Leaf.Roots ℂ_[ℓ])) (S : Set (I → G × Pt n)) : Prop := ∃ (z : I → Pt n) (B : _), Leaf.Bounded B ∧
  (∀ᶠ i in 𝒰, z i ∈ B ∧ (z i).base ∈ disc i) ∧ ∃ (_ : MeasurableSpace SL(n, ℚ_[ℓ])) (_ : BorelSpace SL(n, ℚ_[ℓ])) (μ : Measure SL(n, ℚ_[ℓ])) (_ : μ.IsHaarMeasure),
    ∀ᵐ s ∂μ, ∀ g, (fun i => (g, s • z i)) ∈ S

end Typical

variable {K : Lin} [Tensor K] [ValuedField K] {𝒰 : Ultrafilter I} {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O}
  {y : O → Leaf.Roots SteinbergRankThree.Half.Cl}

open Typical in
structure Filled.Typical (Y : Filled Γ V out y) : Prop where
  finite {C} : IsCompact C → ((Γ : Set (G × SL(n, ℚ_[ℓ]))) ∩ C).Finite
  bounded (b r) : ∃ C B, IsCompact C ∧ Leaf.Bounded B ∧ ∀ᶠ x in (Y.toric.vertex b r).mean.ae, ∀ᶠ i in 𝒰, Y.pt x i ∈ C ×ˢ B
  le {α : Type} [Countable α] {R : α → _} {ρ : α → ℝ} {S} : (∀ a, IsRank Γ 𝒰 (R a) S (ρ a)) → Anchored 𝒰 Y.disc S →
    ∀ b (r : Fin 2 → Fin n → ℚ), ∀ᶠ x in (Y.toric.vertex b (r · ·)).mean.ae, ∀ a, ρ a ≤ R a (Y.pt x)

end SteinbergForms.Filling
