import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Basic

noncomputable section

namespace SteinbergForms.Atom

open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open scoped MatrixGroups NNReal

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K]

def cost (θ : ℝ) (a : Bop K) : ℝ := θ - lenIn 0 θ a

def integralFormColengthConeCost (Y : Fibre n K) : Submodule ℝ≥0 (ℝ → Y.Pt → ℝ) :=
  .span ℝ≥0 ((fun a θ x => cost θ (a x)) '' {a | a ∈ Y.ring ∧ ∀ᶠ y in Y.gauss.mean.ae, ‖a y‖ ≤ 1})

def defects (Y : Fibre n K) : Submodule ℝ≥0 (Y.Pt → ℝ) := .span ℝ≥0 ((fun a x => 1 - (a x).rank) '' (Y.ring : Set (Y.Pt → Bop K)))

variable [NeZero n] {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I} {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O}
  {b : O → Leaf.Roots SteinbergRankThree.Half.Cl} (Y : Filled Γ V out b)

def Circles : Prop := ∀ᶠ a in atTop, ∃ C, ∀ g : G × SL(n, ℚ_[ℓ]), (∀ i j, ‖g.2.1 i j‖ ≤ 1) → ∀ᶠ y in Y.gauss.mean.ae.map (Y.toric.move g),
  ∀ U, ∀ v ∈ integralFormColengthConeCost Y.toFibre, ∀ d ∈ defects Y.toFibre,
  ∀ {α θ Θ s : ℝ} {c : ℕ}, 0 < θ → s ∈ Set.Ioc (0 : ℝ) c → θ * c ≤ Θ * s → (∀ᶠ x in Y.large, Meets Y U a c y x → Θ * (α - d x) ≤ v Θ x) →
    ∀ᶠ x in Y.large, Meets Y U a (s + C) y x → θ * (α - d x) ≤ v θ x

def Bernstein : Prop := ∃ N ∈ 𝓝 (1 : G × SL(n, ℚ_[ℓ])), ∀ U ∈ 𝓝 1, ∀ a c, ∃ C > 0, ∀ v ∈ integralFormColengthConeCost Y.toFibre, ∀ θ > 0, ∀ ε > 0,
  ∃ m : Y.Pt → ℝ, Bdd m ∧ 0 ≤ m ∧ Y.gauss.mean m ≤ Y.gauss.mean (v θ) + ε ∧ ∀ᶠ y in Y.gauss.mean.ae,
    ∀ δ > 0, ∀ f, Y.Integral (.std n fun _ => δ) f → ∀ (s : Finset _) (p : _ → ℝ≥0), ↑s ⊆ N → ∑ g ∈ s, p g = 1 → ∀ d ∈ defects Y.toFibre, ∀ t,
      let w (x) := ∑ g ∈ s, p g * cost θ (f (Y.toric.move g x)) + d x
      (∀ᶠ x in Y.large, Meets Y U a c y x → t ≤ v θ x + w x) → t ≤ C * (m y + δ + Y.gauss.mean w)

def Tubular : Prop := ∀ N ∈ 𝓝 (1 : G × SL(n, ℚ_[ℓ])), ∃ U ∈ 𝓝 1, ∀ᶠ a in atTop, ∀ U' ∈ 𝓝 1, ∀ (a') (F : Finset _), ∃ s : Finset _, ↑s ⊆ N ∧ ∃ C,
  ∀ g : G × SL(n, ℚ_[ℓ]), (∀ i j, ‖g.2.1 i j‖ ≤ 1) → ∀ᶠ y in Y.gauss.mean.ae.map (Y.toric.move g), ∀ c ≥ 0, ∀ᶠ x in Y.large,
    Meets Y U a (c + C) y x → ∃ u ∈ s, ∀ v ∈ F, Meets Y U' a' c (Y.toric.move (u * v) y) (Y.toric.move v x)

structure Level : Prop where
  length {g : G × SL(n, ℚ_[ℓ])} {a} (s t) : (∀ i j, ‖g.2.1 i j‖ ≤ 1) → a ∈ Y.ring → Y.gauss.length s t (a ∘ Y.toric.move g) = Y.gauss.length s t a
  ord : ∀ᶠ a in atTop, ∀ g : G × SL(n, ℚ_[ℓ]), (∀ i j, ‖g.2.1 i j‖ ≤ 1) → ∀ᶠ y in Y.gauss.mean.ae.map (Y.toric.move g),
    (∀ k, Y.ord y (.coord k 0) = 0) ∧ ∀ᶠ x in Y.large, ∀ U c, Meets Y U a c y x → ∀ k i, Y.ord x (.coord k i) = 0

end SteinbergForms.Atom
