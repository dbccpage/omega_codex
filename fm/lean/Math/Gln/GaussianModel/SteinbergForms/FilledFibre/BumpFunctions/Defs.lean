import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.Defs
import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.Defs

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open SteinbergForms.Leaf (Roots Shtuka Affinoid)
open scoped MatrixGroups
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I} {K : Lin} [Tensor K] [ValuedField K]

def Divisor.bound (D : Divisor n) (t : ℝ) (z : Shtuka Cl n) : ℝ := (ℓ : ℝ) ^ (Finsupp.linearCombination ℝ (Wall.ord · z) D - t)

structure IsBump (Γ : Subgroup (G × SL(n, ℚ_[ℓ]))) (y : Roots Cl) (D : Divisor n) (c : ℝ) (Z : Set G) (f : Shtuka Cl n → Cl) : Prop where
  stage : ∃ s : Leaf.Stage, f ∈ s.fns n
  bounded : Leaf.Bounded f.support
  walls : ∀ l ∈ D.support, ∃ δ > 0, ∀ z ∈ f.support, δ ≤ l.abs z
  le (z) : ‖f z‖ ≤ D.bound 0 z
  analytic : ∃ U ∈ 𝓝 (Roots.up y), ∀ Ω : Set (Shtuka Cl n), Affinoid Ω → (∀ z ∈ Ω, z.base ∈ U) → ∃ t : Finset (Set (Shtuka Cl n)), Ω ⊆ ⋃₀ t ∧
    ∀ V ∈ t, Affinoid V ∧ (Leaf.Analytic V f ∨ ∀ z ∈ V, ‖f z‖ ≤ D.bound c z)
  disjoint : ∀ γ ∈ Γ, ∀ g ∈ closure Z, ∀ z ∈ f.support, γ.1 * g ∈ closure Z → γ.2 • z ∈ f.support → γ = 1

def Filled.Bumps {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O} {y : O → Roots Cl} (Y : Filled Γ V out y) : Prop :=
  ∀ {D : Divisor n} {c : ℝ} {Z : Set G} {f : O → Shtuka Cl n → Cl} {k : O → ℝ}, 0 < c → (∀ o, 0 < k o) → IsOpen Z → IsCompact (closure Z) →
    (∃ r < 1, ∀ᶠ o in 𝒰.map out, IsBump Γ (y o) (k o • D) (k o * c) Z (f o) ∧ ∀ z ∈ (f o).support, ‖z.entry‖ ≤ r) → 0 ≤ Divisor.deg D →
    ∃ a, Y.Integral D a ∧ ∀ᶠ x in Y.large, ∀ g t, Tendsto (fun i => (Y.pt x i).1) 𝒰 (𝓝 g) →
      (t ≤ c → (∀ γ ∈ Γ, γ.1 * g ∈ closure Z → ∀ᶠ i in 𝒰, ‖f (out i) (γ.2 • (Y.pt x i).2)‖ ≤ D.bound t (Y.pt x i).2 ^ k (out i)) →
        (a x).lattice ≤ ball (t - Y.weight x D)) ∧
      (t < c → ∀ γ ∈ Γ, γ.1 * g ∈ Z → (∀ᶠ i in 𝒰, D.bound t (Y.pt x i).2 ^ k (out i) ≤ ‖f (out i) (γ.2 • (Y.pt x i).2)‖) →
        ball (t - Y.weight x D) ≤ (a x).lattice)

end SteinbergForms.Filling
