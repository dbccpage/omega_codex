import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.LatticeLengthComparison
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.TameUniformContinuity
import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.Basic
import Gln.GaussianModel.SteinbergForms.Local.ChartDefs

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Local.Lengths
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt)
open Cells (apart)
open scoped MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {n : ℕ} {Γ G S : Type} [Group Γ] [Group G]

def weak (𝒜 : Subalgebra Cl (S → Cl)) : Filter (S × S) := ⨅ f ∈ 𝒜, comap (fun p => f p.1 - f p.2) (𝓝 0)

theorem eventually_weak {𝒜 : Subalgebra Cl (S → Cl)} {f} (m : f ∈ 𝒜) {r : ℝ} (p : 0 < r) : ∀ᶠ x in weak 𝒜, ‖f x.1 - f x.2‖ ≤ r :=
  mem_iInf_of_mem f <| mem_iInf_of_mem m ⟨_, Metric.closedBall_mem_nhds 0 p, fun _ => mem_closedBall_zero_iff.1⟩

def analyticOn (V : Set (Pt n)) : Subalgebra Cl (V → Cl) := (SteinbergForms.Leaf.analytic V).map (AlgHom.pi fun z => Pi.evalAlgHom _ _ z.1)

theorem mem_analyticOn {V : Set (Pt n)} {f} (h : f ∈ SteinbergForms.Leaf.analytic V) : (f ·.1) ∈ analyticOn V := ⟨f, h, rfl⟩

def IsAnalytic [AdicField σ K] (Z : Set Site) (Θ : ℝ) {V : Set (Pt n)} (L : V → K.Mod Unit) : Prop :=
  ∃ (J : Type) (_ : Finite J) (κ : σ → Type) (_ : ∀ i, Fintype (κ i)) (_ : HasChart κ) (R : Chart κ) (ρ : J → σ → Type)
    (A : V → ∀ j i, Matrix (ρ j i) (κ i) Cl) (c : J → Bop K), Full K R ∧ ↑R.sites ⊆ Z ∧ (∀ j, ‖c j‖ ≤ 1 ∧ (c j).On Z) ∧
      (∀ j, Margins (analyticOn V) (weak (analyticOn V)) Θ (A · j)) ∧ ∀ z, L z = marked R (A z) c

variable (K n G) in
structure Problem where
  (sites free : Set Site)
  countable : sites.Countable
  subset : free ⊆ sites
  scale : ℝ
  scale_pos : 0 < scale
  inst (C θ : ℝ) : G → Pt n → Set (K.Mod Unit)
  mono {C C' θ g z} : C ≤ C' → inst C θ g z ⊆ inst C' θ g z
  ball_le {C θ g z L} : L ∈ inst C θ g z → ball 0 ≤ L
  lies {C θ g z L} : L ∈ inst C θ g z → Lies sites L
  new : Bop K
  isProj : Bop.IsProj new
  on_new : new.On (sites \ free)

namespace Problem
variable (P : Problem K n G)

def old : K.Mod Unit := (1 - P.new).lattice

def Below (E θ : ℝ) (L L' : K.Mod Unit) : Prop :=
  ∀ J : Bop K, Bop.IsProj J → J.On P.sitesᶜ → ∀ Λ ≤ J.lattice, Lies P.freeᶜ Λ → cost L θ Λ ≤ cost L' θ Λ + E * J.rank

variable [NeZero n]

def Fills [TopologicalSpace G] (𝒟 : Set (Pt n)) (α κ : ℝ) : Prop := ∀ Y ⊆ 𝒟, Local.Tame Y → ∀ C, ∃ F, ∀ Θ, ∃ V ∈ 𝓝 (1 : G), ∃ r > 0, ∀ g, ∀ z ∈ Y,
  ∃ Z : Bop K, Bop.IsProj Z ∧ P.new * Z = Z ∧ Z.On P.freeᶜ ∧ α ≤ Z.rank ∧
    ∀ u ∈ V, ∀ y ∈ Y, apart z y ≤ r → ∀ θ ∈ Ioc 0 Θ, ∀ L ∈ P.inst C θ (g * u) y, cost L θ (P.old ⊔ Z.lattice) ≤ κ * θ + F

end Problem

def Problem.Moves [AdicField σ K] (P : Problem K n G) (C C₀ : ℝ) (V : Set (Pt n)) (u : G) (γ : SL(n, ℚ_[ℓ])) : Prop :=
  ∀ (g) (z : V) (Θ), ∀ θ > 0, ∀ L ∈ P.inst C θ (u * g) (γ • z.1),
    ∃ L' : V → K.Mod Unit, IsAnalytic P.sites Θ L' ∧ (∀ y : V, L' y ∈ P.inst C₀ θ g y) ∧ P.Below (P.scale * C) θ L (L' z)

def Uniform [NeZero n] [AdicField σ K] (toG : Γ →* G) (toSL : Γ →* SL(n, ℚ_[ℓ])) (𝒟 : Set (Pt n)) (𝒬 : Set (Problem K n G)) : Prop :=
  ∃ b : GL (Fin n) ℚ_[ℓ], ∀ j, ∀ c > 0, ∀ V ⊆ 𝒟, Local.Tame V → (∀ z ∈ V, c ≤ Local.margin j (z.translate b)) → ∃ C₀, ∀ γ, ∀ᶠ C in atTop,
    ∀ P ∈ 𝒬, P.Moves C C₀ V (toG γ) (toSL γ)

end SteinbergForms.Filling.Chow
