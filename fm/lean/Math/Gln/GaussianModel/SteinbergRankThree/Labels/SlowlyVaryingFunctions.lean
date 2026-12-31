import Gln.GaussianModel.SteinbergRankThree.Adic.Defs
import Gln.GaussianModel.SteinbergRankThree.Labels.Jets
import Gln.GaussianModel.SteinbergRankThree.Labels.CutAxioms
import Gln.GaussianModel.Foundations.Classes.NormalForm

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass Half Filter Topology Matrix
open scoped NNReal Kronecker

variable [Datum] {σ : Scale} {ι ι' : σ → Type} {κ P : Type} [Finite κ] [Leaf P]

structure IsAnalytic (m : P → ∀ i, Matrix (ι i) (ι' i) Cl) : Prop where
  isFn : ∃ 𝕜, ∀ i u v, IsFn 𝕜 fun z => m z i u v
  bounded (ρ : ℕ) : ∃ C : ℝ, ∀ᶠ i in σ.𝒰, ∀ z ∈ region P ρ, ∀ u v, ‖m z i u v‖ ≤ Real.exp (C * σ.N i)

def actOn {V : σ → Type} (μ : ∀ i, (P → Cl) → Matrix (V i) (V i) Cl) (m : P → ∀ i, Matrix (ι i) (ι' i) Cl) (i : σ) :
    Matrix (V i × ι i) (V i × ι' i) Cl := .of fun p q => μ i (fun z => m z i p.2 q.2) p.1 q.1

def onJets (η : ℝ) (z : P) (m : P → ∀ i, Matrix (ι i) (ι' i) Cl) := actOn (fun i => jetMul ⌊η * σ.N i⌋₊ z) m

def IsSlowFamily [∀ i, Fintype (ι i)] {J : Type} (m : J → P → ∀ i, Matrix (ι i) (ι i) Cl) : Prop :=
  ∀ (ρ : ℕ), ∀ ε > 0, ∀ᶠ η in 𝓝[>] 0, ∀ z ∈ region P ρ, ∃ T : P → ∀ i, Matrix (ι i) (ι i) Cl,
    (∃ 𝕜, ∀ i u v, IsFn 𝕜 fun y => T y i u v) ∧ Ordinary (onJets η z T) ∧ 1 - ε ≤ ordRank (onJets η z T) ∧
      ∀ j, ordRank (onJets η z fun y i => T y i * m j y i - m j z i * T y i) ≤ ε

variable (σ P) in
structure Problem where
  Basis : σ → Type
  [fintype : ∀ i, Fintype (Basis i)]
  [decEq : ∀ i, DecidableEq (Basis i)]
  chart : Chart Basis
  Index : Type
  [finite : Finite Index]
  mat : Index → P → ∀ i, Matrix (Basis i) (Basis i) Cl
  analytic (j) : IsAnalytic (mat j)
  slow : IsSlowFamily mat

attribute [instance] Problem.fintype Problem.decEq
attribute [instance] Problem.finite

variable {K : Lin} [Tensor K] [AdicAction σ K]

variable (K P κ) in
structure Formula extends Problem σ P where
  chart_one : ordMap K chart (fun _ => 1) = 1
  expr : Expr (On (L := K) (↑chart.sites)ᶜ) (fun _ : Index => Unit ⊕ Unit) κ

def Formula.value (F : Formula κ P K) (z : P) : K.Sub κ := F.expr.eval (.id _) fun j => (ordMap K F.chart (F.mat j z)).graph

def IsSlow (A : P → K.Sub κ) : Prop := ∀ S : Set Site, S.Countable → ∀ (ρ : ℕ), ∀ ε > 0, ∃ F : Formula κ P K,
  Disjoint S F.chart.sites ∧ ∀ z ∈ region P ρ, dist (F.value z) (A z) ≤ ε

variable (P) in
def generic : Filter P := ⨅ (s : Set P) (_ : ∀ (𝕜 : Coef) (z : P), 𝕜.Has z → ∀ r > 0, ∃ y ∈ disc z r, 𝕜.Has y ∧ ∃ r' > 0, disc y r' ⊆ s), 𝓟 s

variable (Γ : Type) [Group Γ] [MulAction Γ P] {H : Type} [MulAction Γ H] [TopologicalSpace H]

structure IsEquivariant (A : H → P → K.Sub Unit) : Prop where
  slow (g) : IsSlow (A g)
  smul (γ : Γ) (g z) : A (γ • g) (γ • z) = A g z
  continuous (g) (ρ : ℕ) : ∀ ε > 0, ∀ᶠ g' in 𝓝 g, ∀ z ∈ region P ρ, dist (A g' z) (A g z) ≤ ε

variable (K P H) in
def Separated : Prop := ∀ g g' : H, g ≠ g' → ∃ A : H → P → K.Sub Unit, IsEquivariant Γ A ∧
  ¬Tendsto (fun z => dist (A g z) (A g' z)) (generic P) (𝓝 0)

end SteinbergRankThree
