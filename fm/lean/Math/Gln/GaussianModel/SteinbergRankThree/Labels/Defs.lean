import Gln.GaussianModel.SteinbergRankThree.Adic.OrdinaryOperator
import Gln.GaussianModel.SteinbergRankThree.Labels.Jets
import Gln.GaussianModel.SteinbergRankThree.Labels.CutAxioms

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms Half Filter Matrix MeasureTheory
open scoped Kronecker Pointwise

variable [Datum] {σ : Scale} {ι U : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] {α P : Type} [Leaf P]
  {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

def Spanned (R : Chart ι) (Λ : ∀ i, Set (α → ι i → Cl)) (s : α → Bop K) : Prop :=
  ∀ (A : Finset α) (q : α → ∀ i, Matrix (ι i) (ι i) Cl), (∀ a ∈ A, Ordinary (q a)) →
    (∀ᶠ i in σ.𝒰, ∀ v ∈ Λ i, ‖∑ a ∈ A, q a i *ᵥ v a‖ ≤ 1) → ‖∑ a ∈ A, ordOp K R (q a) * s a‖ ≤ 1

structure IsTame (R : Chart fun i => Jet P (σ.N i)) (S : Set Site) (c : P → Bop K) : Prop where
  «on» (z) : (c z).On (S ∪ R.sites)
  spanned {U : σ → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] (R' : Chart U) (d : Disjoint R.sites R'.sites) {α : Type} (z : α → P)
    (ρ : ℕ) {Λ : ∀ i, Set (α → Jet P (σ.N i) × U i → Cl)} {s : α → Bop K} : Disjoint S R'.sites →
    (∀ᶠ i in σ.𝒰, ∀ f ∈ Integral ⊥ (region P ρ), ∀ v ∈ Λ i, (fun a => (jetMul (σ.N i) (z a) f ⊗ₖ 1) *ᵥ v a) ∈ Λ i) →
    Spanned (R.tens R' d) Λ s → Spanned (R.tens R' d) Λ fun a => c (z a) * s a

variable (K P) (Γ : Type) [Group Γ] [MulAction Γ P] {H : Type} [MulAction Γ H] [MeasureSpace H]

class LeafAction : Prop where
  isFn (γ : Γ) : IsFn ⊥ fun z : P => γ • z

structure Labelling (Z₀ : Set H) where
  sites : Set Site
  countable : sites.Countable
  chart : Chart fun i => Jet P (σ.N i)
  chart_one : ordOp K chart (fun _ => 1) = 1
  disjoint : Disjoint sites chart.sites
  cut : Set H → Bop K
  isCut : IsCut Bop.rank (ProbabilityTheory.cond volume Z₀) cut
  on_cut (Z) : (cut Z).On sites
  norm_cut (Z) : ‖cut Z‖ ≤ 1
  move : Γ → P → Bop K
  move_one (z) : move 1 z = 1
  move_cut (γ z) {Z} : MeasurableSet Z → move γ z * cut Z = cut (γ • Z) * move γ z
  move_mul (γ δ : Γ) (z) : move γ (δ • z) * move δ z = move (γ * δ) z * cut (δ⁻¹ • Z₀)
  tame (γ : Γ) : IsTame chart sites fun z => ordOp K chart (fun i => jetPull (σ.N i) (γ • ·) z) * move γ z

end SteinbergRankThree
