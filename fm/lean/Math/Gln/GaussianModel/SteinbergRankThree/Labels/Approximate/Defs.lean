import Gln.GaussianModel.SteinbergRankThree.Labels.Defs
import Gln.GaussianModel.SteinbergRankThree.Labels.SlowlyVaryingFunctions

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms Half Filter Matrix MeasureTheory
open scoped Kronecker Pointwise

variable [Datum] {σ : Scale} {U : σ → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] {P : Type} [Leaf P]
  {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n t : ℕ}

structure Passes {o : σ → ℕ} (ρ : ℕ) (z : Fin n → P) (q s : Fin n → ∀ i, Matrix (Jet P (o i) × U i) (Jet P (o i) × U i) Cl) : Prop where
  left (a) : Ordinary (q a)
  right (a) : Ordinary (s a)
  norm_le : ∀ᶠ i in σ.𝒰, ∀ f ∈ Integral ⊥ (region P ρ), ∀ u v, ‖(∑ a, q a i * (jetMul (o i) (z a) f ⊗ₖ 1) * s a i : Matrix _ _ Cl) u v‖ ≤ 1

def NearDivisible (ε r : ℝ) (a : K.Map Unit Unit) : Prop := ∃ b, Divisible r b ∧ rk (a - b).range ≤ ε

def NearTame (n : ℕ) (ε : ℝ) (R : Chart fun i => Jet P (t * σ.N i)) (S : Set Site) (c : P → K.Map Unit Unit) : Prop :=
  ∀ {U : σ → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] (R' : Chart U) (d : Disjoint R.sites R'.sites) {m : ℕ} (z : Fin m → P) (q s),
    m ≤ n → Disjoint S R'.sites → (∀ a, z a ∈ region P n) → Passes n z q s →
    (∀ᶠ i in σ.𝒰, ∀ a u v, ‖q a i u v‖ ≤ ℓ ^ (n * t * σ.N i) ∧ ‖s a i u v‖ ≤ ℓ ^ (n * t * σ.N i)) →
      NearDivisible ε (-(t / n)) (∑ a, ordMap K (R.tens R' d) (q a) * c (z a) * ordMap K (R.tens R' d) (s a))

variable (K) {Γ : Type} [Group Γ] [MulAction Γ P] {H : Type} [MulAction Γ H] [MeasureSpace H]

structure NearLabel (Z₀ : Set H) (s : Finset Γ) (𝒵 : Finset (Set H)) (n : ℕ) (R : Chart fun i => Jet P (t * σ.N i)) (S : Set Site) where
  cut : Set H → Bop K
  isCut : IsCut Bop.rank (ProbabilityTheory.cond volume Z₀) cut
  on_cut (Z) : (cut Z).On S
  norm_cut (Z) : ‖cut Z‖ ≤ 1
  c : Γ → P → K.Map Unit Unit
  «on» (γ z) : On (S ∪ R.sites) (c γ z).graph
  one : ∀ z ∈ region P n, rk (c 1 z - 1).range ≤ 1 / n
  comm : ∀ γ ∈ s, ∀ Z ∈ 𝒵, MeasurableSet Z → ∀ z ∈ region P n, rk (c γ z * (cut Z).val - (cut (γ • Z)).val * c γ z).range ≤ 1 / n
  mul : ∀ γ ∈ s, ∀ δ ∈ s, ∀ z ∈ region P n, let p := ordMap K R fun i => jetPull (t * σ.N i) (δ • ·) z
    let p' := ordMap K R fun i => jetPull (t * σ.N i) (δ⁻¹ • ·) (δ • z)
    rk (p * c γ (δ • z) * p' * c δ z - c (γ * δ) z * (cut (δ⁻¹ • Z₀)).val).range ≤ 1 / n
  tame : ∀ γ ∈ s, NearTame n (1 / n) R S (c γ)

class NearLabels : Prop where
  out {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P] [Group Γ] [MulAction Γ P] [LeafAction P Γ]
    [MulAction Γ H] [TopologicalSpace H] [MeasureSpace H] [Transversal Γ H] {Z₀ : Set H} (s : Finset Γ) (𝒵) {n : ℕ} {S : Set Site} :
    Separated P K Γ H → IsWindow Z₀ → 0 < n → S.Countable → S.Infinite → ∀ᶠ t in atTop, ∀ R : Chart fun i => Jet P (t * σ.N i),
      ordMap K R (fun _ => 1) = 1 → Disjoint S R.sites → Nonempty (NearLabel K Z₀ s 𝒵 n R S)

end SteinbergRankThree
