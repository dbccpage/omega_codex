import Gln.GaussianModel.Foundations.Defs.TensorSubobjectAxioms
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section

namespace RamanujanBound.Labels

open GaussianFoundations MeasureTheory Set

variable {L : Lin} {Γ Ω G : Type} [SMul Γ Ω] [MeasurableSpace Ω] [Group G]

variable (L) in
structure Density [Ranked L] where
  step : ℝ → L.Sub Unit
  antitone : Antitone step
  total : ∫ t in Ioi 0, rk (step t) = 1

def Density.mass [Ranked L] (ψ : Density L) (Z : L.Sub Unit) : ℝ := ∫ t in Ioi 0, rk (ψ.step t ⊓ Z)

def Density.distance [Ranked L] (ψ φ : Density L) : ℝ := ∫ t in Ioi 0, dist (ψ.step t) (φ.step t)

variable (L) in
structure Test where
  n : ℕ
  F : ℕ → L.Sub Unit
  mono : Monotone F
  zero : F 0 = ⊥
  last : F n = ⊤
  guess : ℕ → Bool

def Test.chance [Ranked L] (T : Test L) (ψ : Density L) : ℝ :=
  ∑ i ∈ Finset.range T.n with T.guess i, (ψ.mass (T.F (i + 1)) - ψ.mass (T.F i))

variable (L) in
structure Family [Sited L] (a : Γ → Ω → G) (S : Finset G) (Ω₀ : Set Ω) (ε : ℝ) (n : ℕ) where
  Y : Type
  U : Type
  [finiteY : Finite Y]
  [nonemptyY : Nonempty Y]
  [finiteU : Finite U]
  act : G → Equiv.Perm Y
  act_mul : ∀ g ∈ S, ∀ h ∈ S, g * h ∈ S → act (g * h) = act g * act h
  u : SimpleFunc Ω U
  sites : ℕ → Set Site
  disjoint (i j) : i < j → j < n → Disjoint (sites i) (sites j)
  ψ : Y → U → ℕ → Density L
  on (y u t) : ∀ j < n, On (sites j) ((ψ y u j).step t)
  prod : Y → U → ℕ → Density L
  prod_zero (y u) : (prod y u 0).step 1 = ⊤
  prod_succ (y u) : ∀ j < n, ∀ s > 0, ∀ t > 0, (prod y u j).step s ⊓ (ψ y u j).step t ≤ (prod y u (j + 1)).step (s * t)
  move (γ ω y) : ω ∈ Ω₀ → γ • ω ∈ Ω₀ → a γ ω ∈ S → ∀ j ≤ n, (prod (act (a γ ω) y) (u (γ • ω)) j).distance (prod y (u ω) j) ≤ ε

attribute [instance] Family.finiteY Family.nonemptyY Family.finiteU

variable [Sited L] {a : Γ → Ω → G} {S : Finset G} {Ω₀ : Set Ω} {ε : ℝ} {n : ℕ}

def Family.Tells (Φ : Family L a S Ω₀ ε n) (r : ℕ) (A B : Set Ω) : Prop :=
  ∀ y j, j + r ≤ n → ∃ i ∈ Ico j (j + r), ∃ T : Test L, (∀ k, On (Φ.sites i) (T.F k)) ∧
    (∀ ω ∈ A, 2 / 3 ≤ T.chance (Φ.ψ y (Φ.u ω) i)) ∧ ∀ ω ∈ B, T.chance (Φ.ψ y (Φ.u ω) i) ≤ 1 / 3

variable (L a) in
def HasLogarithmicTests (μ : Measure Ω) : Prop :=
  ∀ (S : Finset G) (κ : Type) [Finite κ] (P : SimpleFunc Ω κ), ∀ ε > 0, ∃ (Ω₀ : Set Ω) (κ' : Type) (_ : Finite κ') (Q : SimpleFunc Ω κ') (r : ℕ),
    MeasurableSet Ω₀ ∧ μ.real Ω₀ᶜ ≤ ε ∧ ∀ C : ℝ, ∃ (n : ℕ) (Φ : Family L a S Ω₀ ε n), C * (1 + Real.log (Nat.card Φ.U)) ≤ n ∧
      ∀ ω ∈ Ω₀, ∀ ω' ∈ Ω₀, P ω ≠ P ω' → Φ.Tells r (Ω₀ ∩ Q ⁻¹' {Q ω}) (Ω₀ ∩ Q ⁻¹' {Q ω'})

end RamanujanBound.Labels
