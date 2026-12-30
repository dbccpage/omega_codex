import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.LFunctionHypotheses

noncomputable section
namespace AutomorphicGLn.Statement
open NumberField Complex Filter Polynomial

namespace Forms
variable {k : Type} [Field k] [NumberField k] (F : Forms k)

def twists (N : ℕ) (bad : Finset ℕ) : Set F.Form :=
  {σ | F.IsRegular σ ∧ F.rank σ = N ∧ (Ideal.absNorm (F.cond σ)).primeFactors ⊆ bad}

def HolIn (M : Power k → ℂ) (δ A : ℝ) (N : ℕ) : Prop :=
  ∀ bad, ∃ c, ∀ σ ∈ F.twists N bad, ∃ L, HolomorphicContinuationBound (M * F.seq σ) δ A c (Ideal.absNorm (F.cond σ)) (F.archConductor σ) L

def IsNice (M : Power k → ℂ) (S : Finset ℕ) : Prop :=
  ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ A ≥ 0, ∃ᶠ N in atTop, Odd N ∧ ∀ bad ⊇ S, ∃ c, ∀ σ ∈ F.twists N bad,
    ∃ L, HolomorphicContinuationBound (M * F.seq σ) δ A c (Ideal.absNorm (F.cond σ)) (F.archConductor σ) L ∧ TwistFunctionalEquation δ c bad L

def AverageTheorem : Prop :=
  ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ A ≥ 0, ∀ᶠ N in atTop, Odd N → ∀ M : Power k → ℂ, (∃ C, ∀ n, ‖M n‖ ≤ C) → F.HolIn M δ A N →
    ∃ l : Multiset F.Form, ∃ δ' > (0 : ℝ), Summable fun n => ‖M n - (l.map (F.seq · n)).sum‖ ^ 2 * (size n : ℝ) ^ (δ' - 1)

def ConverseTheorem : Prop :=
  ∀ (M : Power k → ℂ) (S : Finset ℕ), (∃ C, ∀ n, ‖M n‖ ≤ C) → F.IsNice M S →
    ∃ l : Multiset F.Form, ∀ n : Power k, below n.1 ∉ S → ¬(below n.1 : ℤ) ∣ NumberField.discr k → M n = (l.map (F.seq · n)).sum

end Forms

abbrev AllForms := ∀ (k : Type) [Field k] [NumberField k] [IsImaginaryQuadratic k], Forms k

def ObeysRiemann (a : ℝ) (Λ : ℂ → ℂ) : Prop :=
  Meromorphic Λ ∧ ∀ s, (meromorphicOrderAt Λ s < 0 → s = a ∨ s = a + 1) ∧ (0 < meromorphicOrderAt Λ s → s.re = a + 1 / 2)

namespace RationalCuspForms
variable (Q : RationalCuspForms)

def ConverseTheorem (F : AllForms) : Prop :=
  ∀ (d : ℕ) (S : Finset ℕ) (t : ℕ → Multiset ℂ), (∀ p : ℕ, p.Prime → p ∉ S → (t p).card = d ∧ ∀ z ∈ t p, ‖z‖ = 1) →
    (∀ (k : Type) [Field k] [NumberField k] [IsImaginaryQuadratic k],
      (F k).IsNice (baseChange S t) (S ∪ (NumberField.discr k).natAbs.primeFactors)) →
    ∃ l, (l.map Q.rank).sum = d ∧ ∀ p : ℕ, p.Prime → p ∉ S → Q.params l p = t p ∧ ∀ π ∈ l, ¬p ∣ Q.cond π

end RationalCuspForms

end AutomorphicGLn.Statement
