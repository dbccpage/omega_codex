import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.PrimePowers
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.ConverseTheorem

noncomputable section
namespace AutomorphicGLn.Converse
open AutomorphicGLn.Statement Filter Real Polynomial

variable {k : Type} [Field k] [NumberField k]

def j₀ (K : ℕ) : ℕ := 2 * (K ^ 2 + 1)

variable (k) in
open Classical in
def bin (K : ℕ) (ex : Finset ℕ) (x : ℝ) : Finset (Power k) :=
  {n ∈ upTo k (x + 1 / (4 * K)) | deg n ∈ Set.Ico x (x + 1 / (4 * K)) ∧ below n.1 ∉ ex ∧ n.2 ≤ j₀ K}

theorem mem_bin {K : ℕ} {ex : Finset ℕ} {x : ℝ} {n : Power k} :
    n ∈ bin k K ex x ↔ deg n ∈ Set.Ico x (x + 1 / (4 * K)) ∧ below n.1 ∉ ex ∧ n.2 ≤ j₀ K := by
  classical
  rw [bin, Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => mem_upTo.2 h.1.2.le

variable (F : Forms k)

def HasMeanSquares : Prop :=
  ∀ K, ∃ C : ℝ, ∀ᶠ Y in atTop, ∀ τ ∈ F.small K Y, ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ s : Finset (Power k),
    ∑ n ∈ s, log (ResidueFieldSize n.1) * ‖F.seq τ n‖ ^ 2 * exp (-(1 + ε) * deg n) ≤ C * (1 / ε + log Y)

variable {F} in
def ZeroRepulsion (P : F.ImaginaryQuadraticCuspFormHypotheses) : Prop :=
  ∀ K, ∃ c : ℝ, ∀ᶠ Y in atTop, ∀ σ ∈ F.small K Y, ∀ x ≥ c * log Y, ∀ Z : Finset (F.Form × ℂ),
    (∀ z ∈ Z, z.1 ∈ F.small K Y ∧ 1 / 2 ≤ z.2.re ∧ z.2.re < 1 ∧ |z.2.im| ≤ Y) →
    ∑ z ∈ Z, analyticOrderNatAt (P.L σ z.1) z.2 * exp (-(1 - z.2.re) * x) ≤ 1 - Y ^ (-c)

open Classical in
structure IsDual (K : ℕ) (ex : Finset ℕ) (B Y x : ℝ) (u : F.Form → ℝ → Power k → ℂ) : Prop where
  moments : ∀ τ ∈ F.small K Y, ∀ ξ ∈ Set.Icc x (x + 1 / (4 * K)), ∀ τ' ∈ F.small K Y, ∀ φ : ℂ[X], φ.natDegree ≤ Y →
    ∑ n ∈ bin k K ex x, u τ ξ n * shift (F.seq τ') (1 / 2) n * φ.eval (deg n : ℂ) = if τ' = τ then φ.eval (ξ : ℂ) else 0
  norm : ∀ τ ∈ F.small K Y, ∀ ξ ∈ Set.Icc x (x + 1 / (4 * K)), √(∑ n ∈ bin k K ex x, ‖u τ ξ n‖ ^ 2) ≤ Y ^ B
  poly (τ n) : ∃ φ : ℂ[X], φ.natDegree ≤ Y ∧ ∀ ξ : ℝ, u τ ξ n = φ.eval (ξ : ℂ)

def HasDualSums : Prop :=
  ∀ K ≥ 1, ∃ B ≥ (1 : ℝ), ∀ ex, ∀ᶠ Y in atTop, (F.small K Y).Finite ∧ (F.small K Y).ncard ≤ Y ^ B ∧
    ∀ x ∈ Set.Icc (B * log Y) Y, ∃ u, IsDual F K ex B Y x u

def HasSieves : Prop :=
  ∀ K : ℕ, 2 ≤ K → ∀ η > (0 : ℝ), ∀ᶠ N : ℕ in atTop, Odd N → ∀ p : ℕ, p.Prime → ¬(p : ℤ) ∣ NumberField.discr k →
    ∃ ex : Finset ℕ, p ∉ ex ∧ ∃ θ C : ℝ, ∀ c ≥ (1 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ D : ℝ in atTop, ∃ w, IsFamily F K N ex θ c D w ∧
      ∃ G ⊆ w.support, 1 - ε ≤ ∑ σ ∈ G, w σ ∧ ∀ (i : ℕ) (x : ℝ), x = i / (4 * K) → x ≤ K * D / 4 → ∀ u : Power k → ℂ,
        ∑ σ ∈ G, w σ * ‖∑ n ∈ bin k K ex x, u n * (F.seq σ n - drift n)‖ ≤
          C * exp (η * x) * √(∑ n ∈ bin k K ex x, ‖u n‖ ^ 2)

end AutomorphicGLn.Converse
