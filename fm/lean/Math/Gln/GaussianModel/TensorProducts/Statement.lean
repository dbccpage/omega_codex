import Mathlib
import Gln.GaussianModel.AllRanks.Statement

noncomputable section

namespace GaussianTensorProducts.Statement

open NumberField IsDedekindDomain FormsOfAllRanks.Statement Filter

abbrev Primes := HeightOneSpectrum (𝓞 ℚ)

abbrev Primes.val (p : Primes) : ℕ := p.asIdeal.absNorm

variable {J : Type} [Fintype J] (S : Set Primes) (β : Primes → J → ℂ)

def IsEulerProduct (L : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 1 < s.re → HasProd (fun p : {p // p ∉ S} => ∏ j, (1 - β p j / (Primes.val p : ℂ) ^ s)⁻¹) (L s)

def IsRiemann : Prop := ∃ (L : ℂ → ℂ) (T : Finset ℝ) (c : ℝ → ℂ), (∀ s : ℂ, 1 / 2 < s.re → DifferentiableAt ℂ L s ∧ L s ≠ 0) ∧
  IsEulerProduct S β fun s => L s / ∏ t ∈ T, (s - (1 + t * .I)) ^ c t

def HasNoZeros : Prop := ∀ (U : Set ℂ) (L : ℂ → ℂ), IsConnected U → {s | 1 < s.re} ⊆ U → U ⊆ {s | 1 / 2 < s.re} →
  MeromorphicOn L U → IsEulerProduct S β L → ∀ s ∈ U, s.re < 1 → meromorphicOrderAt L s = 0

def HasPrimeSums (a : Primes → ℂ) : Prop := ∃ (T : Finset ℝ) (c : ℝ → ℂ), ∀ ε > (0 : ℝ),
  (fun x : ℝ => (∑ᶠ (p : Primes) (_ : p.val ≤ x), a p * Real.log p.val) - ∑ t ∈ T, c t * (x : ℂ) ^ (1 + t * .I : ℂ)) =O[atTop] fun x => x ^ (1 / 2 + ε)

def RiemannHypothesis : Prop := ∀ (k : ℕ) (n : Fin k → ℕ) (f : ∀ i, Eigenform (n i) ℚ),
  let β (p : Primes) (j : ∀ i, Fin (n i)) := ∏ i, (f i).α p (j i)
  IsRiemann (⋃ i, (f i).S) β ∧ HasNoZeros (⋃ i, (f i).S) β

def PrimeSums : Prop := ∀ (k : ℕ) (n : Fin k → ℕ) (f : ∀ i, Eigenform (n i) ℚ), HasPrimeSums fun p => ∏ i, ∑ j, (f i).α p j

def SmallRanks : Prop := ∀ (k : ℕ) (n m : Fin k → ℕ) (f : ∀ i, Eigenform (n i) ℚ) (F : ∀ i, MvPolynomial (Fin (n i)) ℂ),
  (∀ i, n i ≤ 3 ∧ (F i).IsSymmetric ∨ F i = ∑ j, .X j) → HasPrimeSums fun p => ∏ i, (F i).eval ((f i).α p) / (∏ j, (f i).α p j) ^ m i

def SymmetricPowers : Prop := ∀ (f : Eigenform 2 ℚ) (m : ℕ),
  let β (p : Primes) (j : Fin (m + 1)) := f.α p 0 ^ (j : ℕ) * f.α p 1 ^ (m - j)
  IsRiemann f.S β ∧ HasNoZeros f.S β

end GaussianTensorProducts.Statement
