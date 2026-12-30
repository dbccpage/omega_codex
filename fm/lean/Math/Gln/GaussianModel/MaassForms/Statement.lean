import Mathlib

noncomputable section
namespace Maass.Statement
open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups Laplacian ContDiff ComplexConjugate

structure IsCuspForm (N : ℕ) (f : ℍ → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ (f ∘ ofComplex) {z : ℂ | 0 < z.im}
  laplace : ∃ μ : ℂ, ∀ z : ℍ, -z.im ^ 2 * Δ (f ∘ ofComplex) z = μ * f z
  invariant : ∀ γ ∈ Gamma0 N, ∀ z : ℍ, f (γ • z) = f z
  growth (γ : SL(2, ℤ)) : ∃ n : ℕ, (fun z => f (γ • z)) =O[atImInfty] fun z => z.im ^ n
  cuspidal (γ : SL(2, ℤ)) (z : ℍ) : ∫ x in (0 : ℝ)..N, f (γ • (x +ᵥ z)) = 0

def hecke (N n : ℕ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  (∑ d ∈ n.divisors with (n / d).Coprime N, ∑ b ∈ .range d, f (ofComplex ((n / d * z + b) / d))) / √n

def petersson (N : ℕ) (f g : ℍ → ℂ) : ℂ :=
  ∑ᶠ γ : SL(2, ℤ) ⧸ Gamma0 N, ∫ z in ModularGroup.fd, f (γ.out⁻¹ • z) * conj (g (γ.out⁻¹ • z))

structure IsEigenform (N : ℕ) (f : ℍ → ℂ) (a : ℕ → ℂ) : Prop extends IsCuspForm N f where
  ne_zero : f ≠ 0
  eigen : ∀ n > 0, hecke N n f = a n • f

structure IsNewform (N : ℕ) (f : ℍ → ℂ) (a : ℕ → ℂ) : Prop extends IsEigenform N f a where
  new (M d : ℕ) (g : ℍ → ℂ) : M < N → M * d ∣ N → IsCuspForm M g → petersson N f (fun z => g (ofComplex (d * z))) = 0

def ObeysRiemann (a : ℕ → ℂ) : Prop := ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (L s)) ∧
  ∀ s : ℂ, 0 < s.re → L s = 0 → s.re = 1 / 2

def Riemann : Prop := ∀ N ℓ : ℕ, ℓ.Prime → ℓ ∣ N → ¬ℓ ^ 2 ∣ N → ∀ f a, IsNewform N f a → ObeysRiemann a

def NewformsExist : Prop := ∀ ℓ : ℕ, ℓ.Prime → ∃ f a, IsNewform ℓ f a

end Maass.Statement
