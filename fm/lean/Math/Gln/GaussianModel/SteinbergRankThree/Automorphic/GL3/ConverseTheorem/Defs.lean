import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.CuspForms

noncomputable section
namespace AutomorphicGLn.Converse
open AutomorphicGLn.Statement MvPolynomial Filter

variable (k : Type) [Field k] [NumberField k]

abbrev Poly := MvPolynomial (Power k) ℂ

variable {k}

def conjPower (n : Power k) : Power k := (bar n.1, n.2)

def deg (n : Power k) : ℝ := Real.log (size n)

def monomialDegree : (Power k →₀ ℕ) →+ ℝ := Finsupp.weight deg

def shift (M : Power k → ℂ) (s : ℂ) (n : Power k) : ℂ := M n * Complex.exp (-s * deg n)

open Classical in
def drift (n : Power k) : ℂ := if bar n.1 = n.1 ∧ Odd (n.2 : ℕ) then 1 else 0

def field (c : ℂ) (n : Power k) : Module.End ℂ (Poly k) :=
  LinearMap.mulLeft ℂ (X n) + c • (drift n • 1 + ((n.2 : ℕ) : ℂ) • (pderiv (conjPower n)).toLinearMap)

def wick (c : ℂ) : Poly k →ₗ[ℂ] Poly k :=
  (basisMonomials (Power k) ℂ).constr ℂ fun m => (m.toMultiset.toList.map (field c)).prod 1

def normal : Poly k →ₗ[ℂ] Poly k := wick (-1)

def gauss : Poly k →ₗ[ℂ] ℂ := lcoeff ℂ 0 ∘ₗ wick 1

def translate (a : Power k → ℂ) : Poly k →ₐ[ℂ] Poly k := aeval fun n => X n + C (a n)

structure IsHecke (ex : Finset ℕ) (y : ℝ) (B : Poly k) : Prop where
  avoids : ∀ n ∈ B.vars, below n.1 ∉ ex
  monomialDegree_le : ∀ m ∈ B.support, monomialDegree m ≤ y
  coeff_le (m) : ‖B.coeff m‖ ≤ 1

variable (F : Forms k) (K N : ℕ)

structure IsNarrow (θ D y : ℝ) (b : Poly k) : Prop where
  large : ∀ n ∈ b.vars, Real.exp (θ * D) < below n.1
  near : ∀ m ∈ b.support, |monomialDegree m - y| ≤ 1 / 4
  le : y ≤ K * D / 3
  small (l : Multiset (F.Form × ℝ)) (r : ℕ) : r = (l.map fun x => F.rank x.1).sum → r ≤ K →
    (∀ x ∈ l, F.conductor x.1 ≤ Real.exp (θ * D) ∧ |x.2| ≤ N) → ∀ m, monomialDegree m < y - r * D / 3 → 1 ≤ r →
    ‖(translate (l.map fun x => shift (F.seq x.1) (x.2 + 1 / 2)).sum b).coeff m‖ ≤ Real.exp (-D ^ 2)

def mean (w : F.Form →₀ ℝ) (B : Poly k) : ℂ := ∑ σ ∈ w.support, w σ * eval (F.seq σ) B

structure IsFamily (ex : Finset ℕ) (θ c D : ℝ) (w : F.Form →₀ ℝ) : Prop where
  nonneg (σ) : 0 ≤ w σ
  total : ∑ σ ∈ w.support, w σ = 1
  regular : ∀ σ ∈ w.support, F.IsRegular σ
  rank : ∀ σ ∈ w.support, F.rank σ = N
  ramified : ∀ σ ∈ w.support, (Ideal.absNorm (F.cond σ)).primeFactors ⊆ ex
  cond : ∀ σ ∈ w.support, Ideal.absNorm (F.cond σ) ≤ Real.exp (2 * D)
  arch : ∀ σ ∈ w.support, F.archConductor σ ≤ Real.exp (D / c)
  first (n : Power k) : below n.1 ∉ ex → deg n ≤ D / 4 → 2 * n.2 ≤ N →
    ‖mean F w (X n) - gauss (X n)‖ ≤ Real.exp (-c * D)
  second (n n' : Power k) : below n.1 ∉ ex → deg n ≤ D / 4 → 2 * n.2 ≤ N →
    below n'.1 ∉ ex → deg n' ≤ D / 4 → 2 * n'.2 ≤ N →
    ‖mean F w (X n * X n') - gauss (X n * X n')‖ ≤ Real.exp (-c * D)
  narrow (y : ℝ) (b B : Poly k) : IsNarrow F K N θ D y b → IsHecke ex (y + 1 / 3) b → IsHecke ex (y + 1 / 3) B →
    ‖mean F w (normal b * B) - gauss (normal b * B)‖ ≤ Real.exp (-c * D)

def HasFamilies : Prop :=
  ∀ K ≥ 2, ∀ θ > 0, ∀ᶠ N : ℕ in atTop, Odd N → ∀ p : ℕ, p.Prime → ¬(p : ℤ) ∣ NumberField.discr k →
    ∃ ex : Finset ℕ, p ∉ ex ∧ ∀ c ≥ 1, ∀ᶠ D : ℝ in atTop, ∃ w, IsFamily F K N ex θ c D w

end AutomorphicGLn.Converse
