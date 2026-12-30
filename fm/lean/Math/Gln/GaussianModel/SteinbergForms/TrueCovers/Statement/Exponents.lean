import Gln.GaussianModel.SteinbergForms.Statement.Rational
import Gln.GaussianModel.FiniteCovers.Statement.AlgebraicCuspForms
import Mathlib.Analysis.Matrix.Normed

noncomputable section
namespace SteinbergForms.Statement
open NumberField
open SteinbergRankThree.Statement (Adeles)
open FiniteCoverTheory.Statement (infiniteAdele atEmbedding)
open scoped ContDiff Matrix.Norms.Operator

variable {n : ℕ} {𝕜 R : Type} [RCLike 𝕜] [Ring R]

def entryDeriv (i j : Fin n) (f : Matrix (Fin n) (Fin n) 𝕜 → ℂ) (A : Matrix (Fin n) (Fin n) 𝕜) : ℂ :=
  letI along (z : 𝕜) := deriv (fun t : ℝ => f (A + t • Matrix.single i j z)) 0
  (along 1 - Complex.I * along RCLike.I) / Module.finrank ℝ 𝕜

def cayley (f : Matrix (Fin n) (Fin n) 𝕜 → ℂ) (A : Matrix (Fin n) (Fin n) 𝕜) : ℂ :=
  ∑ π : Equiv.Perm (Fin n), (π.sign : ℤ) * Fin.foldr n (fun j => entryDeriv (π j) j) f A

variable (emb : Matrix (Fin n) (Fin n) 𝕜 → R) (φ : Rˣ → ℂ)

open Classical in
def around (g : Rˣ) (A : Matrix (Fin n) (Fin n) 𝕜) : ℂ := if h : IsUnit (1 + emb A) then φ (g * h.unit) else 0

structure HasExponents (e : Fin n → ℂ) : Prop where
  smooth (g) : ContDiffAt ℝ ∞ (around emb φ g) 0
  capelli (g) (s : ℂ) : cayley (fun A => RCLike.map 𝕜 ℂ (1 + A).det ^ s * around emb φ g A) 0 = (∏ i, (s + e i + (n - 1) / 2)) * φ g

def IsAlgebraicAt (a : ℕ) : Prop := ∃ h : Fin n → ℕ, (∀ i, h i ≤ a) ∧ HasExponents emb φ fun i => h i - a / 2

open scoped AdeleRing

def Eigenform.IsAlgebraic {F D : Type} [Field F] [NumberField F] [DivisionRing D] [Algebra F D] (f : Eigenform n F D) (a : ℕ) : Prop :=
  ∀ σ : F →+* ℂ, ∃ emb : Matrix (Fin n) (Fin n) ℂ →ₙ+* Adeles F D,
    (∀ z, emb (Matrix.scalar _ z) = algebraMap 𝔸[F] _ (infiniteAdele (atEmbedding σ z))) ∧ IsAlgebraicAt emb f.φ a

def CuspForm.IsAlgebraic (f : CuspForm n) (a : ℕ) : Prop :=
  IsAlgebraicAt (fun A : Matrix (Fin n) (Fin n) ℝ => A.map fun x => infiniteAdele (F := ℚ) (algebraMap ℝ _ x)) f.φ a

end SteinbergForms.Statement
