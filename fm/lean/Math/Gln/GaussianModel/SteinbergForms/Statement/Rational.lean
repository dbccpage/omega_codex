import Gln.GaussianModel.SteinbergForms.Statement.Algebra
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.Statement
import Gln.GaussianModel.FiniteCovers.Statement.GaloisEigenvalues

noncomputable section
namespace SteinbergForms.Statement
open NumberField IsDedekindDomain Filter Matrix
open SteinbergRankThree.Statement (charAt hecke)
open RamanujanBound.Statement (maximalCompact matrixAt IsCuspForm HasSatake)
open AutomorphicGLn.Statement (RationalCuspForms AllForms AllSatisfyClassicalTheorems)
open LanglandsGroupTheory.Statement (tensor symmetric exterior)
open scoped AdeleRing

variable (n : ℕ) (v : HeightOneSpectrum (𝓞 ℚ))

def iwahori : Subgroup (GL (Fin n) (v.adicCompletion ℚ)) := .closure {k | k ∈ maximalCompact n v ∧ ∀ i j, j < i → Valued.v (k.1 i j) < 1}

def reflections : Set (GL (Fin n) (v.adicCompletion ℚ)) := {m | ∃ (i j : Fin n) (x : v.adicCompletion ℚ),
  m.1 = 1 - single i i 1 - single j j 1 + single i j x + single j i x⁻¹ ∧
    (j.1 = i.1 + 1 ∧ x = 1 ∨ j.1 = 0 ∧ i.1 + 1 = n ∧ Valued.v x = WithZero.exp (-1 : ℤ))}

structure CuspForm where
  φ : GL (Fin n) 𝔸[ℚ] → ℂ
  cusp : IsCuspForm φ
  ω : IdeleClassGroup (𝓞 ℚ) ℚ →ₜ* Circle
  central (z : 𝔸[ℚ]ˣ) (g) : φ (GeneralLinearGroup.scalar (Fin n) z * g) = ω z * φ g
  α : HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ
  eigen : ∀ᶠ v in cofinite, HasSatake v φ (α v)

namespace CuspForm
variable {n} (f : CuspForm n) (v : HeightOneSpectrum (𝓞 ℚ))

def satake : Multiset ℂ := Finset.univ.val.map (f.α v)

def Steinberg : Prop := ∃ χ : IdeleClassGroup (𝓞 ℚ) ℚ →ₜ* Circle, ∀ g,
  letI ψ (x : GL (Fin n) (v.adicCompletion ℚ)) : ℂ := χ (IdeleClassGroup.ofAdicCompletion (𝓞 ℚ) ℚ v x.det) * f.φ (g * matrixAt v x)
  (∀ k ∈ iwahori n v, ψ k = f.φ g) ∧ ∀ m ∈ reflections n v, hecke (iwahori n v) m ψ = -f.φ g

end CuspForm

def Transfer : Prop := ∀ (n : ℕ) (f : CuspForm n) (ℓ : HeightOneSpectrum (𝓞 ℚ)) (χ) (F D : Type) [Field F] [NumberField F] [IsCMField F] [DivisionRing D]
  [Algebra F D], Admissible n F D → Presentation n ℓ.asIdeal.absNorm F D → f.Steinberg ℓ → ∃ g : Eigenform n F D,
    (∀ᶠ w : HeightOneSpectrum (𝓞 F) in cofinite, ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (k : ℕ), w.asIdeal.absNorm = v.asIdeal.absNorm ^ k →
      ∀ i, g.α w i = (charAt v χ * f.α v i) ^ k) ∧
    ((∀ᶠ w in cofinite, ∏ i, g.α w i = 1) → g.IsSteinberg)

variable (Q : RationalCuspForms)

def parameters (π : Q.Form) (v : HeightOneSpectrum (𝓞 ℚ)) : Multiset ℂ := Q.α π v.asIdeal.absNorm

def HasSteinbergPrime (π : Q.Form) : Prop := ∃ n ≥ 3, ∃ (f : CuspForm n) (ℓ : _), f.Steinberg ℓ ∧ parameters Q π =ᶠ[cofinite] f.satake

inductive IsMixed : (HeightOneSpectrum (𝓞 ℚ) → Multiset ℂ) → Prop
  | form {π} : HasSteinbergPrime Q π → IsMixed (parameters Q π)
  | object {α} : LanglandsGroupTheory.Statement.IsObject α → IsMixed α
  | tensor {α β} : IsMixed α → IsMixed β → IsMixed fun v => tensor (α v) (β v)
  | symmetric {α} (m : ℕ) : IsMixed α → IsMixed fun v => symmetric m (α v)
  | exterior {α} (m : ℕ) : IsMixed α → IsMixed fun v => exterior m (α v)
  | sum {α β} : IsMixed α → IsMixed β → IsMixed fun v => α v + β v
  | dual {α} : IsMixed α → IsMixed fun v => (α v).map (·⁻¹)

structure OverRationals : Prop where
  riemann {π} : HasSteinbergPrime Q π → ∀ s, 0 ≤ meromorphicOrderAt (Q.Λ π) s ∧ (0 < meromorphicOrderAt (Q.Λ π) s → s.re = 1 / 2)
  tensors {α} : IsMixed Q α → LanglandsGroupTheory.Statement.Riemann α
  galois {π} (w : ℕ) : HasSteinbergPrime Q π → (∀ m ∈ Q.μ π, ∃ k : ℤ, m = w / 2 + k) →
    ∃ a, FiniteCoverTheory.Statement.IsWeil (parameters Q π) a ∧ FiniteCoverTheory.Statement.IsCompatible (parameters Q π) (Q.rank π) a

def ConditionalRationalSteinbergTheorem : Prop := ∀ (Q : RationalCuspForms) (A : AllForms), AllSatisfyClassicalTheorems Q A → Transfer → OverRationals Q

end SteinbergForms.Statement
