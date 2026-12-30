import Gln.Results.Clauses.AutomorphicForms.MaassForms.Statement

set_option autoImplicit false

open NumberField Filter Complex
open UpperHalfPlane hiding I
open scoped ComplexConjugate ContDiff

namespace MainClauses.ArithmeticGeometry.MaassFormsAdelic
open GeneralLinearForms.MainStatements₂ GeneralLinearForms.MainStatements₂.Classical2
open GeneralLinearForms.ClassicalForms (glLaplacian)
open GeneralLinearForms.MainStatements₂.Least2 (Eigenspace)
open Quarter (maassHecke)

def St_laplacian : Prop := ∀ f : ℍ → ℂ, (RamanujanSelberg.SmoothAt (MonoidHom.id _) (lift f) ↔ ContDiffOn ℝ ∞ (f ∘ ofComplex) {z : ℂ | 0 < z.im}) ∧
  (ContDiffOn ℝ ∞ (f ∘ ofComplex) {z : ℂ | 0 < z.im} → glLaplacian (MonoidHom.id _) (lift f) 1 = -Laplacian.laplacian (f ∘ ofComplex) I)

def St_spaces : Prop := St_laplacian → Classical2.Free → ∀ N > 0, ∀ χ : DirichletCharacter ℂ N,
  (∀ (t : ℝ) f, IsMaassForm χ (1 / 4 + (t : ℂ) ^ 2) f → lift f ∈ Eigenspace 1 χ (1 / 4 + (t : ℂ) ^ 2)) ∧
  ∀ μ, ∀ φ ∈ Eigenspace 1 χ μ, (∃! f, lift f = φ) ∧ ∀ f, lift f = φ → IsMaassForm χ μ f

noncomputable def act {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) (c : ℤ → ℂ) (k : ℤ) : ℂ :=
  (rt n)⁻¹ * ∑ x ∈ n.divisorsAntidiagonal, if (x.1 : ℤ) ∣ k then χ x.1 * x.2 * c (x.2 * (k / x.1)) else 0

def St_expansion : Prop := ∀ t : ℝ, (∀ f c, Expands (.maass t) f c →
    (f ≠ 0 → ∀ g c₁ c₂, Expands (.maass t) g c₁ → Expands (.maass t) g c₂ → c₁ = c₂) ∧
    (∀ N (χ : DirichletCharacter ℂ N) n, Expands (.maass t) (maassHecke χ n f) (act χ n c)) ∧
    Expands (.maass t) ((Kind.maass t).refl f) fun n => c (-n)) ∧
  (AtkinLehner → ∀ N > 0, ∀ (χ : DirichletCharacter ℂ N) f, IsMaassForm χ (1 / 4 + (t : ℂ) ^ 2) f → ∃ c, Expands (.maass t) f c)

def St_relation : Prop := St_expansion → ∀ (t : ℝ) N (χ : DirichletCharacter ℂ N) f,
  (∀ c (p n : ℕ), Expands (.maass t) f c → p.Prime → maassHecke χ p (maassHecke χ n f) = maassHecke χ (p * n) f + if p ∣ n then χ p • maassHecke χ (n / p) f else 0) ∧
  ∀ b e η, Normal (.maass t) χ f b e η → (∀ p : ℕ, p.Prime → maassHecke χ p f = b p • f) → (∀ n, maassHecke χ n f = b n • f) ∧
    (Expands (.maass t) f fun n => (if n < 0 then (-1) ^ e else 1) * b n.natAbs / rt n.natAbs) ∧ ∀ m n, b m * b n = ∑ d ∈ (m.gcd n).divisors, χ d * b (m * n / d ^ 2)

def St_series : Prop := ∀ N (χ : DirichletCharacter ℂ N) (b : ℕ → ℂ), b 0 = 0 → b 1 = 1 → (∀ m n, b m * b n = ∑ d ∈ (m.gcd n).divisors, χ d * b (m * n / d ^ 2)) →
  (∀ p : ℕ, p.Prime → ∃ x y : ℂ, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ x + y = b p ∧ x * y = χ p) → (∀ n, ‖b n‖ ≤ n.divisors.card) ∧ ∀ s : ℂ, 1 < s.re → LSeriesSummable b s ∧
    HasProd (fun p : Nat.Primes => (1 - b p * ((p : ℕ) : ℂ) ^ (-s) + χ (p : ℕ) * (((p : ℕ) : ℂ) ^ (-s)) ^ 2)⁻¹) (LSeries b s)

def St_inflation : Prop := (∃ σ, IsConjugation σ) ∧ ∀ (d : ℕ) (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (R : Gal(E/ℚ) →* GL (Fin d) ℂ),
  (∃ r : GaloisRep ℚ ℂ d, IsInflationOf r R) ∧ ∀ r : GaloisRep ℚ ℂ d, IsInflationOf r R → Set.range r = Set.range R ∧
    (∀ β a, IsArtin R β a → ∀ v : RamanujanSelberg.Pl ℚ, (β (nm v)).card = d → HasPolynomial r v (monic (β (nm v)))) ∧
    ∀ σ, IsConjugation σ → ∃ (τ : E →+* ℂ) (s : Gal(E/ℚ)), (∀ y, τ (s y) = conj (τ y)) ∧ r σ = R s

def St_finite : Prop := ∀ (d : ℕ) (r : GaloisRep ℚ ℂ d),
  (∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E) (R : Gal(E/ℚ) →* GL (Fin d) ℂ), IsInflationOf r R) ∧
  ∀ r' : GaloisRep ℚ ℂ d, (∀ σ, (r' σ).val.trace = (r σ).val.trace) → ∃ A, ∀ σ, r' σ = A * r σ * A⁻¹

end MainClauses.ArithmeticGeometry.MaassFormsAdelic
