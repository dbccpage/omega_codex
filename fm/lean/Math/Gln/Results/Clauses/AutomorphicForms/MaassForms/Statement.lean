import Gln.Results.Clauses.AutomorphicForms.Newforms.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Spectrum.LeastEigenvalueStatement
import Gln.GaussianModel.FiniteCovers.Statement.ClassicalModularForms
import Gln.AutomorphicForms.EigenvalueOneQuarter.Statement
import Gln.Functoriality.SmallRank.Statements.CuspForms.Defs

set_option autoImplicit false

open NumberField Filter Complex
open UpperHalfPlane hiding I
open scoped ComplexConjugate Real

noncomputable section
namespace MainClauses.ArithmeticGeometry.MaassFormsAdelic
open GeneralLinearForms.MainStatements₂ GeneralLinearForms.MainStatements₂.Classical2
open GeneralLinearForms.ClassicalForms (IsMaassCuspFormGammaZero LapAt Tm)
open GeneralLinearForms.MainStatements₂.Least2 (Eigenspace Space Part HeckeDeterminantOperator IsSystem Data Tied)
open Quarter (maassHecke)
open FiniteCoverTheory.Statement (heckePolynomial)

def lift (f : ℍ → ℂ) (g : GL (Fin 2) ℝ) : ℂ := f (g • UpperHalfPlane.I)
def cyclotomicIntegers (M : ℕ) : Subalgebra ℤ ℂ := Algebra.adjoin ℤ {exp (2 * π * I / M)}
def IsInflationOf {d : ℕ} (r : GaloisRep ℚ ℂ d) {E : Type} [Field E] [NumberField E] (R : Gal(E/ℚ) →* GL (Fin d) ℂ) : Prop :=
  ∃ ι : E →+* Qbar, ∀ (σ : GaloisGroup ℚ) (s : Gal(E/ℚ)), (∀ x, ι (s x) = σ (ι x)) → r σ = R s
def IsConjugation (σ : GaloisGroup ℚ) : Prop := ∃ ι : Qbar →+* ℂ, ∀ x, ι (σ x) = conj (ι x)

variable {N : ℕ} (χ : DirichletCharacter ℂ N)

def BelongsTo (b : ℕ → ℂ) (e : ℕ) (r : GaloisRep ℚ ℂ 2) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E) (R : Gal(E/ℚ) →* GL (Fin 2) ℂ), IsInflationOf r R ∧ Belongs (.maass 0) χ b R e

structure DefinitionsAgree : Prop where
  alg (μ f) : FiniteCoverTheory.Statement.IsMaassForm χ μ f ↔ IsMaassForm χ μ f
  quarter (f) : Quarter.IsMaassForm N χ f ↔ IsMaassForm χ (1 / 4) f
  up (t : ℝ) (f) : IsMaassForm χ (1 / 4 + (t : ℂ) ^ 2) f → lift f ∈ Eigenspace 1 χ (1 / 4 + (t : ℂ) ^ 2)
  down (μ) : ∀ φ ∈ Eigenspace 1 χ μ, (∃! f, lift f = φ) ∧ ∀ f, lift f = φ → IsMaassForm χ μ f
  zero (f) : (lift f ∈ Space 1 χ {0, 0} ↔ IsMaassForm χ (1 / 4) f) ∧
    ∀ l, IsMaassCuspFormGammaZero (n := 1) χ l (lift f) ∧ LapAt (MonoidHom.id _) (lift f) (1 / 4) ↔ l = {0, 0} ∧ f ≠ 0 ∧ IsMaassForm χ (1 / 4) f
  operators (f n) : Tm (n := 1) χ n (lift f) = lift (maassHecke χ n f) ∧ (n.Prime → ∀ t, hecke (.maass t) χ f n = maassHecke χ n f) ∧
    ∀ μ, IsMaassForm χ μ f → HeckeDeterminantOperator (m := 1) χ n (lift f) = lift (maassHecke χ n f)
  eigenforms (f a) : (∀ μ, FiniteCoverTheory.Statement.IsMaassEigenform χ μ f a ↔ ∃ t : ℝ, μ = 1 / 4 + (t : ℂ) ^ 2 ∧ IsEigenform (.maass t) χ f a) ∧
    ∀ t : ℝ, IsEigenform (.maass t) χ f a ↔ IsMaass χ a (t * I) (lift f)
  expansion (t : ℝ) (f) : IsMaassForm χ (1 / 4 + (t : ℂ) ^ 2) f → f ≠ 0 → ∃! c, Expands (.maass t) f c
  relation (t : ℝ) (f) (p n : ℕ) : IsMaassForm χ (1 / 4 + (t : ℂ) ^ 2) f → p.Prime →
    maassHecke χ p (maassHecke χ n f) = maassHecke χ (p * n) f + if p ∣ n then χ p • maassHecke χ (n / p) f else 0

def Systems : Prop := ∀ (t : ℝ) (x : Data), IsSystem 1 {t * I, -(t * I)} x ↔ ∃ χ : DirichletCharacter ℂ x.f, ∃ f b η,
  Normal (.maass t) χ f b x.e η ∧ (∀ p : ℕ, p.Prime → x.β p = roots χ b p) ∧ lift f ∈ Part 1 χ {t * I, -(t * I)} x.β

structure Coefficients (t : ℝ) (f : ℍ → ℂ) (b : ℕ → ℂ) (e : ℕ) : Prop where
  eigenvalue (n) : maassHecke χ n f = b n • f
  fourier : Expands (.maass t) f fun n => (if n < 0 then (-1) ^ e else 1) * b n.natAbs / rt n.natAbs
  product (m n) : b m * b n = ∑ d ∈ (m.gcd n).divisors, χ d * b (m * n / d ^ 2)
  bound (n) : ‖b n‖ ≤ n.divisors.card
  euler (s : ℂ) : 1 < s.re → LSeriesSummable b s ∧
    HasProd (fun p : Nat.Primes => (1 - b p * ((p : ℕ) : ℂ) ^ (-s) + χ (p : ℕ) * (((p : ℕ) : ℂ) ^ (-s)) ^ 2)⁻¹) (LSeries b s)
  algebraic : t = 0 → ∃ M > 0, ∀ n, b n ∈ cyclotomicIntegers M

def Eigenvalues : Prop := ∀ f, IsMaassForm χ (1 / 4) f → f ≠ 0 → ∃ M > 0,
  (∀ (p : ℕ) (c : ℂ), p.Prime → maassHecke χ p f = c • f → c ∈ cyclotomicIntegers M ∧ (p ∣ N → c = 0 ∨ c ^ M = 1)) ∧
  ∀ a : ℕ → ℂ, (∀ n > 0, maassHecke χ n f = a n • f) → ∀ n > 0, a n ∈ cyclotomicIntegers M

section
variable (κ : Kind) (f : ℍ → ℂ) (a : ℕ → ℂ) {M : ℕ} (ψ : DirichletCharacter ℂ M) (g : ℍ → ℂ) (b : ℕ → ℂ) (e : ℕ) (η : ℂ)

structure IsArtinOf (r : GaloisRep ℚ ℂ 2) : Prop where
  finite : (Set.range r).Finite
  irreducible : Simple fun σ => (r σ).val
  belongs : BelongsTo ψ b e r
  unramified (v) : ¬nm v ∣ N → HasPolynomial r v (heckePolynomial χ a 0 v)
  determinant (σ ζ) (c : ℕ) : IsPrimitiveRoot ζ N → σ ζ = ζ ^ c → (r σ).val.det = χ c
  parity (σ) : IsConjugation σ → (r σ).val = (-1) ^ e
  unique (r' : GaloisRep ℚ ℂ 2) : (∀ᶠ v in cofinite, HasPolynomial r' v (heckePolynomial χ a 0 v)) ↔ ∃ A, ∀ σ, r' σ = A * r σ * A⁻¹

structure IsSource : Prop where
  normal : Normal κ ψ g b e η
  character : ∃ h : M ∣ N, DirichletCharacter.changeLevel h ψ = χ
  eigenvalues (p : ℕ) : p.Prime → ¬p ∣ N → a p = b p
  operators (t n) : κ = .maass t → n.Coprime N → maassHecke χ n f = b n • f
  span : f ∈ Submodule.span ℂ (dil g '' {d | M * d ∣ N})
  parity : κ.refl f = (-1 : ℂ) ^ e • f
  unique (κ' M') (ψ' : DirichletCharacter ℂ M') (g' b' e' η') : Normal κ' ψ' g' b' e' η' → Alike χ a ψ' b' → M' = M ∧ g' = g
  adelic : (∃ φ, IsAdelisation₂ χ a κ.s κ.k f φ ∧ OfLevel N φ) ∧ ∃ ρ : CuspidalRep ℚ, (∀ ρ', Attached κ ψ g b e η ρ' ↔ ρ' = ρ) ∧
    (∀ t, κ = .maass t → ∀ ρ', Tied χ {κ.s, -κ.s} (lift f) ρ' ↔ ρ' = ρ) ∧ ∀ φ, IsAdelisation₂ χ a κ.s κ.k f φ → OfLevel N φ → ∃ φ' ∈ ρ.forms, HEq φ' φ
  vector (k : CharactersWithLocalConditions.Fld) [NumberField k] (σ : k ≃+* ℚ) : ∃ (P : AutomorphicRepresentationsGL.Cusp k (Fin 2)) (i : RamanujanSelberg.G ℚ 2 ≃ₜ* RamanujanSelberg.GK ℚ 2) (c : RamanujanSelberg.GK k 2 ≃ₜ* RamanujanSelberg.GK ℚ 2), RamanujanSelberg.IsAdelicModelComparison i ∧ AutomorphicRepresentationsGL.Along σ c ∧
    (∀ A, Newform.HasEigenvalues χ a A ↔ A = {AutomorphicTensorProduct.cf P two_pos}) ∧ Newform.IsLocalGlobal κ ψ b e η (AutomorphicTensorProduct.cf P two_pos) ∧
    ∀ φ, IsAdelisation₂ χ a κ.s κ.k f φ → OfLevel N φ → (fun x => φ (i.symm (c x))) ∈ P.1
  artin : κ = .maass 0 → ∃ r, IsArtinOf χ a ψ b e r
end

def Converse : Prop := ∀ r : GaloisRep ℚ ℂ 2, (Simple fun σ => (r σ).val) → (∀ σ, IsConjugation σ → (r σ).val.det = 1) →
  ∃ N, ∃ χ : DirichletCharacter ℂ N, ∃ f b e η, Normal (.maass 0) χ f b e η ∧ IsArtinOf χ b χ b e r ∧
    ∀ κ M (ψ : DirichletCharacter ℂ M) g a e' η', Normal κ ψ g a e' η' → (∀ᶠ v in cofinite, HasPolynomial r v (heckePolynomial ψ a 0 v)) → M = N ∧ g = f

structure Result : Prop where
  correspondence : AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec'
  forms : ∀ N > 0, ∀ χ : DirichletCharacter ℂ N, DefinitionsAgree χ ∧ Eigenvalues χ
  systems : Systems
  coefficients (t N) (χ : DirichletCharacter ℂ N) (f b e η) : Normal (.maass t) χ f b e η → Coefficients χ t f b e
  oldforms (κ N) (χ : DirichletCharacter ℂ N) (f a) : IsEigenform κ χ f a → ∃ M, ∃ ψ : DirichletCharacter ℂ M, ∃ g b e η, IsSource χ κ f a ψ g b e η
  converse : Converse
  nonempty : (∃ N, ∃ χ : DirichletCharacter ℂ N, ∃ f b e η, Normal (.maass 0) χ f b e η) ∧
    (∃ (k : CharactersWithLocalConditions.Fld) (_ : NumberField k), Nonempty (k ≃+* ℚ)) ∧ ∃ σ, IsConjugation σ

end MainClauses.ArithmeticGeometry.MaassFormsAdelic
