import Gln.Results.Clauses.AutomorphicForms.MaassForms.Statement

set_option autoImplicit false

open NumberField Filter Complex
open UpperHalfPlane hiding I

noncomputable section
namespace MainClauses.ArithmeticGeometry.MaassFormsAdelic
open GeneralLinearForms.MainStatements₂ GeneralLinearForms.MainStatements₂.Classical2
open GeneralLinearForms.ClassicalForms (IsMaassCuspFormGammaZero)
open GeneralLinearForms.MainStatements₂.Least2 (Eigenspace)
open Quarter (maassHecke)

def Characters : Prop := ∀ N (χ : DirichletCharacter ℂ N) l φ,
  IsMaassCuspFormGammaZero (n := 1) χ l φ ↔ φ ≠ 0 ∧ ∃ t : ℝ, l = {t * I, -(t * I)} ∧ φ ∈ Eigenspace 1 χ (1 / 4 + (t : ℂ) ^ 2)

def Conjugates : Prop := ∀ N (χ : DirichletCharacter ℂ N) f b e η, Normal (.maass 0) χ f b e η →
  (∀ σ : ℂ ≃+* ℂ, ∃ f' η', Normal (.maass 0) (χ.ringHomComp σ.toRingHom) f' (σ ∘ b) e η') ∧
  ∀ r, BelongsTo χ b e r → IntermediateField.adjoin ℚ (Set.range b) = IntermediateField.adjoin ℚ (Set.range fun g => (r g).val.trace)

def IntegralStructure : Prop := ∀ N > 0, ∀ χ : DirichletCharacter ℂ N, ∃ M > 0, ∀ f, IsMaassForm χ (1 / 4) f →
  f ∈ Submodule.span ℂ {g | IsMaassForm χ (1 / 4) g ∧ ∃ c, Expands (.maass 0) g c ∧ ∀ n, rt n.natAbs * c n ∈ cyclotomicIntegers M} ∧
  ∀ (n : ℕ) (x : ℂ), f ≠ 0 → maassHecke χ n f = x • f → IsIntegral ℤ x

def Dihedral : Prop := ∃ χ : DirichletCharacter ℂ 229, ∃ f b η, Normal (.maass 0) χ f b 0 η ∧
  ∀ p : ℕ, p.Prime → b p = Nat.card {x : ZMod p // x ^ 3 - 4 * x - 1 = 0} - 1 ∧ χ p = jacobiSym p 229

def Holomorphic : Prop := ∀ (w N : ℕ) (χ : DirichletCharacter ℂ N) (f : CuspForm (CongruenceSubgroup.Gamma1 N) (w + 1)) (b : ℕ → ℂ),
  (0 < N → (FiniteCoverTheory.Statement.IsHolomorphicEigenform χ f (fun n => b n * rt n ^ w) ↔ IsEigenform (.hol w) χ f b)) ∧
  ∀ e η, Normal (.hol w) χ f b e η → ∀ a : ℕ → ℂ, (∀ n, a n = (qExpansion 1 f).coeff n) → (∀ n, a n = b n * rt n ^ w) ∧
    (∀ m n, a m * a n = ∑ d ∈ (m.gcd n).divisors, χ d * d ^ w * a (m * n / d ^ 2)) ∧ (∀ n, ‖a n‖ ≤ n.divisors.card * √n ^ w) ∧
    (∀ n, IsIntegral ℤ (a n)) ∧ FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range a))

def MaassFormsComplements : Prop := Characters ∧ Conjugates ∧ IntegralStructure ∧ Dihedral ∧ Holomorphic ∧ Quarter.EigenvaluesAreAlgebraic ∧ FiniteCoverTheory.Statement.MaassForms

end MainClauses.ArithmeticGeometry.MaassFormsAdelic
