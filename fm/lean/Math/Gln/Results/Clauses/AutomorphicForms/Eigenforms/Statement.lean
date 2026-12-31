import Gln.Results.Clauses.AutomorphicForms.Eigenforms.Defs
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.GaloisStatement
import Gln.Results.Clauses.GaloisRepresentations.Artin.Statement
import Gln.Results.Clauses.Statements.Definitions.ChosenObjects
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Spectrum.CuspidalSpectrumStatement
import Gln.Reciprocity.LocalLanglands.GodementJacquet.ParameterStatement
import Gln.Functoriality.SmallRank.Statements.CuspForms.Converses

set_option autoImplicit false

open NumberField Filter Matrix MeasureTheory
open NumberField.InfinitePlace.Completion (ringEquivRealOfIsReal ringEquivComplexOfIsComplex)

noncomputable section
namespace MainClauses.ArithmeticGeometry.Eigen
open RamanujanSelberg (G GK RationalTimesCentre Pl IsAdelicModelComparison IsCuspForm Sat finitePlaceEmbedding infinitePlaceEmbedding q)
open CharactersWithLocalConditions (Fld Gal Qb)
open AutomorphicTensorProduct (CF satI SphI cf)
open GeneralLinearForms.MainStatements₂ (IsEigen IsInvariant GaloisGroup GaloisRep HasPolynomial monic)
open GeneralLinearForms.MainStatements₂.Spectrum (IsUnitary IsL2Cusp)

section
variable {k : Fld} [NumberField k] {n : ℕ}

def HasParameters (π : CF k) (a : Pl k → Multiset ℂ) : Prop := π.f.Unitary ∧ satI {π} =ᶠ[cofinite] a
def IsVector (φ : G k n → ℂ) (σ : AutomorphicRepresentationsGL.Cusp k (Fin n)) : Prop := σ.Unitary ∧ ∀ e, IsAdelicModelComparison e → (fun g => φ (e.symm g)) ∈ σ.1
structure Agrees (φ : G k n → ℂ) (σ : AutomorphicRepresentationsGL.Cusp k (Fin n)) : Prop where
  satake (v a) : Sat v φ a → (σ.loc v).Sph ∧ AutomorphicTensorProduct.sat (σ.loc v) = a
  level (v i c) : RamanujanSelberg.IsUOperatorEigenfunction v i φ c → RamanujanSelberg.IsUOperatorEigenvalue (σ.loc v) i c
  infinite (τ l) : RamanujanSelberg.HasInfinitesimalCharacter τ φ l → σ.inf τ = l
def coefficient (μ : Measure (G k n ⧸ RationalTimesCentre k n)) (f f' : G k n → ℂ) (g : G k n) : ℂ := ∫ y, f (y.out⁻¹ * g) * star (f' y.out⁻¹) ∂μ
def AtEveryPlace (c : G k n → ℂ) : Prop := (∀ v, IsAlmostSquareIntegrable (c ∘ finitePlaceEmbedding v)) ∧
  (∀ w hw, IsAlmostSquareIntegrable (c ∘ infinitePlaceEmbedding w (ringEquivRealOfIsReal hw))) ∧ ∀ w hw, IsAlmostSquareIntegrable (c ∘ infinitePlaceEmbedding w (ringEquivComplexOfIsComplex hw))
end

def Casimir {𝕜 H : Type} [RCLike 𝕜] [Group H] {n : ℕ} (j : GL (Fin n) 𝕜 →* H) (φ : H → ℂ) (c : ℂ) : Prop :=
  RamanujanSelberg.SmoothAt j φ ∧ ∀ g, ∑ a, ∑ b, RamanujanSelberg.elementaryLieDerivative j a b (RamanujanSelberg.elementaryLieDerivative j b a φ) g = c * φ g
def casimirValue (n : ℕ) (l : Multiset ℂ) : ℂ := (l.map (· ^ 2)).sum - ((n : ℂ) ^ 3 - n) / 12

variable (k : Fld) [NumberField k] (n : ℕ) (pos : 0 < n)

structure Forms : Prop where
  models : (∃ e : G k n ≃ₜ* GK k n, IsAdelicModelComparison e) ∧ ∃! μ : Measure (G k n ⧸ RationalTimesCentre k n), IsInvariant μ
  unique (φ : G k n → ℂ) : IsCuspForm φ → IsEigen φ → ∃! σ, IsVector φ σ
  parameters (φ : G k n → ℂ) (a) (π : CF k) : IsCuspForm φ → (∀ᶠ v in cofinite, Sat v φ (a v)) → (HasParameters π a ↔ ∃ σ, π = cf σ pos ∧ IsVector φ σ)
  agrees (φ : G k n → ℂ) (σ) : IsCuspForm φ → IsEigen φ → IsVector φ σ → Agrees φ σ
  every (φ : G k n → ℂ) : IsCuspForm φ → ∃ σ : AutomorphicRepresentationsGL.Cusp k (Fin n), σ.Unitary ∧ Agrees φ σ
  back (σ : AutomorphicRepresentationsGL.Cusp k (Fin n)) : σ.Unitary → ∃ φ, IsCuspForm φ ∧ IsEigen φ ∧ IsVector φ σ ∧
    (∀ v, (σ.loc v).Sph → Sat v φ (AutomorphicTensorProduct.sat (σ.loc v))) ∧ ∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ φ (σ.inf τ)
  finite (σ : AutomorphicRepresentationsGL.Cusp k (Fin n)) : σ.Unitary → (∃ ψ ∈ σ.fin, ψ ≠ 0) ∧ ∀ e, IsAdelicModelComparison e → ∀ ψ ∈ σ.fin, ψ ≠ 0 → IsCuspForm (fun g => ψ (e g)) ∧ IsEigen fun g => ψ (e g)
  square (σ : AutomorphicRepresentationsGL.Cusp k (Fin n)) (μ) : σ.Unitary → IsInvariant μ → ∃ η, IsUnitary η ∧ ∀ φ, IsVector φ σ → (∃ C, ∀ g, ‖φ g‖ ≤ C) → IsL2Cusp μ η φ

variable {k n} in
structure Tempered (σ : AutomorphicRepresentationsGL.Cusp k (Fin n)) (u : σ.Unitary) : Prop where
  parameters : TotallyRealAndCMFunctoriality.Tempered ⟨⟨n, σ⟩, pos, u⟩
  component (v) : SymplecticTransfer.Admis (σ.loc v).π ∧ (∃ B, RamanujanSelberg.IsInvariantInnerProduct₂ (σ.loc v) B) ∧ AutomorphicRepresentationsGL.Generic (σ.loc v) (WeilDeligneTheory.psi (WeilDeligneTheory.ptV k v))
  coefficients (v : Pl k) : (∀ c ∈ WeightedShifting.coeffs (F := v.adicCompletion k) (n := n) (σ.loc v).π, IsAlmostSquareIntegrable c) ∧ RamanujanSelberg.CasselmanExponentBound₂ (σ.loc v)
  vectors (μ φ φ') : IsInvariant μ → IsCuspForm φ → IsCuspForm φ' → IsVector φ σ → IsVector φ' σ → AtEveryPlace (coefficient μ φ φ')
  satake (v) : (σ.loc v).Sph → ∀ z ∈ AutomorphicTensorProduct.sat (σ.loc v), ‖z‖ = 1
  roots (v) : ∃ b : Multiset ℂ, (∀ z ∈ b, ∃ j : ℕ, ‖z‖ = q v ^ (-(j : ℝ) / 2)) ∧ ∀ s, LocalLanglandsTheory.localLFactorInv {cf σ pos} v s = GeneralLinearForms.SatakeSystemBackground.eulerFactorPolynomial b (GeneralLinearForms.SatakeSystemBackground.qs v s)
  level (v i c) : 0 < i → i < n → RamanujanSelberg.IsUOperatorEigenvalue (σ.loc v) i c → ‖c‖ ≤ √(q v) ^ (i * (n - i))
  exponents (τ) : ∀ z ∈ σ.inf τ, ∃ m : ℤ, 2 * z.re = m
  real (w : AutomorphicRepresentationsGL.RP k) : ∀ ψ ∈ σ.fin, Casimir (AutomorphicRepresentationsGL.jR w) ψ (casimirValue n (σ.inf w.1.embedding)) ∧ (ψ ≠ 0 → GeneralLinearForms.SatakeSystemBackground.IsSpecialOrthogonalInvariant (AutomorphicRepresentationsGL.jR w) ψ →
    (∀ z ∈ σ.inf w.1.embedding, z.re = 0) ∧ ∃ x : ℝ, ((n : ℝ) ^ 3 - n) / 24 ≤ x ∧ GeneralLinearForms.ClassicalForms.LapAt (AutomorphicRepresentationsGL.jR w) ψ x)
  complex (w : AutomorphicRepresentationsGL.CP k) : ∀ ψ ∈ σ.fin, Casimir (AutomorphicRepresentationsGL.jC w) ψ (casimirValue n (σ.inf w.1.embedding)) ∧
    (ψ ≠ 0 → (∀ o : GL (Fin n) ℂ, o.val * o.valᴴ = 1 → ∀ g, ψ (g * AutomorphicRepresentationsGL.jC w o) = ψ g) →
      (∀ z ∈ σ.inf w.1.embedding, z.re = 0) ∧ ∃ x : ℝ, ((n : ℝ) ^ 3 - n) / 12 ≤ x ∧ Casimir (AutomorphicRepresentationsGL.jC w) ψ (-x))

def Spectrum : Prop := ∀ (μ : Measure (G k n ⧸ RationalTimesCentre k n)) η f f', IsInvariant μ → IsUnitary η → IsL2Cusp μ η f → IsL2Cusp μ η f' →
  (∀ g, Integrable (fun y => f (y.out⁻¹ * g) * star (f' y.out⁻¹)) μ) ∧ AtEveryPlace (coefficient μ f f')

def Hecke : Prop := ∀ (φ : G k n → ℂ) (v : Pl k) ϖ (c : ℂ), IsCuspForm φ → (∀ x ∈ RamanujanSelberg.KO v n, ∀ g, φ (g * finitePlaceEmbedding v x) = φ g) → RamanujanSelberg.Unif v ϖ →
  ∀ i ≤ n, (∀ g, RamanujanSelberg.hecke v (RamanujanSelberg.blockScalarDiagonal i ϖ) φ g = c * φ g) → ‖c‖ ≤ n.choose i * √(q v) ^ (i * (n - i))

def Local : Prop := ∀ (v : Pl k) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)), ρ.Good → (∃ B, RamanujanSelberg.IsInvariantInnerProduct₂ ρ B) →
  (AutomorphicRepresentationsGL.Generic ρ (WeilDeligneTheory.psi (WeilDeligneTheory.ptV k v)) → ((∀ a ∈ AutomorphicRepresentationsGL.rec' (WeilDeligneTheory.ptV k v) _ ρ, a.2 = 0) ↔ RamanujanSelberg.CasselmanExponentBound₂ ρ)) ∧ (RamanujanSelberg.CasselmanExponentBound₂ ρ ↔ ∀ c ∈ WeightedShifting.coeffs (F := v.adicCompletion k) ρ.π, IsAlmostSquareIntegrable c)

variable {k n} in
def IsDualAlong (c : Qb ≃ₐ[k] AlgebraicClosure k) (r : GaloisRep k ℂ n) (R : Gal k →* LocalLanglandsTheory.Mat n) : Prop := ∃ a : GL (Fin n) ℂ,
  ∀ (g : Gal k) (s : GaloisGroup k), (∀ x, c ((g : LocalLanglandsTheory.GQ) x) = s (c x)) → R g * a.val = a.val * (r s⁻¹).valᵀ

def Artin : Prop := Nonempty (Qb ≃ₐ[k] AlgebraicClosure k) ∧ ∀ c : Qb ≃ₐ[k] AlgebraicClosure k,
  (∀ R : Gal k →* LocalLanglandsTheory.Mat n, LocalLanglandsTheory.IsArtin R → ∃ r, IsDualAlong c r R) ∧ ∀ r : GaloisRep k ℂ n, (∃ R, LocalLanglandsTheory.IsArtin R ∧ IsDualAlong c r R) ∧
    ∀ R (h : LocalLanglandsTheory.IsArtin R), IsDualAlong c r R → (∃! A, Artin.Corresponds h A) ∧ ∀ A, AutomorphicTensorProduct.Unit A → ((∀ᶠ v in cofinite, HasPolynomial r v (monic (satI A v))) ↔ Artin.Corresponds h A) ∧
      (Artin.Corresponds h A → ∀ v, SphI A v → HasPolynomial r v (monic (satI A v)))

structure OverField : Prop where
  forms : Forms k n pos
  tempered (σ : AutomorphicRepresentationsGL.Cusp k (Fin n)) (u) : Tempered pos σ u
  spectrum : Spectrum k n
  hecke : Hecke k n
  selberg : GeneralLinearForms.Main.SelbergConj k
  senses : Local k n
  artin : Artin k n

def Result : Prop := Words ∧ (∀ (k : Fld) [NumberField k] (n : ℕ) (pos : 0 < n), OverField k n pos) ∧ GeneralLinearForms.Main.Hecke ∧ GeneralLinearForms.Main.Laplace

end MainClauses.ArithmeticGeometry.Eigen
