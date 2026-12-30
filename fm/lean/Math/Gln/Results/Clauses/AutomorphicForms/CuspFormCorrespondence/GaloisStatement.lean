import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.Statement
import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.Statement

set_option autoImplicit false

open NumberField Filter Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace MainClauses.ArithmeticGeometry.Dict
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob satI)
open GeneralLinearForms.MainStatements₂ (Isobaric Shifted IsLAlgebraic₂ GaloisRep Arithmetic Semisimple)
open GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial qs)

variable {k : Fld} [NumberField k]

def SameSatakeAsShifted (P : Shifted k) (A : Isob k) : Prop := satI A =ᶠ[cofinite] P.roots

def IsDualOf (r : GeneralLinearForms.MainStatements₂.Artin k) (R : Gal k →* LocalLanglandsTheory.Mat r.d) : Prop := ∃ ε : r.N →+* LocalLanglandsTheory.Qb, (∀ a : k, ε (algebraMap k r.N a) = a) ∧
  ∀ (g : Gal k) (s : Gal(r.N/k)), (∀ a, ε (s a) = (g : LocalLanglandsTheory.GQ) (ε a)) → R g = (r.ρ s).val.map conj

variable (k)

def Shifts : Prop := (∀ P : Shifted k, ∃! A, SameSatakeAsShifted P A) ∧ (∀ A : Isob k, ∃! P, SameSatakeAsShifted P A) ∧ ∀ (P : Shifted k) (A : Isob k),
  (SameSatakeAsShifted P A ↔ Multiset.Rel (fun y ρ => ∃ ρ₀, Same {y.1} {ρ₀} ∧ ρ = normTwist (y.2 : ℝ) ρ₀) P A) ∧
  (SameSatakeAsShifted P A → (∀ v s, LocalLanglandsTheory.localLFactorInv A v s = eulerFactorPolynomial (P.roots v) (qs v s)) ∧ (IsLAlgebraic₂ P ↔ IsLAlgebraic A))

def ArtinRepresentations : Prop := (∀ r : GeneralLinearForms.MainStatements₂.Artin k, (∃ R, IsDualOf r R) ∧ ∀ R, IsDualOf r R → LocalLanglandsTheory.IsArtin R ∧
    ∀ (P : Isobaric k) (A : Isob k), Same P A → (r.Gives P ↔ LocalLanglandsTheory.Matches R A)) ∧
  ∀ (n : ℕ) (R : Gal k →* LocalLanglandsTheory.Mat n), LocalLanglandsTheory.IsArtin R → ∃ (r : GeneralLinearForms.MainStatements₂.Artin k) (h : n = r.d), IsDualOf r (h ▸ R)

def AdicRepresentations : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ) (r : GaloisRep k (PadicAlgCl ℓ) d), (Semisimple fun g => (r g).val) →
  (Arithmetic r ↔ IsGeometric r.toMonoidHom) ∧ ∀ (j : PadicAlgCl ℓ ≃+* ℂ) (P : Shifted k) (A : Isob k), SameSatakeAsShifted P A → IsLAlgebraic₂ P →
    (GeneralLinearForms.MainStatements₂.Matches j r P ↔ Matches j (dual r.toMonoidHom) A)

def AllVectors : Prop := ∀ (π : GeneralLinearForms.MainStatements₂.CuspidalRep k) (σ : AutomorphicRepresentationsGL.Cusp k (Fin π.n)) (e : RamanujanSelberg.G k π.n ≃ₜ* RamanujanSelberg.GK k π.n), Same {π} {AutomorphicTensorProduct.cf σ π.pos} → RamanujanSelberg.IsAdelicModelComparison e →
  ∀ ψ : RamanujanSelberg.GK k π.n → ℂ, (fun g => ψ (e g)) ∈ π.vectors ↔ ψ ∈ σ.1 ∧ ψ ≠ 0 ∧ ∃ C, ∀ g, ‖ψ g‖ ≤ C

end Dict

def GaloisRepDefinitionsComparison : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], Dict.Shifts k ∧ Dict.ArtinRepresentations k ∧ Dict.AdicRepresentations k ∧ Dict.AllVectors k

end MainClauses.ArithmeticGeometry
