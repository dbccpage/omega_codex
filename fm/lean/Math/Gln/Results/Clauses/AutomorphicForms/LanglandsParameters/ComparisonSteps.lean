import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.Defs
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Spectrum.CuspidalSpectrumStatement
import Gln.Reciprocity.LocalLanglands.Compatibility.GroupPropositions

set_option autoImplicit false

open NumberField Filter Matrix Complex RamanujanSelberg
open scoped ComplexConjugate

namespace MainClauses.ArithmeticGeometry.Param
open LocalLanglandsTheory
open GeneralLinearForms.MainStatements₂ (Langlands Isobaric OverField Satake IsCompletion)
open GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial qs)

def St_datum : Prop := ∀ L : Langlands, ∃ (D : Datum) (θ : L.Z ≃ₜ* D.Z), Identifies L D θ
def St_forms : Prop := GeneralLinearForms.MainStatements₂.Spectrum.Free → ∀ (K : Type) [Field K] [NumberField K], OverField K →
  (∀ Y : RealIsobaricSum K, Y.Unitary → (∀ᶠ v in cofinite, ∃ a, Y.HasIsobaricSatakeParameters v a) → ∃ P : Isobaric K, P.card = Y.r ∧ P.rank = Y.rank ∧
    (∀ v a, Y.HasIsobaricSatakeParameters v a → Satake P v a) ∧ ∀ τ l, Y.HasIsobaricInfinitesimalCharacter τ l → P.exponents τ = l) ∧
  ∀ P : Isobaric K, ∃ Y : RealIsobaricSum K, Y.Unitary ∧ ∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (P.roots v) ∧ Satake P v (P.roots v)
def ForDual (Q : ∀ (D : Datum) (K : Type) [Field K] [NumberField K] (_ : K →+* Qb) (n : ℕ), (D.Z → Mat n) → Isobaric K → Prop) : Prop :=
  St_weil → St_reps → ∀ (L : Langlands) (D : Datum) (θ : L.Z ≃ₜ* D.Z), Identifies L D θ → ∀ (K : Type) [Field K] [NumberField K] (ε : K →+* Qb), L.Laws K → OverField K →
    ∀ (n : ℕ) (ρ : D.Z → Mat n) (P : Isobaric K), D.IsRep ε ρ → IsDual θ ε ρ P → Q D K ε n ρ P
def St_unramified : Prop := ForDual fun D _ _ _ ε _ ρ P => ∀ v a, D.Unr ε ρ v a ↔ Satake P v a
def St_factor : Prop := ForDual fun D _ _ _ ε _ ρ P => ∀ v, ∃ b, D.Factor ε ρ v b ∧ ∀ s, euler (q v) b s = eulerFactorPolynomial (P.roots v) (qs v s)
def St_infinity : Prop := ForDual fun D _ _ _ ε n ρ P =>
  (∀ x (u : ℂˣ) ζ, (u : ℂ) = exp ζ → (ρ (x⁻¹ * D.ι u * x)).trace = ((P.exponents (D.emb ε x)).map fun z => exp (z * ζ - conj z * conj ζ)).sum) ∧
  (∃ μ T C η Λ, D.Signs ε ρ μ ∧ Completes (fun v s => eulerFactorPolynomial (P.roots v) (qs v s)) μ T C η Λ ∧ ∀ s, Λ s = 0 → s.re = 1 / 2) ∧
  (P.card = 1 → (∀ τ, P.exponents τ = Multiset.replicate n 0) → ∃ A : Finset Qb, ∀ g, D.H ε g → (∀ a ∈ A, D.gal g a = a) → ρ g = 1)

end MainClauses.ArithmeticGeometry.Param
