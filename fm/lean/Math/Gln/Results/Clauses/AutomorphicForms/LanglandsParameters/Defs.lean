import Gln.Reciprocity.LocalLanglands.Compatibility.Interface
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.Statement

set_option autoImplicit false

open NumberField Matrix Complex
open scoped ComplexConjugate

noncomputable section
namespace MainClauses.ArithmeticGeometry.Param
open LocalLanglandsTheory
open GeneralLinearForms.MainStatements₂ (Langlands Isobaric Weil WeilDeligne WeilReal)

def quaternionMatrix (y : Quaternion ℝ) : Mat 2 := !![y.re + y.imI * I, y.imJ + y.imK * I; -y.imJ + y.imK * I, y.re - y.imI * I]

structure Identifies (L : Langlands) (D : Datum) (θ : L.Z ≃ₜ* D.Z) : Prop where
  gal (z) : D.gal (θ z) = L.gal z
  prime (p : ℕ) [hp : Fact p.Prime] (a : 𝓞 Qb) : a ∈ D.P ⟨p, hp.out⟩ ↔ ‖L.padic p a‖ < 1
  weil (p : ℕ) [hp : Fact p.Prime] : (Function.Injective fun w : Weil p => L.gal (L.fin p (w, 1))) ∧
    ∀ σ n, Deg (D.P ⟨p, hp.out⟩) p σ n ↔ ∃ w : Weil p, w.val.2.toAdd = n ∧ L.gal (L.fin p (w, 1)) = σ
  unit : ∃ e : Metric.sphere (0 : Quaternion ℝ) 1 ≃ₜ* SU2, ∀ y, (e y).val = quaternionMatrix y
  fin (p : ℕ) [hp : Fact p.Prime] (g : WeilDeligne p) (c : SU2) : c.val = quaternionMatrix g.2 → θ (L.fin p g) = D.w ⟨p, hp.out⟩ (L.gal (L.fin p g)) * D.s ⟨p, hp.out⟩ c
  complex : D.e = L.complex
  inf (u : ℂˣ) : ∃ w : WeilReal, w.1.val = (conj (u : ℂ) : ℂ) ∧ θ (L.inf w) = D.ι u
  j : ∃ w : WeilReal, w.1.val = ⟨0, 0, 1, 0⟩ ∧ θ (L.inf w) = D.j

def IsDual {L : Langlands} {D : Datum} (θ : L.Z ≃ₜ* D.Z) {K : Type} [Field K] [NumberField K] (ε : K →+* Qb) {n : ℕ} (ρ : D.Z → Mat n) (P : Isobaric K) : Prop :=
  ∀ z ∈ L.sub ε, (ρ (θ z)).trace = conj (L.χ ε P z)

end MainClauses.ArithmeticGeometry.Param
