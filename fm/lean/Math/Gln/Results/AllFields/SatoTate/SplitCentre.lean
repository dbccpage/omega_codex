import Gln.Results.Clauses.AutomorphicForms.AbstractNumberField.Statement
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FieldIsomorphismTransport

set_option autoImplicit false

open NumberField

namespace SectionsAndComplements.Close.Gb
open AutomorphicRepresentationsGL MainClauses.ArithmeticGeometry
open AutomorphicRepComparison.Ea (cE pR complexPlaceProjection₃)

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {F : Type} [Field F] [NumberField F] {σ : k ≃+* F} {n : ℕ}

theorem cE_exp_smul_one_eq_scalar {t : ℝ} {z : GL (Fin n) (AutomorphicRepresentation.InfiniteAdeleSpace F)} (h : z.val = Real.exp t • 1) : (cE z, 1) = (scA (aI t) : GA F (Fin n)) := by
  refine Prod.ext (Prod.ext (funext fun w => Units.ext (Matrix.ext fun a b => ?_)) (funext fun w => Units.ext (Matrix.ext fun a b => ?_))) (map_one _).symm
  · show (z.val a b).1 w = Matrix.scalar _ (Real.exp t) a b
    by_cases e : a = b <;> simp [h, e]
  · show (z.val a b).2 w = Matrix.scalar _ (Complex.exp t) a b
    by_cases e : a = b <;> simp [h, e]

theorem cen_conj {π : Cusp k (Fin n)} {π' : Cusp F (Fin n)} {s : ℂ} (c : IsConj σ π π') (h : Cen π'.1 s) : Cen π.1 s := fun φ m t g => by
  rw [(isConj_iff σ).1 c] at m
  obtain ⟨ψ, m, rfl⟩ := m
  show ψ (cjG σ _) = _ * ψ (cjG σ g)
  rw [adelicTransport_mul, adelicTransport_adelicScalar, ideleTransport_archIdele, h ψ m]

theorem cen_iff {π : Cusp k (Fin n)} {ρ : AutomorphicRepresentation.Rep F n} (h : Model.Carries σ π ρ) :
    (∀ (t : ℝ) (z : GL (Fin n) (AutomorphicRepresentation.InfiniteAdeleSpace F)), z.val = Real.exp t • 1 → ∀ φ ∈ ρ.V, AutomorphicRepresentation.rt (AutomorphicRepresentation.jArch z) φ = φ) ↔ Cen π.1 0 := by
  obtain ⟨e, π', he, ⟨-, o⟩, c⟩ := h
  obtain ⟨s, hs⟩ := π'.2.1
  have act {t : ℝ} {z : GL (Fin n) (AutomorphicRepresentation.InfiniteAdeleSpace F)} (hz : z.val = Real.exp t • 1) {φ} (m : φ ∈ AutomorphicRepComparison.fin π') (g) : φ (e (g * AutomorphicRepresentation.jArch z)) = Complex.exp (s * t) * φ (e g) := by
    rw [map_mul, AutomorphicRepComparison.Ea.e_arch he, cE_exp_smul_one_eq_scalar hz, ← adelicScalar_comm]
    exact hs φ (Submodule.span_le.2 (fun _ h => h.1) m) t _
  rw [o]
  refine ⟨fun H => cen_conj c fun ψ m t g => ?_, fun H t z hz _ ⟨φ, m, p⟩ => p ▸ funext fun g => (act hz m g).trans ?_⟩
  · obtain ⟨φ, p, ne⟩ := (Submodule.ne_bot_iff _).1 (AutomorphicRepComparison.FiniteVectorStability.fin_ne π')
    obtain ⟨x, hx⟩ := Function.ne_iff.1 ne
    obtain ⟨x, rfl⟩ := e.surjective x
    have hz : (Units.map (algebraMap ℝ (Matrix (Fin n) (Fin n) (AutomorphicRepresentation.InfiniteAdeleSpace F))).toMonoidHom (Units.mk0 _ (Real.exp_ne_zero t))).val = Real.exp t • 1 := Algebra.algebraMap_eq_smul_one _
    rw [hs ψ m, (mul_left_eq_self₀.1 ((act hz p x).symm.trans (congrFun (H t _ hz _ ⟨φ, p, rfl⟩) x))).resolve_right hx, zero_mul, Complex.exp_zero]
  · rw [π.cen_unique (cen_conj c hs) H, zero_mul, Complex.exp_zero]
    exact one_mul _

end SectionsAndComplements.Close.Gb
