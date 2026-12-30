import Gln.Results.Clauses.AutomorphicForms.Functoriality.AlgebraicSemisimplicity
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.ChebotarevElement
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.HighestWeightVectors

set_option autoImplicit false

open Matrix

namespace SectionsAndComplements.Close.LawsOfLifts
open MainClauses.ArithmeticGeometry UnitaryTraceComparison.Wt

theorem continuous_zpow_GL {n : ℕ} (j : ℤ) : Continuous fun g : GL (Fin n) ℂ => g ^ j := continuous_zpow j

theorem continuous_trace_pow {n : ℕ} (j : ℕ) : Continuous fun g : GL (Fin n) ℂ => (g.val ^ j).trace := (Units.continuous_val.pow j).matrix_trace

theorem exists_curve {n : ℕ} (g : GL (Fin n) ℂ) :
    ∃ F : ℂ → GL (Fin n) ℂ, Continuous F ∧ (∀ z ≠ 0, IsConj g (F z)) ∧ ∃ d, (F 0).val = diagonal d ∧ (diagonal d).charpoly = g.val.charpoly := by
  obtain ⟨Y, t⟩ := PolarisedDeformation.ha2.tri n g.val
  replace t : (Y * g * Y⁻¹).val.BlockTriangular id := t
  have c : Continuous fun z => (bz t z).val := continuous_matrix fun i j => by simp only [scaledTriangular_val]; fun_prop
  refine ⟨bz t, Units.continuous_iff.2 ⟨c, ?_⟩, fun z p => (isConj_iff.2 ⟨Y, rfl⟩).trans (isConj_iff.2 ⟨_, mul_inv_eq_of_eq_mul (bz_mul_dg_lam t (.mk0 z p)).symm⟩),
    fun i => (Y * g * Y⁻¹).val i i, ?_, ?_⟩
  · simp only [coe_units_inv, inv_def, show ∀ z, (bz t z).val.det = _ from det_scaled_triangular_eq_det t]
    exact c.matrix_adjugate.const_smul (_ : ℂ)
  · ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · rw [scaledTriangular_val, diagonal_apply_ne _ h.ne, zero_pow (Nat.sub_ne_zero_of_lt h), mul_zero]
    · rw [scaledTriangular_val, diagonal_apply_eq, Nat.sub_self, pow_zero, mul_one]
    · rw [scaledTriangular_val, diagonal_apply_ne _ h.ne', t h, zero_mul]
  · rw [charpoly_diagonal, ← charpoly_of_isUpperTriangular _ t, Units.val_mul, Units.val_mul, coe_units_inv, charpoly_units_conj]

theorem class_eq {ι : Type} {X : ι → Type} {n : ι → ℕ} {ψ : (∀ i, X i → GL (Fin (n i)) ℂ) → ℂ} (c : Continuous ψ) (h : ∀ a b, (∀ i x, IsConj (a i x) (b i x)) → ψ a = ψ b)
    {a b} (e : ∀ i x, (a i x).val.charpoly = (b i x).val.charpoly) : ψ a = ψ b := by
  choose F cF conj d hd ch using @exists_curve
  have zero (a) : ψ a = ψ fun i x => F (a i x) 0 := congrFun (Continuous.ext_on (dense_compl_singleton 0) continuous_const
    (c.comp (continuous_pi fun i => continuous_pi fun x => cF (a i x))) fun z p => h _ _ fun i x => conj _ z p) 0
  rw [zero a, zero b]
  refine h _ _ fun i x => ?_
  obtain ⟨Y, y⟩ := FunctorialOperations.AlgebraicSemisimplicity.exists_conj ((ch _).trans ((e i x).trans (ch _).symm)) (SatoTateMaximalCompact.GeneralisedEigenspaceScalar.diag id _) (SatoTateMaximalCompact.GeneralisedEigenspaceScalar.diag id _)
  exact isConj_iff.2 ⟨Y, mul_inv_eq_of_eq_mul (Units.ext (by rwa [Units.val_mul, Units.val_mul, hd, hd]))⟩

end SectionsAndComplements.Close.LawsOfLifts
