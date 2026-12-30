import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.CompactUnitaryGroups

set_option autoImplicit false

open NumberField Filter Complex Polynomial FontaineMazurTheory.Elliptic

namespace MainClauses.ArithmeticGeometry.Joint
open Law

theorem of_mem_eigenvalues {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (v) : ∀ z ∈ eigenvalues W v, ‖z‖ = 1 ∧ IsAlgebraic ℚ z := fun z m => by
  have e : z ^ 2 - 2 * normalisedTrace W v * z + 1 = 0 := by simpa using isRoot_of_mem_roots m
  have r := range_trace (W := W) v
  have s : IsAlgebraic ℚ ((normalisedTrace W v : ℂ) ^ 2) := by
    have : (normalisedTrace W v : ℂ) ^ 2 = algebraMap ℚ ℂ (traceAt W v ^ 2 / (2 ^ 2 * Ideal.absNorm v.asIdeal)) := by
      rw [← ofReal_pow, normalisedTrace, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      simp
    exact this ▸ isAlgebraic_algebraMap _
  generalize normalisedTrace W v = x at *
  constructor
  · have a := congrArg re e
    have b := congrArg im e
    simp [sq] at a b
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, normSq_apply]
    by_cases h : z.im = 0
    · rw [h] at a ⊢
      have : z.re = x := by nlinarith [sq_nonneg (z.re - x), mul_nonneg (sub_nonneg.2 r.1) (sub_nonneg.2 r.2)]
      rw [this] at a ⊢
      linarith
    · have : z.re = x := mul_right_cancel₀ h (by linarith)
      rw [this] at a ⊢
      linarith
  · have d : (z - x) ^ 2 = (x : ℂ) ^ 2 - 1 := by linear_combination e
    have := (IsAlgebraic.of_pow two_pos (d ▸ s.sub isAlgebraic_one)).add (s.of_pow two_pos)
    rwa [show z - x + x = z by ring] at this

theorem eigenvalues_eq {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve K} (c : GeneralLinearForms.MainStatements₂.Elliptic.Counts W) : ∀ᶠ v in cofinite,
    GeneralLinearForms.MainStatements₂.Classical2.two (GeneralLinearForms.MainStatements₂.Classical2.trace W v / GeneralLinearForms.MainStatements₂.Classical2.rt (GeneralLinearForms.MainStatements₂.Classical2.nm v)) 1 = eigenvalues W v := by
  filter_upwards [Three.trace_eq c, c.good] with v d g
  have q : √(Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := (Law.sqrt_pos v).ne'
  have h : (GeneralLinearForms.MainStatements₂.Classical2.trace W v : ℝ) / √(Ideal.absNorm v.asIdeal : ℝ) = 2 * normalisedTrace W v := by
    rw [← d, div_eq_iff q, mul_right_comm]
    exact (c.hasse v g).2
  have := congrArg ofReal h
  push_cast at this
  rw [eigenvalues, ← this]

end MainClauses.ArithmeticGeometry.Joint
