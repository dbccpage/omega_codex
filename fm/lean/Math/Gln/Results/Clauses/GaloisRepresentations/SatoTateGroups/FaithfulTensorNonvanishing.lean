import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.TensorRepresentations
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.HaarMean
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.WeylCriterionMean

set_option autoImplicit false

noncomputable section

open Matrix MeasureTheory
open scoped Kronecker ComplexConjugate

namespace MainClauses.ArithmeticGeometry.Name

namespace Tensor
open MainClauses.ArithmeticGeometry.SatoTateMaximalCompact (tens regularFunctionsGL st_tens zariskiClosureProperties_holds)
open MainClauses.ArithmeticGeometry.SatoTateMaximalCompact.WeylCriterionMean (matrixIntegral map_matrixIntegral mul_matrixIntegral_mul mi_mul_left_eq intg integral_near)

variable {K n m : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

theorem mean_zero (S : K →* Matrix n n ℂ) (hS : Continuous S) (h : ∫ g, (S g).trace ∂μ = 0) (i j : n) : ∫ g, S g i j ∂μ = 0 := by
  have h0 := map_matrixIntegral μ (traceLinearMap n ℂ ℂ) hS
  simp only [traceLinearMap_apply] at h0
  have h1 : ∀ k, S k * matrixIntegral μ S = matrixIntegral μ S := fun k => by
    have := mul_matrixIntegral_mul μ (S k) 1 hS
    simp only [mul_one, ← map_mul] at this
    rw [this, mi_mul_left_eq μ S k]
  have h2 : matrixIntegral μ S * matrixIntegral μ S = matrixIntegral μ S := by
    have := mul_matrixIntegral_mul μ 1 (matrixIntegral μ S) hS
    simp only [one_mul, h1] at this
    rw [this]
    ext a b
    change ∫ _, matrixIntegral μ S a b ∂μ = _
    simp
  have h3 : IsIdempotentElem (Matrix.toLin' (matrixIntegral μ S)) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h2]
  have h4 : Matrix.toLin' (matrixIntegral μ S) = 0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero h3 (by rw [Matrix.trace_toLin'_eq, h0, h])
  have h5 : matrixIntegral μ S = 0 := Matrix.toLin'.map_eq_zero_iff.1 h4
  exact congrFun (congrFun h5 i) j

theorem all_zero (J : K →* GL n ℂ) (hJ : Continuous J) (inj : Function.Injective J) (T : K →* Matrix m m ℂ) (hT : Continuous T)
    (h : ∀ a b, ∫ g, (tens a b (J g)).trace * (T g).trace ∂μ = 0) (f : K → ℂ) (hf : Continuous f) : ∫ g, f g * (T g).trace ∂μ = 0 := by
  have ht : Continuous fun g => (T g).trace := hT.matrix_trace
  have h1 : ∀ p ∈ regularFunctionsGL n, (Continuous fun g => p (J g)) ∧ ∫ g, p (J g) * (T g).trace ∂μ = 0 := fun p hp => by
    have hp' := st_tens.span p hp
    clear hp
    induction hp' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, b, s, t, rfl⟩ := hx
      have c : ∀ u v, Continuous fun g => tens a b (J g) u v := fun u v => (zariskiClosureProperties_holds.continuous _ (st_tens.mem a b u v)).comp hJ
      refine ⟨c s t, ?_⟩
      let S : K →* Matrix (((Fin a → n) × (Fin b → n)) × m) (((Fin a → n) × (Fin b → n)) × m) ℂ :=
        { toFun := fun g => tens a b (J g) ⊗ₖ T g
          map_one' := by rw [map_one, map_one, st_tens.one, one_kronecker_one]
          map_mul' := fun g g' => by rw [map_mul, map_mul, st_tens.mul, mul_kronecker_mul] }
      have hS : Continuous S := continuous_matrix fun u v => (c u.1 v.1).mul (hT.matrix_elem u.2 v.2)
      have z : ∀ i, ∫ g, tens a b (J g) s t * T g i i ∂μ = 0 := fun i =>
        mean_zero μ S hS ((integral_congr_ae (.of_forall fun g => trace_kronecker _ _)).trans (h a b)) (s, i) (t, i)
      simp only [Matrix.trace, diag_apply, Finset.mul_sum]
      exact (integral_finsetSum _ fun i _ => intg μ ((c s t).mul (hT.matrix_elem i i))).trans (Finset.sum_eq_zero fun i _ => z i)
    | zero => exact ⟨continuous_const, by simp⟩
    | add x y _ _ hx hy =>
      refine ⟨hx.1.add hy.1, ?_⟩
      simp only [Pi.add_apply, add_mul]
      exact (integral_add (intg μ (hx.1.mul ht)) (intg μ (hy.1.mul ht))).trans ((congrArg₂ (· + ·) hx.2 hy.2).trans (add_zero 0))
    | smul c x _ hx =>
      refine ⟨continuous_const.mul hx.1, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [integral_const_mul, hx.2, mul_zero]
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn ht.continuousOn
  have B0 : 0 < B + 1 := add_pos_of_nonneg_of_pos ((norm_nonneg _).trans (hB 1 trivial)) one_pos
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨p, hp, near⟩ := SatoTateMaximalCompact.Compact.exists_near J f hJ inj hf (ε / (B + 1)) (div_pos hε B0)
  have := integral_near μ (a := fun g => f g * (T g).trace) (b := fun g => p (J g) * (T g).trace) (hf.mul ht) ((h1 p hp).1.mul ht) (ε := ε) fun g => by
    rw [← sub_mul, norm_mul, ← div_mul_cancel₀ ε B0.ne']
    exact mul_le_mul (near g) ((hB g trivial).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _) (div_pos hε B0).le
  rwa [(h1 p hp).2, sub_zero, ← zero_add ε] at this

theorem meets (j : K →ₜ* unitaryGroup n ℂ) (r : K →ₜ* unitaryGroup m ℂ) (inj : Function.Injective j) (h : ∫ g, (r g).val.trace * conj (r g).val.trace ∂μ ≠ 0) :
    ∃ a b : ℕ, ∀ (s : ℕ) (e : Fin s → ℕ) (t : ∀ i, K →ₜ* unitaryGroup (Fin (e i)) ℂ), (∀ g, ∑ i, (t i g).val.trace = (j g).val.trace ^ a * conj (j g).val.trace ^ b) →
      ∃ i, ∫ g, (t i g).val.trace * conj (r g).val.trace ∂μ ≠ 0 := by
  have cj : Continuous fun g => (j g).val := continuous_subtype_val.comp j.continuous
  have cr : Continuous fun g => (r g).val := continuous_subtype_val.comp r.continuous
  let J : K →* GL n ℂ := Unitary.toUnits.comp j.toMonoidHom
  have hJ : Continuous J := Units.continuous_iff.2 ⟨cj, cj.matrix_conjTranspose⟩
  let T : K →* Matrix m m ℂ := ((starRingEnd ℂ).mapMatrix.toMonoidHom.comp (Submonoid.subtype _)).comp r.toMonoidHom
  have hT : Continuous T := cr.matrix_map Complex.continuous_conj
  have eT : ∀ g, (T g).trace = conj (r g).val.trace := fun g => (map_sum (starRingEnd ℂ) (fun i => (r g).val i i) _).symm
  have eJ : ∀ a b g, (tens a b (J g)).trace = (j g).val.trace ^ a * conj (j g).val.trace ^ b := fun a b g =>
    (st_tens.trace a b _).trans (congrArg (fun x => (j g).val.trace ^ a * x ^ b) (trace_conjTranspose (j g).val))
  by_contra no
  apply h
  simp only [← eT]
  refine all_zero μ J hJ (Unitary.toUnits_injective.comp inj) T hT (fun a b => ?_) _ cr.matrix_trace
  by_contra ne
  refine no ⟨a, b, fun s e t sum => ?_⟩
  by_contra all
  apply ne
  simp only [eT, eJ, ← sum, Finset.sum_mul]
  refine (integral_finsetSum _ fun i _ => intg μ ?_).trans (Finset.sum_eq_zero fun i _ => not_not.1 fun e => all ⟨i, e⟩)
  exact (continuous_subtype_val.comp (t i).continuous).matrix_trace.mul (Complex.continuous_conj.comp cr.matrix_trace)

end Tensor

end MainClauses.ArithmeticGeometry.Name
