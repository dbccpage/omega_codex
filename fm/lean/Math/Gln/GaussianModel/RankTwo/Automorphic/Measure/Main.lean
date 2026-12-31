import Gln.GaussianModel.RankTwo.Automorphic.Measure.Petersson
import Gln.GaussianModel.RankTwo.Automorphic.AnalyticStatements.Defs

noncomputable section
namespace Automorphic
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open scoped Matrix ENNReal
open ComplexConjugate
variable {F : Type} [Field F] [NumberField F] (f : Eigenform F) {v : Place F}

def matrixCoeff (h : GA F) : ℂ := petersson (fun g => f.φ (g * h)) f.φ

theorem conj_matrixCoeff (h) : conj (matrixCoeff f h) = matrixCoeff f h⁻¹ := by
  simp only [matrixCoeff, conj_petersson, ← f.isAutomorphic.petersson_mul (f.isAutomorphic.mul h) h⁻¹, inv_mul_cancel_right]

theorem matrixCoeff_right (h) {k} (m : k ∈ congruence f.level) : matrixCoeff f (h * k) = matrixCoeff f h := by
  simp only [matrixCoeff, ← mul_assoc, f.invariant _ m]

theorem matrixCoeff_left (h) {k} (m : k ∈ congruence f.level) : matrixCoeff f (k * h) = matrixCoeff f h :=
  (starRingEnd ℂ).injective (by rw [conj_matrixCoeff, conj_matrixCoeff, mul_inv_rev, matrixCoeff_right f _ (inv_mem m)])

theorem matrixCoeff_central (z h) : matrixCoeff f (h * diagonalGL z z) = f.ω z * matrixCoeff f h := by
  simp only [matrixCoeff, petersson, ← integral_const_mul, ← mul_assoc]
  simp only [← diagonalGL_comm z (_ * h), f.central]

instance : HasUnitarity where
  out {F} _ _ f v n := by
    obtain ⟨ϖ, e⟩ : ∃ ϖ : (v.adicCompletion F)ˣ, Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) := ⟨fin v (primeIdele v), by
      rw [fin_eq_ev, ev_primeIdele, valued_algebraMap]; exact (v.valuation_of_algebraMap _).trans (intValuation_uniformiser v)⟩
    have w : localGL v weylGL ∈ congruence f.level := localGL_mem (by rw [localLevel_eq_top (absAt_eq_one n)]; simp [mem_localLevel_top, weylGL])
    have u (b : 𝓞 F) : upperRightHom (adeleAt v (algebraMap (𝓞 F) _ b)) ∈ congruence f.level :=
      localGL_upper (v := v) _ ▸ localGL_mem (upper_mem_localLevel ((norm_int_le v b).trans (absAt_eq_one n).ge))
    have s : matrixCoeff f (diagonalGL 1 (atFin v ϖ)) = matrixCoeff f (diagonalGL (atFin v ϖ) 1) := by
      have : weylGL * diagonalGL 1 ϖ = diagonalGL ϖ 1 * weylGL := Units.ext (by simp)
      simpa only [map_mul, map_one, localGL_diagonal, matrixCoeff_left f _ w, matrixCoeff_right f _ w] using congr(matrixCoeff f (localGL v $this))
    have := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
    have i (h) := (f.isAutomorphic.mul h).integrable f.isAutomorphic
    have h := congr(petersson $(funext (f.hecke v ϖ n e)) f.φ)
    simp only [petersson, finsum_eq_sum_of_fintype, add_mul _ _ (conj _), Finset.sum_mul, mul_assoc, integral_const_mul] at h
    rw [integral_add (integrable_finsetSum _ fun _ _ => i _) (i _), integral_finsetSum _ fun _ _ => i _] at h
    change ∑ b, matrixCoeff f _ + matrixCoeff f _ = _ * (_ * petersson f.φ f.φ) at h
    simp only [matrixCoeff_left f _ (u _), s, Finset.sum_const, nsmul_eq_mul] at h
    have c := congrArg conj h
    simp only [map_add, map_mul, map_natCast, conj_matrixCoeff, conj_petersson, Complex.conj_ofReal] at c
    have z := matrixCoeff_central f (atFin v ϖ) (diagonalGL (atFin v ϖ) 1)⁻¹
    conv_lhs at z => rw [diagonalGL_inv, diagonalGL_mul, inv_mul_cancel, inv_one, one_mul, s]
    rw [z, ← f.det v ϖ n e] at h
    obtain ⟨a, b⟩ := mul_ne_zero_iff.1 ((f.det v ϖ n e).trans_ne (Circle.coe_ne_zero _))
    refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (pnorm_pos v)).ne')
      (mul_left_cancel₀ (mt f.isAutomorphic.eq_zero f.ne_zero) (mul_left_cancel₀ (mul_ne_zero a b) ?_))
    rw [map_add]
    linear_combination (norm := (field_simp; ring)) h - f.α v * f.β v * c

end Automorphic
