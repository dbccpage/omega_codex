import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.ArchimedeanWeights.LaplaceEigenvaluesGL2

set_option autoImplicit false

open NumberField Matrix Complex NumberField.InfinitePlace.Completion
open scoped Classical ComplexConjugate

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence
open RamanujanSelberg (G blockScalarDiagonal)
open AutomorphicRepresentation (Rep UnitaryMatrices rt)
open FlathDecomposition (RealPlace realPlaceEmbedding₂)

namespace Place

theorem Modelled.transfer {𝕜 H : Type} [RCLike 𝕜] [Group H] {n : ℕ} {j : GL (Fin n) 𝕜 →* H} {V M} (mo : Modelled j V M) {ψ κ} {c : ℂ} (m : ψ ∈ V) (k : κ ∈ UnitaryMatrices n 𝕜)
    (m' : rt (j κ) ψ ∈ V) (h : ∀ T, IsMap j (.id _) V M T → rt κ (T ψ) = c • T ψ) : rt (j κ) ψ = c • ψ := sub_eq_zero.1 (by_contra fun ne => by
  obtain ⟨T, hT, t⟩ := mo.back _ (V.sub_mem m' (V.smul_mem c m)) ne
  exact t (by rw [map_sub, map_smul, (hT ψ m).2.1 κ k]; exact sub_eq_zero.2 (h T hT)))

theorem reflection_triangular : (blockScalarDiagonal 1 (-1) : GL (Fin 2) ℝ).val.BlockTriangular id := blockTriangular_diagonal _

theorem iwasawa (g : GL (Fin 2) ℝ) : ∃ b θ, b.val.BlockTriangular id ∧ g = b * rot θ := by
  obtain ⟨b, k, m, t, rfl⟩ := AutomorphicRepresentationsGL.BadulescuRenardClassification.iwasawa_decomposition₂ g
  have m : k ∈ UnitaryMatrices 2 ℝ := (mem_unitaryGroup_iff'.trans AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.symm).2 m
  have d := congrArg det (mem_maximalCompact_iff₉.1 m)
  rw [det_mul, det_transpose, det_one] at d
  rcases mul_self_eq_one_iff.1 d with d | d
  · obtain ⟨θ, e⟩ := exists_rot (mem_maximalCompact_iff₉.1 m) d
    exact ⟨b, θ, t, e ▸ rfl⟩
  · obtain ⟨θ, e⟩ := exists_rot (o := blockScalarDiagonal 1 (-1) * k) (mem_maximalCompact_iff₉.1 (Infinity.Loc.mem_maximalCompact_iff_mem_unitary₂.2 (Subgroup.mul_mem _ (Infinity.Loc.mem_maximalCompact_iff_mem_unitary₂.1 reflection_mem) (Infinity.Loc.mem_maximalCompact_iff_mem_unitary₂.1 m)))) (by
      rw [Units.val_mul, det_mul, d, reflection_val]
      simp)
    have s : (blockScalarDiagonal 1 (-1) * blockScalarDiagonal 1 (-1) : GL (Fin 2) ℝ) = 1 := Units.ext (by
      rw [Units.val_mul, reflection_val]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two])
    exact ⟨b * blockScalarDiagonal 1 (-1), θ, t.mul reflection_triangular, by rw [← e, mul_assoc, ← mul_assoc _ _ k, s, one_mul]⟩

variable {e : Fin 2 → ℕ} {u : Fin 2 → ℂ} {f : GL (Fin 2) ℝ → ℂ} (h : f ∈ ArchimedeanLanglandsParameter.principalSeries fun a => ArchimedeanLanglandsParameter.realQuasiCharacter (e a) (u a))
include h

theorem principalSeries_neg : rt (-1) f = ((-1) ^ e 0 * (-1) ^ e 1 : ℂ) • f := funext fun g => by
  show f (g * -1) = (-1) ^ e 0 * (-1) ^ e 1 * f g
  rw [mul_neg_one, ← neg_one_mul g, h.2.2 (-1) g blockTriangular_one.neg]
  simp [ArchimedeanLanglandsParameter.realQuasiCharacter]

theorem principalSeries_reflection (w : Weight (.id _) f 0) : rt (blockScalarDiagonal 1 (-1)) f = ((-1) ^ e 0 : ℂ) • f := funext fun g => by
  have w (x θ) : f (x * rot θ) = f x := (congrFun (w θ) x).trans (by simp)
  have d : f (blockScalarDiagonal 1 (-1)) = (-1) ^ e 0 * f 1 := by
    rw [← mul_one (blockScalarDiagonal 1 (-1)), h.2.2 _ _ reflection_triangular, reflection_val]
    simp [ArchimedeanLanglandsParameter.realQuasiCharacter]
  obtain ⟨b, θ, t, rfl⟩ := iwasawa g
  show f (b * rot θ * blockScalarDiagonal 1 (-1)) = (-1) ^ e 0 * f (b * rot θ)
  rw [mul_assoc, rot_reflection, h.2.2 _ _ t, h.2.2 _ _ t, w, d, ← one_mul (rot θ), w, mul_left_comm]

end Place
open Place

theorem s_signs (b : St_basic) (_s : St_spectral) : St_signs := by
  intro F _ _ π r w c u bel ⟨ι, hι, hc⟩ ψ m
  obtain ⟨a, ε, rc, L⟩ := MainClauses.ArithmeticGeometry.models.2.1.2.2.1
  obtain ⟨Φ, r', re, gal, dual⟩ := bel a ε rc L
  obtain ⟨X, hX⟩ := gal.2 ι
  obtain ⟨β, l, s, e, x, hx, wt, hj, mo⟩ := ((real u ((congrArg _ hι).trans w.1.mk_embedding) (ringEquivRealOfIsReal w.2)).2 _ (re.2 _)).2
  have act (y g) (h) : Φ.inf _ y = toLin' (X.val * (r' g).val * X⁻¹.val) := LinearMap.ext fun v => by
    rw [toLin'_apply, ← mulVec_mulVec, ← mulVec_mulVec, ← hX y g h, mulVec_mulVec, Units.mul_inv, one_mulVec]
  have fl := flat_data wt fun y z q => (act y 1 fun t => by
    rw [q, ← Quaternion.coeComplex_mul, ← Quaternion.coeComplex_mul, mul_comm]
    rfl).trans (by rw [map_one, Units.val_one, mul_one, Units.mul_inv, toLin'_one]; rfl)
  have sg (i) := (hj i).1 (fl i).1
  have cj := act x c⁻¹ fun t => by
    have : ι (c⁻¹ t) = conj (ι t) := by
      have := hc (c⁻¹ t)
      rw [show c (c⁻¹ t) = t from c.apply_symm_apply t] at this
      rw [this, conj_conj]
    rw [this, hx]
    ext <;> simp
  rw [dual, inv_inv] at cj
  have dt : (r c).val.det = (-1) ^ e 0 * (-1) ^ e 1 := by
    have := congrArg LinearMap.det cj
    rw [LinearMap.det_toLin', det_units_conj, det_transpose, ← LinearMap.det_toMatrix β, det_fin_two] at this
    rw [← this]
    simp [LinearMap.toMatrix_apply, sg]
  have st := (stableRe (b F 2 two_pos) m w).2.2
  have neg : rt (realPlaceEmbedding₂ w (-1)) ψ = (r c).val.det • ψ := dt ▸ mo.transfer m (rot_pi ▸ rot_mem _) (st _ (rot_pi ▸ rot_mem _)) fun T hT => principalSeries_neg (hT ψ m).1.1
  refine ⟨neg, fun ne wt => ⟨(-1) ^ e 0, ?_, mo.transfer m reflection_mem (st _ reflection_mem) fun T hT => principalSeries_reflection (hT ψ m).1.1 fun θ => ?_⟩⟩
  · have o := smul_left_injective ℂ ne (neg.symm.trans (rot_pi ▸ wt Real.pi))
    rw [dt, Int.cast_zero, zero_mul, zero_mul, exp_zero] at o
    have q : (-1 : ℂ) ^ e 0 * (-1) ^ e 0 = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have p : (-1 : ℂ) ^ e 1 = (-1) ^ e 0 := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one q) (o.trans q.symm)
    have k : X.val * (r c).valᵀ * X⁻¹.val = (-1 : ℂ) ^ e 0 • 1 := toLin'.injective (cj.symm.trans (β.ext fun i => by
      rw [sg, map_smul, toLin'_one]
      fin_cases i
      · rfl
      · exact congrArg (· • β 1) p))
    rw [Units.mul_inv_eq_iff_eq_mul, smul_mul_assoc, one_mul, ← mul_one X.val, ← mul_smul_comm, mul_one X.val, Units.mul_right_inj] at k
    rw [← transpose_transpose (r c).val, k, transpose_smul, transpose_one]
  · exact ((hT ψ m).2.1 _ (rot_mem θ)).symm.trans ((congrArg T (wt θ)).trans (map_smul ..))

end MainClauses.ArithmeticGeometry.Congruence
