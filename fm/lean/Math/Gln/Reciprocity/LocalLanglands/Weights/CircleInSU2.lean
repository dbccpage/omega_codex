import Gln.Reciprocity.LocalLanglands.Compatibility.GroupPropositions
import Gln.Reciprocity.LocalLanglands.Weights.CircleWeights

open Matrix Complex Module
open scoped ComplexConjugate

noncomputable section
namespace LocalLanglandsTheory

theorem mem_SU2 (x y : ℂ) (h : x * conj x + y * conj y = 1) :
    !![x, -conj y; y, conj x] ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;>
      first | linear_combination h | ring
  · simp [Matrix.det_fin_two]
    linear_combination h

def circleSU2 : Circle →* SU2 where
  toFun t := ⟨!![t, 0; 0, conj (t : ℂ)], by
    have := mem_SU2 t 0 (by simp [Complex.mul_conj])
    simpa using this⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp

theorem continuous_circleSU2 : Continuous circleSU2 := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem diag_norm {c : SU2} {t : ℂ} (h : Diag c t) : ‖t‖ = 1 := by
  have := (Matrix.mem_specialUnitaryGroup_iff.1 c.2).2
  rw [h] at this
  simp [Matrix.det_fin_two, Complex.mul_conj, Complex.normSq_eq_norm_sq] at this
  have h2 : ‖t‖ ^ 2 = 1 := by
    rcases this with h | h
    · have : ‖t‖ = 1 := by exact_mod_cast h
      rw [this]; simp
    · have : ‖t‖ = -1 := by exact_mod_cast h
      rw [this]; simp
  nlinarith [norm_nonneg t]

theorem conj_diag (c : SU2) : ∃ b d t, Diag d t ∧ c = b * d * b⁻¹ := by
  obtain ⟨hu, hd⟩ := Matrix.mem_specialUnitaryGroup_iff.1 c.2
  have hadj : star c.val = adjugate c.val := by
    have h1 : star c.val * c.val = 1 := Matrix.mem_unitaryGroup_iff'.1 hu
    calc star c.val = star c.val * (c.val * adjugate c.val) := by rw [mul_adjugate, hd]; simp
      _ = _ := by rw [← mul_assoc, h1, one_mul]
  rw [adjugate_fin_two] at hadj
  have h00 : conj (c.val 0 0) = c.val 1 1 := by simpa using congrFun (congrFun hadj 0) 0
  have h01 : conj (c.val 1 0) = -c.val 0 1 := by simpa using congrFun (congrFun hadj 0) 1
  have h10 : conj (c.val 0 1) = -c.val 1 0 := by simpa using congrFun (congrFun hadj 1) 0
  have h11 : conj (c.val 1 1) = c.val 0 0 := by simpa using congrFun (congrFun hadj 1) 1
  obtain ⟨t, ht⟩ := End.exists_eigenvalue (Matrix.toEuclideanLin c.val)
  obtain ⟨v, hv⟩ := ht.exists_hasEigenvector
  let w := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hw : ‖w‖ = 1 := by
    have := norm_ne_zero_iff.2 hv.2
    simp [w, norm_smul, this]
  have hw' : Matrix.toEuclideanLin c.val w = t • w := by
    simp only [w, map_smul, hv.apply_eq_smul, smul_comm t]
  have hn : w 0 * conj (w 0) + w 1 * conj (w 1) = 1 := by
    have := EuclideanSpace.norm_sq_eq w
    rw [hw, Fin.sum_univ_two] at this
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    rw [← Complex.ofReal_add, ← this]
    simp
  have e0 : c.val 0 0 * w 0 + c.val 0 1 * w 1 = t * w 0 := by
    simpa [Matrix.toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two] using congrArg (fun z => z 0) hw'
  have e1 : c.val 1 0 * w 0 + c.val 1 1 * w 1 = t * w 1 := by
    simpa [Matrix.toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two] using congrArg (fun z => z 1) hw'
  have f0 := congrArg conj e0
  have f1 := congrArg conj e1
  simp only [map_add, map_mul, h00, h01, h10, h11] at f0 f1
  let b : SU2 := ⟨_, mem_SU2 _ _ hn⟩
  have hb : c.val * b.val = b.val * !![t, 0; 0, conj t] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [b, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination e0
    · linear_combination -f1
    · linear_combination e1
    · linear_combination f0
  refine ⟨b, b⁻¹ * (c * b), t, ?_, by group⟩
  have h1 : (b⁻¹).val * b.val = 1 := congrArg Subtype.val (inv_mul_cancel b)
  show (b⁻¹).val * (c.val * b.val) = _
  rw [hb, ← mul_assoc, h1, one_mul]

theorem s_circle : St_circle := by
  refine ⟨fun t => ⟨fun h => ⟨circleSU2 ⟨t, mem_sphere_zero_iff_norm.2 h⟩, rfl⟩, fun ⟨_, h⟩ => diag_norm h⟩, conj_diag,
    CircleWeights.indep, ?_⟩
  intro Γ _ n ρ hu hc
  let e := (LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin n) ℂ)).symm
  let φ : Γ × SU2 →* End ℂ (EuclideanSpace ℂ (Fin n)) := (e : Mat n →* _).comp ρ
  have hφ : ∀ g, φ g = e (ρ g) := fun _ => rfl
  obtain ⟨s, d, r, h1, h2, h3⟩ := CircleWeights.weights Γ (φ.comp (MonoidHom.inl _ _))
    (φ.comp ((MonoidHom.inr _ _).comp circleSU2)) (fun v => by
      let L : Mat n →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
        { toFun := fun A => e A v, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp }
      have h1 : Continuous L := L.continuous_of_finiteDimensional
      have h2 : Continuous fun t : Circle => L (ρ (1, circleSU2 t)) := h1.comp (hc.comp continuous_circleSU2)
      refine h2.congr fun t => ?_
      simp only [L, MonoidHom.comp_apply, MonoidHom.inr_apply, hφ, LinearMap.coe_mk, AddHom.coe_mk])
    (fun g => by
      show star (e (ρ (g, 1))) * e (ρ (g, 1)) = 1
      rw [← map_star, ← map_mul, Matrix.star_eq_conjTranspose, hu, map_one])
    (fun g t => by
      show φ (g, 1) * φ (1, _) = φ (1, _) * φ (g, 1)
      rw [← map_mul, ← map_mul]
      simp)
  refine ⟨s, d, r, h1, fun m g h => h2 m g ?_, fun g c t h => ?_⟩
  · show e (ρ (g, 1)) = 1
    rw [h, map_one]
  · have := h3 g ⟨t, mem_sphere_zero_iff_norm.2 (diag_norm h)⟩
    have hc' : circleSU2 ⟨t, mem_sphere_zero_iff_norm.2 (diag_norm h)⟩ = c := Subtype.ext h.symm
    refine Eq.trans ?_ this
    show _ = LinearMap.trace ℂ _ (φ (g, 1) * φ (1, circleSU2 _))
    rw [← map_mul, hc', Prod.mk_mul_mk, mul_one, one_mul, hφ,
      LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun (Fin n) ℂ).toBasis]
    congr 1
    exact ((LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin n) ℂ)).apply_symm_apply _).symm

end LocalLanglandsTheory
