import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.MaassForms.HyperbolicAction
import Gln.Results.AllFields.RestrictedTensorProducts.LocalGroups

set_option autoImplicit false

open NumberField Filter Matrix Complex
open NumberField.mixedEmbedding (normAtPlace mixedSpaceOfRealSpace)
open scoped Classical ComplexConjugate

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence
open RamanujanSelberg (G lie uni blockScalarDiagonal Blk emb)
open AutomorphicRepresentation (InfiniteAdeleSpace jArch finiteAdelicInclusion SmFin UnitaryMatrices height rt)
open FlathDecomposition (RealPlace ComplexPlace realPlaceEmbedding₂ complexPlaceAdelicEmbedding)
open GeneralLinearForms.MainStatements₂.Spectrum (infPart IsSmooth)

namespace Geo
variable {F : Type} [Field F] [NumberField F]
open FlathDecomposition.Groups (pR complexPlaceProjection₂ jRe_eq jCo_eq emb_mem map_mem iR_map_star iC_map_star part prod_part rightTranslate_mul rightTranslate_one₂)
open AutomorphicRepComparison.Z.P (iR iC realPlaceInclusion_apply₂ iC_eq_zero_single)

section
omit [NumberField F]
theorem real_mul_inv {y : InfinitePlace F → ℝ} (h : ∀ w, 0 < y w) : mixedSpaceOfRealSpace y * mixedSpaceOfRealSpace y⁻¹ = 1 := ev_ext fun w => by
  rw [map_mul, ev_real, ev_real, map_one, Pi.inv_apply, ofReal_inv, mul_inv_cancel₀ (ofReal_ne_zero.2 (h w).ne')]
def sec (p : Pt F) (hp : p ∈ upper) : GL (Fin 2) (InfiniteAdeleSpace F) where
  val := !![mixedSpaceOfRealSpace p.2, p.1; 0, 1]
  inv := !![mixedSpaceOfRealSpace p.2⁻¹, -(mixedSpaceOfRealSpace p.2⁻¹ * p.1); 0, 1]
  val_inv := by
    rw [mul_fin_two, one_fin_two]
    simp [← mul_assoc, real_mul_inv hp]
  inv_val := by
    rw [mul_fin_two, one_fin_two]
    simp [mul_comm _ (mixedSpaceOfRealSpace p.2), real_mul_inv hp]
theorem sec_section (p : Pt F) (hp : p ∈ upper) : IsSection p (sec p hp) := rfl
theorem section_pos {p : Pt F} (hp : p ∈ upper) {s : GL (Fin 2) (InfiniteAdeleSpace F)} (hs : IsSection p s) : Positive s := fun w => by
  rw [hs, det_fin_two_of, mul_one, mul_zero, sub_zero]
  exact hp w.1
theorem section_act {p : Pt F} (hp : p ∈ upper) {s : GL (Fin 2) (InfiniteAdeleSpace F)} (hs : IsSection p s) : act s (0, 1) = p := by
  rw [act_tri (by rw [hs]; rfl) (by rw [hs]; rfl), hs]
  refine Prod.ext (by simp) (funext fun w => ?_)
  simp [ev_real, abs_of_pos (hp w)]

theorem scalarDiagonal_val (z : (InfiniteAdeleSpace F)ˣ) : (blockScalarDiagonal 2 z : GL (Fin 2) (InfiniteAdeleSpace F)).val = z.val • 1 := by
  ext a b : 1
  show diagonal _ a b = _
  fin_cases a <;> fin_cases b <;> simp
theorem mul_scalarDiagonal_comm (z : (InfiniteAdeleSpace F)ˣ) (g : GL (Fin 2) (InfiniteAdeleSpace F)) : g * blockScalarDiagonal 2 z = blockScalarDiagonal 2 z * g := Units.ext (by simp [scalarDiagonal_val])
theorem unit_ne (z : (InfiniteAdeleSpace F)ˣ) (w : InfinitePlace F) : ev w z.val ≠ 0 := (z.isUnit.map (ev w)).ne_zero
theorem unit_re (z : (InfiniteAdeleSpace F)ˣ) (w : RealPlace F) : z.val.1 w ≠ 0 := fun h => unit_ne z w.1 (by rw [ev_re, h, ofReal_zero])
theorem det_scalarDiagonal (z : (InfiniteAdeleSpace F)ˣ) : (blockScalarDiagonal 2 z : GL (Fin 2) (InfiniteAdeleSpace F)).val.det = z.val * z.val := by simp [scalarDiagonal_val, sq]
theorem positive_diagonal_two (z : (InfiniteAdeleSpace F)ˣ) : Positive (blockScalarDiagonal 2 z) := fun w => by
  rw [det_scalarDiagonal]
  exact mul_self_pos.2 (unit_re z w)
theorem denominator_scalar (z : (InfiniteAdeleSpace F)ˣ) (p : Pt F) (w : InfinitePlace F) : den (blockScalarDiagonal 2 z) p w = ‖ev w z.val‖ ^ 2 := by simp [den, scalarDiagonal_val, ev_norm]
theorem act_scalarDiagonal (z : (InfiniteAdeleSpace F)ˣ) (p : Pt F) : act (blockScalarDiagonal 2 z) p = p := by
  refine Prod.ext (ev_ext fun w => ?_) (funext fun w => ?_)
  · have n := unit_ne z w
    have n' : conj (ev w z.val) ≠ 0 := (map_ne_zero _).2 n
    rw [act_fst, denominator_scalar, ofReal_pow, ← mul_conj']
    simp [scalarDiagonal_val]
    field_simp
  · have n := norm_ne_zero_iff.2 (unit_ne z w)
    rw [act_snd, denominator_scalar, det_scalarDiagonal, map_mul, norm_mul]
    field_simp
theorem sign_cases (z : (InfiniteAdeleSpace F)ˣ) (w : RealPlace F) : (SignType.sign (z.val.1 w) : ℂ) = 1 ∨ (SignType.sign (z.val.1 w) : ℂ) = -1 := by
  rcases lt_or_gt_of_ne (unit_re z w) with h | h
  · exact .inr (by simp [sign_neg h])
  · exact .inl (by simp [sign_pos h])
theorem unitaryCocycle_scalarDiagonal (z : (InfiniteAdeleSpace F)ˣ) (p : Pt F) (w : RealPlace F) : ph (blockScalarDiagonal 2 z) p w = SignType.sign (z.val.1 w) := by
  have n := ofReal_ne_zero.2 (unit_re z w)
  rw [unitaryCocycle_eq, denominator_scalar, Real.sqrt_sq (norm_nonneg _), ev_re w z.val, norm_real, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne (unit_re z w) with h | h
  · simp [scalarDiagonal_val, ev_re, sign_neg h, abs_of_neg h, n]
  · simp [scalarDiagonal_val, ev_re, sign_pos h, abs_of_pos h, n]

theorem mem_maximalCompact_iff₁₀ (g : GL (Fin 2) (InfiniteAdeleSpace F)) : g ∈ UnitaryMatrices 2 (InfiniteAdeleSpace F) ↔ ∀ w i j,
    ev w (g i 0) * conj (ev w (g j 0)) + ev w (g i 1) * conj (ev w (g j 1)) = if i = j then 1 else 0 := by
  have e (w i j) : ev w ((g.val * star g.val) i j) = ev w (g i 0) * conj (ev w (g j 0)) + ev w (g i 1) * conj (ev w (g j 1)) := by
    rw [mul_apply, Fin.sum_univ_two, star_apply, star_apply, map_add, map_mul, map_mul, ev_star, ev_star]
  have o (w) (i j : Fin 2) : ev w ((1 : Matrix (Fin 2) (Fin 2) (InfiniteAdeleSpace F)) i j) = if i = j then 1 else 0 := by
    rw [one_apply, apply_ite (ev w), map_one, map_zero]
  refine mem_unitaryGroup_iff.trans ⟨fun h w i j => by rw [← e, h, o], fun h => Matrix.ext fun i j => ev_ext fun w => by rw [e, h, o]⟩
theorem den_base (g : GL (Fin 2) (InfiniteAdeleSpace F)) (w : InfinitePlace F) :
    (den g (0, 1) w : ℂ) = ev w (g 1 0) * conj (ev w (g 1 0)) + ev w (g 1 1) * conj (ev w (g 1 1)) := by
  simp [den_eq, add_comm]
theorem act_base (g : GL (Fin 2) (InfiniteAdeleSpace F)) (w : InfinitePlace F) :
    ev w (act g (0, 1)).1 = (ev w (g 0 0) * conj (ev w (g 1 0)) + ev w (g 0 1) * conj (ev w (g 1 1))) / den g (0, 1) w := by
  simp [act_fst, add_comm]
theorem denominator_of_mem_maximalCompact {g : GL (Fin 2) (InfiniteAdeleSpace F)} (hg : g ∈ UnitaryMatrices 2 (InfiniteAdeleSpace F)) (w : InfinitePlace F) : den g (0, 1) w = 1 :=
  ofReal_injective (by rw [den_base, (mem_maximalCompact_iff₁₀ g).1 hg w 1 1]; simp)
theorem act_basePoint_of_mem_maximalCompact {g : GL (Fin 2) (InfiniteAdeleSpace F)} (hg : g ∈ UnitaryMatrices 2 (InfiniteAdeleSpace F)) : act g (0, 1) = (0, 1) := by
  refine Prod.ext (ev_ext fun w => ?_) (funext fun w => ?_)
  · rw [act_base, (mem_maximalCompact_iff₁₀ g).1 hg w 0 1]
    simp
  · have d := congrArg (ev w) (Unitary.mul_star_self_of_mem (det_of_mem_unitary hg))
    rw [map_mul, ev_star, map_one, mul_conj', ← ofReal_pow, ofReal_eq_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at d
    rw [act_snd, denominator_of_mem_maximalCompact hg, d]
    simp
theorem inv_mul_mem_maximalCompact {g h : GL (Fin 2) (InfiniteAdeleSpace F)} (hg : g ∈ UnitaryMatrices 2 (InfiniteAdeleSpace F)) (hh : h ∈ UnitaryMatrices 2 (InfiniteAdeleSpace F)) : g⁻¹ * h ∈ UnitaryMatrices 2 (InfiniteAdeleSpace F) := by
  have e : (g⁻¹).val = star g.val := Units.inv_eq_of_mul_eq_one_right (mem_unitaryGroup_iff.1 hg)
  show (g⁻¹).val * h.val ∈ unitaryGroup (Fin 2) (InfiniteAdeleSpace F)
  rw [e]
  exact mul_mem (Unitary.star_mem hg) hh
theorem stabiliser {h : GL (Fin 2) (InfiniteAdeleSpace F)} (hh : act h (0, 1) = (0, 1)) :
    ∃ z : (InfiniteAdeleSpace F)ˣ, (∀ w, 0 < z.val.1 w) ∧ h * blockScalarDiagonal 2 z ∈ UnitaryMatrices 2 (InfiniteAdeleSpace F) := by
  have pos (w) : 0 < (√(den h (0, 1) w))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (den_pos h (base_upper w)))
  refine ⟨Units.mkOfMulEqOne _ _ (real_mul_inv pos), fun w => pos w.1, (mem_maximalCompact_iff₁₀ _).2 fun w i j => ?_⟩
  have ne := ofReal_ne_zero.2 (den_pos h (base_upper w)).ne'
  have D := den_base h w
  have X := act_base h w
  have Y := act_snd h (0, 1) w
  rw [hh] at X Y
  have r : ((√(den h (0, 1) w))⁻¹ : ℝ) * ((√(den h (0, 1) w))⁻¹ : ℝ) * (den h (0, 1) w : ℂ) = 1 := by
    rw [← ofReal_mul, ← mul_inv, Real.mul_self_sqrt (den_nonneg _ _ _), ofReal_inv, inv_mul_cancel₀ ne]
  have X1 := (div_eq_zero_iff.1 (X.symm.trans (map_zero _))).resolve_right ne
  have X2 := congrArg conj X1
  have Y1 : ev w h.val.det * conj (ev w h.val.det) = (den h (0, 1) w : ℂ) ^ 2 := by
    rw [mul_conj', (div_eq_one_iff_eq (den_pos h (base_upper w)).ne').1 Y.symm |>.symm]
    simp
  rw [det_fin_two] at Y1
  simp only [map_add, map_mul, map_sub, conj_conj, map_zero] at X2 Y1
  simp only [Units.val_mul, scalarDiagonal_val, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul, map_mul, Units.val_mkOfMulEqOne, ev_real, conj_ofReal]
  generalize (((√(den h (0, 1) w))⁻¹ : ℝ) : ℂ) = ρ at r ⊢
  generalize (den h (0, 1) w : ℂ) = δ at *
  have A : ev w (h 0 0) * conj (ev w (h 0 0)) + ev w (h 0 1) * conj (ev w (h 0 1)) = δ := by
    refine mul_right_cancel₀ ne ?_
    linear_combination Y1 + (ev w (h 0 0) * conj (ev w (h 0 0)) + ev w (h 0 1) * conj (ev w (h 0 1))) * D +
      (conj (ev w (h 0 0)) * ev w (h 1 0) + conj (ev w (h 0 1)) * ev w (h 1 1)) * X1
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, ite_true, zero_ne_one, one_ne_zero, ite_false]
  · linear_combination r + ρ * ρ * A
  · linear_combination ρ * ρ * X1
  · linear_combination ρ * ρ * X2
  · linear_combination r - ρ * ρ * D
end

theorem rot_mem (θ : ℝ) : rot θ ∈ UnitaryMatrices 2 ℝ := by
  refine mem_unitaryGroup_iff.2 ?_
  have e : star (rot θ).val = !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  rw [e]
  show !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] * _ = _
  rw [mul_fin_two, one_fin_two]
  have := Real.cos_sq_add_sin_sq θ
  congr <;> linarith
theorem exists_rot {κ : GL (Fin 2) ℝ} (h : κ ∈ UnitaryMatrices 2 ℝ) (pos : 0 < κ.val.det) : ∃ θ, κ = rot θ := by
  have u := mem_unitaryGroup_iff.1 h
  have e (i j) : κ i 0 * κ j 0 + κ i 1 * κ j 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    rw [← u, mul_apply, Fin.sum_univ_two]; rfl
  have e0 : _ = (1 : ℝ) := e 0 0
  have e1 : _ = (1 : ℝ) := e 1 1
  have e2 : _ = (0 : ℝ) := e 0 1
  rw [det_fin_two] at pos
  have d : κ 0 0 * κ 1 1 - κ 0 1 * κ 1 0 = 1 := by
    refine (pow_eq_one_iff_of_nonneg pos.le two_ne_zero).1 ?_
    linear_combination (κ 1 0 * κ 1 0 + κ 1 1 * κ 1 1) * e0 + e1 - (κ 0 0 * κ 1 0 + κ 0 1 * κ 1 1) * e2
  have n : ‖(κ 0 0 + κ 0 1 * I : ℂ)‖ = 1 := by rw [norm_add_mul_I, sq, sq, e0, Real.sqrt_one]
  have c := cos_arg (norm_ne_zero_iff.1 (n.trans_ne one_ne_zero))
  have s := sin_arg (κ 0 0 + κ 0 1 * I : ℂ)
  rw [n] at c s
  refine ⟨arg (κ 0 0 + κ 0 1 * I : ℂ), Units.ext ?_⟩
  show _ = !![Real.cos _, Real.sin _; -Real.sin _, Real.cos _]
  rw [c, s]
  ext a b
  fin_cases a <;> fin_cases b <;> simp
  · linear_combination κ 0 0 * e2 - κ 1 0 * e0 - κ 0 1 * d
  · linear_combination κ 0 1 * e2 - κ 1 1 * e0 + κ 0 0 * d

variable (k : RealPlace F → ℤ)
def eigen : Submonoid (GL (Fin 2) (InfiniteAdeleSpace F)) where
  carrier := {x | ∃ c : ℂ, ∀ φ, Weighted k φ → rt (jArch x) φ = c • φ}
  one_mem' := ⟨1, fun φ _ => by rw [map_one, rightTranslate_one₂, one_smul]⟩
  mul_mem' := fun {a b} ⟨c, hc⟩ ⟨d, hd⟩ => ⟨d * c, fun φ h => by
    rw [map_mul, rightTranslate_mul, hd φ h, mul_smul, ← hc φ h]; rfl⟩
theorem mem_eigen_of_mem_maximalCompact {κ : GL (Fin 2) (InfiniteAdeleSpace F)} (h : κ ∈ UnitaryMatrices 2 (InfiniteAdeleSpace F)) (pos : Positive κ) : κ ∈ eigen k := by
  obtain ⟨l, hl⟩ := prod_part κ
  rw [← hl]
  refine list_prod_mem fun y hy => ?_
  obtain ⟨w | w, -, rfl⟩ := List.mem_map.1 hy
  · obtain ⟨θ, e⟩ := exists_rot (map_mem (pR w) (fun _ => rfl) h) (lt_of_lt_of_eq (pos w) ((pR w).map_det κ.val))
    exact ⟨_, fun φ hφ => by rw [part, ← jRe_eq, e, hφ.1 w θ]⟩
  · exact ⟨1, fun φ hφ => by
      rw [part, ← jCo_eq, one_smul]
      exact funext (hφ.2.1 w _ (map_mem (complexPlaceProjection₂ w) (fun _ => rfl) h))⟩
theorem kFinite_of_weighted (φ : G F 2 → ℂ) (hφ : Weighted k φ) : KFinite φ := by
  let sg (κ : UnitaryMatrices 2 (InfiniteAdeleSpace F)) : Set (RealPlace F) := {w | 0 < κ.1.val.det.1 w}
  let r (S : Set.range sg) : G F 2 → ℂ := rt (jArch S.2.choose.1) φ
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range r)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range r)) (Submodule.span_le.2 ?_)
  rintro _ ⟨κ, h, rfl⟩
  let S : Set.range sg := ⟨_, ⟨κ, h⟩, rfl⟩
  have e : κ = S.2.choose.1 * (S.2.choose.1⁻¹ * κ) := (mul_inv_cancel_left _ _).symm
  obtain ⟨c, hc⟩ := mem_eigen_of_mem_maximalCompact k (inv_mul_mem_maximalCompact S.2.choose.2 h) fun w => by
    have s : 0 < S.2.choose.1.val.det.1 w ↔ 0 < κ.val.det.1 w := Set.ext_iff.1 S.2.choose_spec w
    have d := det_mul_re w S.2.choose.1 (S.2.choose.1⁻¹ * κ)
    rw [← e] at d
    rcases lt_or_gt_of_ne (det_ne w S.2.choose.1) with q | q
    · have := lt_of_le_of_ne (not_lt.1 (mt s.2 q.not_gt)) (det_ne w κ)
      exact pos_of_mul_neg_right (d ▸ this) q.le
    · exact (mul_pos_iff_of_pos_left q).1 (d ▸ s.1 q)
  have t : rt (jArch κ) φ = c • r S := by
    rw [congrArg jArch e, map_mul, rightTranslate_mul, hc φ hφ]; rfl
  rw [t]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨S, rfl⟩)

end Geo
end MainClauses.ArithmeticGeometry.Congruence
