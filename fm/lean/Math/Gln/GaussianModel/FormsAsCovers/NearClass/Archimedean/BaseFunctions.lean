import Gln.GaussianModel.FormsAsCovers.NearClass.Archimedean.ClassAtPoint
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.Length
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.BasePolarisation
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.Exterior

namespace FormsAsCovers.Near.Arch

open Infinity Infinity.Norm Complex
open Newton (tw idx wirtingerDeriv)
open Thom (dyCovector)
open scoped ContDiff ComplexConjugate

noncomputable section

variable {n : ℕ} {x : Point n}

def reDet : Fn n := ⟨fun x => (detAt x).re, reCLM.contDiff.comp Newton.contDiff_detAt, fun _ _ _ _ => rfl⟩
def imDet : Fn n := ⟨fun x => (detAt x).im, imCLM.contDiff.comp Newton.contDiff_detAt, fun _ _ _ _ => rfl⟩

def baseFn : Fin 3 → Fn n := ![reDet, imDet, reDet * reDet + imDet * imDet]

theorem wirt_detAt_eq_ite (e v) : wirtingerDeriv e detAt x v = if e then 0 else fderiv ℝ detAt x v := by
  have d : DifferentiableAt ℂ detAt x := by unfold detAt; simp only [Matrix.det_apply', Matrix.of_apply]; fun_prop
  cases e <;> simp [wirtingerDeriv, d.fderiv_restrictScalars ℝ, tw, ← mul_assoc]; ring

theorem fderiv_dir (a) : fderiv ℝ detAt x (dir a) = 0 := by
  rw [← (diff Newton.contDiff_detAt).lineDeriv_eq_fderiv]; cases a <;> simp [lineDeriv, detAt, dir]

theorem der_false_det (a : Idx n) : der false a detAt = fun _ => 0 := by ext; cases a <;> simp [der, wirt_detAt_eq_ite, vec, fderiv_dir]

theorem dyAt_idx_eq_ite (e e' a) : dyCovector e x (idx e' a) = if e' = e then tw e (Polar.slopeY x a) else 0 := by
  rw [dyCovector, Finset.sum_apply, Finset.sum_eq_single a (fun b _ h => by simp [h.symm]) (by simp)]
  cases a <;> simp [Pi.single_apply, Polar.slopeY, Newton.βC_apply, Matrix.mulVec, dotProduct]

theorem der_true_det (ne : detAt x ≠ 0) (a : Idx n) : der true a detAt x = -detAt x * dyCovector false x a := by
  obtain a | a := a
  swap
  · simp [der, wirt_detAt_eq_ite, show dyCovector false x (.inr a) = 0 from dyAt_idx_eq_ite false true a]
  have h := (Polar.deriv_det_y ne 0 (Pi.single (M := fun _ => ℂ) a 1 ∘ .inl, Pi.single (M := fun _ => ℂ) a 1 ∘ .inr)).1.lineDeriv
  rw [(diff Newton.contDiff_detAt).lineDeriv_eq_fderiv, map_zero, zero_add, Sum.elim_comp_inl_inr,
    show Unit.slideMap x _ = slide x a by cases a <;> ext <;> simp [Unit.slideMap_apply, slide, Pi.single_apply]] at h
  simp [der, wirt_detAt_eq_ite, vec, h, show dyCovector false x (.inl a) = _ from dyAt_idx_eq_ite false false a, tw]

theorem der_true_conj (a : Idx n) : der true a (fun x => conj (detAt x)) = fun _ => 0 :=
  funext fun x => (map_eq_zero (starRingEnd ℂ)).1 (by simp [conj_der, der_false_det])

theorem der_false_conj (ne : detAt x ≠ 0) (a : Idx n) : der false a (fun x => conj (detAt x)) x = conj (detAt x) * dyCovector true x a := by
  apply (starRingEnd ℂ).injective
  have l e a : dyCovector e x (.inl a) = _ := dyAt_idx_eq_ite e false a
  have r e a : dyCovector e x (.inr a) = _ := dyAt_idx_eq_ite e true a
  cases a <;> simp [conj_der, der_true_det ne, l, r, Norm.sign, tw]

theorem linear_det (ne : detAt x ≠ 0) {f : Fn n} (c d : ℂ) (e : cx f = fun x => c * detAt x + d * conj (detAt x)) :
    derivLinearMap x false f = (d * conj (detAt x)) • dyCovector true x ∧ derivLinearMap x true f = (-c * detAt x) • dyCovector false x ∧ hessianLinearMap x f = 0 := by
  have a := Newton.contDiff_detAt (n := n)
  have b : ContDiff ℝ ∞ fun x : Point n => conj (detAt x) := conjCLE.contDiff.comp a
  have lin {u v : Point n → ℂ} (a : ContDiff ℝ ∞ u) (b : ContDiff ℝ ∞ v) (s i) : der s i (fun x => c * u x + d * v x) = fun x => c * der s i u x + d * der s i v x := by
    rw [der_add (contDiff_const.mul a) (contDiff_const.mul b), der_const_mul a, der_const_mul b]
  refine ⟨?_, ?_, ?_⟩
  · ext; simp [derivLinearMap, e, lin a b, der_false_det, der_false_conj ne, mul_assoc]
  · ext; simp [derivLinearMap, e, lin a b, der_true_det ne, der_true_conj, mul_assoc]
  ext i j
  have := curl_swap a x i j
  simp only [curl, der_false_det, der_const, sub_self, zero_eq_neg, sub_eq_zero] at this
  simp only [hessianLinearMap, LinearMap.coe_mk, AddHom.coe_mk, curl, e, lin a b, lin (contDiff_der a _ _) (contDiff_der b _ _)]
  simp [this, der_true_conj]

theorem exists_base {S d c M} {a : Fin 3 → ExteriorFockSpace (Idx n)} (ne : detAt x ≠ 0) (le : ‖detAt x‖⁻¹ ≤ M) (h : ∀ i, Size S d (a i) c) :
    ∃ w : Fin 3 → ExteriorFockSpace (Idx n), (∀ k, Size S d (w k) ((4 * M + M ^ 2) * c)) ∧ ∑ k, (times x (baseFn k) (w k)).2 =
      (by₁ (dyCovector true x) (a 0), by₁ (dyCovector false x) (a 1), by₁ (dyCovector true x) (by₁ (dyCovector false x) (a 2))) := by
  have s := ((h 0).plus (h 2)).smul (conj (detAt x))⁻¹
  have t := ((h 2).sub (h 1)).smul (detAt x)⁻¹
  refine ⟨![(conj (detAt x))⁻¹ • (a 0 + a 2) + (detAt x)⁻¹ • (a 2 - a 1), I • ((detAt x)⁻¹ • (a 2 - a 1) - (conj (detAt x))⁻¹ • (a 0 + a 2)),
    -(detAt x * conj (detAt x))⁻¹ • a 2], fun k => ?_, ?_⟩
  · have := (h 0).nonneg; have : 0 ≤ M := le.trans' (by positivity)
    have : 0 ≤ M * c := by positivity
    have : 0 ≤ M ^ 2 * c := by positivity
    fin_cases k <;> [refine (s.plus t).of_le ?_; refine ((t.sub s).smul I).of_le ?_; refine ((h 2).smul _).of_le ?_] <;>
      simp only [norm_inv, norm_conj, norm_I, norm_neg, mul_inv, norm_mul, ← sq] <;> grw [le] <;> linarith
  obtain ⟨r₁, r₂, r₃⟩ := linear_det ne (f := reDet) 2⁻¹ 2⁻¹ (funext fun x => (re_eq_add_conj _).trans (by ring))
  obtain ⟨i₁, i₂, i₃⟩ := linear_det ne (f := imDet) (2 * I)⁻¹ (-(2 * I)⁻¹) (funext fun x => (im_eq_sub_conj _).trans (by ring))
  have one (f : Fn n) s : derivLinearMap x s (f * f) = (2 * cx f x) • derivLinearMap x s f := by ext; simp [derivLinearMap, complexify_mul₃, der_mul (smooth f) (smooth f)]; ring
  have two {f : Fn n} (z : hessianLinearMap x f = 0) : hessianLinearMap x (f * f) = (2 : ℂ) • cross (derivLinearMap x false f) (derivLinearMap x true f) :=
    (congrArg (hessianMatrix · x) (complexify_mul₃ f f)).trans ((hessianMatrix_mul (smooth f) (smooth f) x).trans (by rw [show hessianMatrix (cx f) x = 0 from z, two_smul, smul_zero, zero_add, zero_add]; rfl))
  have hess : hessianLinearMap x (reDet * reDet + imDet * imDet) = cross (-(detAt x * conj (detAt x)) • dyCovector true x) (dyCovector false x) := by
    simp only [map_add, two r₃, two i₃, r₁, r₂, i₁, i₂, map_smul, LinearMap.smul_apply]
    match_scalars; field_simp; simp; ring
  have ne' : conj (detAt x) ≠ 0 := by simpa
  have zero w : by₂ (0 : Idx n → Idx n → ℂ) w = 0 := by simp [by₂]
  simp only [Fin.sum_univ_three, times, baseFn, Matrix.cons_val, hess, r₃, i₃, zero, by₂_cross, Prod.mk_add_mk, Prod.mk.injEq]
  simp only [map_add, map_sub, one, r₁, r₂, i₁, i₂, map_smul, LinearMap.smul_apply, LinearMap.add_apply,
    show cx reDet x = _ from re_eq_add_conj _, show cx imDet x = _ from im_eq_sub_conj _]
  have := I_sq
  refine ⟨?_, ?_, ?_⟩ <;> match_scalars <;> field_simp <;> clear * - this <;> grind

end
end FormsAsCovers.Near.Arch
