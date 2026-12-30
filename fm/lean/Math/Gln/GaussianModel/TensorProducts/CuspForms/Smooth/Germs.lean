import Gln.GaussianModel.TensorProducts.CuspForms.Defs
import Mathlib.Analysis.Calculus.ContDiff.Bounds

noncomputable section
namespace GaussianTensorProducts.Cusp.Smooth
open Grand Grand.𝔸 Grand.Limit Matrix Filter Topology
open Chain (join)
open scoped ContDiff

abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ

variable {n : ℕ} {x : Mat n} {g : GL (Fin n) ℝ} {h : GL (Fin n) 𝔸} {t Q : ℝ} {S : Set ℕ}

theorem join_mul (g g' : GL (Fin n) ℝ) (k k') : join g k * join g' k' = join (g * g') (k * k') := by simp [Chain.join, joinGL_mul]
@[simp] theorem join_one : join (1 : GL (Fin n) ℝ) 1 = 1 := by simp [Chain.join]
theorem join_inv (g : GL (Fin n) ℝ) (k) : (join g k)⁻¹ = join g⁻¹ k⁻¹ := inv_eq_of_mul_eq_one_right (by simp [join_mul])

theorem germ_eq (e : g.1 = 1 + of x) (W h) : germ W h x = W (join g 1 * h) := by
  rw [germ, dite_eq_right (e ▸ g.det_ne_zero)]; congr 3; exact Units.ext e.symm

theorem contDiff_det {M : Mat n → Matrix (Fin n) (Fin n) ℝ} (h : ∀ i j, ContDiff ℝ ∞ (M · i j)) : ContDiff ℝ ∞ fun x => (M x).det := by
  simp only [det_apply']
  exact ContDiff.sum fun _ _ => contDiff_const.mul (contDiff_prod fun _ _ => h ..)

theorem contDiff_entry (i j) : ContDiff ℝ ∞ fun x : Mat n => (1 + of x) i j := by simp only [Matrix.add_apply, of_apply]; fun_prop

theorem eventually_unit : ∀ᶠ x : Mat n in 𝓝 0, ∃ g : GL (Fin n) ℝ, g.1 = 1 + of x :=
  ((contDiff_det contDiff_entry).continuous.continuousAt.eventually_ne (y := 0) (by simp)).mono fun _ z => ⟨.mkOfDetNeZero _ z, rfl⟩

theorem contDiffAt_logDet : ContDiffAt ℝ ∞ (fun x : Mat n => -Real.log (1 + of x).det) 0 := ((contDiff_det contDiff_entry).contDiffAt.log (by simp)).neg

theorem contDiffAt_inverse : ContDiffAt ℝ ∞ (fun (x : Mat n) i j => (1 + of x)⁻¹ i j) 0 := by
  simp only [contDiffAt_pi, inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine fun i j => ((contDiff_det contDiff_entry).contDiffAt.inv (by simp)).mul (contDiff_det fun a b => ?_).contDiffAt
  by_cases e : a = j <;> simp only [updateRow_apply, e, ↓reduceIte]
  exacts [contDiff_const, contDiff_entry ..]

theorem position_join (g : GL (Fin n) ℝ) (k h) : position (join g k * h) = -Real.log g.1.det + position h := by
  rw [position, map_mul, Real.log_mul (absDet_pos _).ne' (absDet_pos _).ne', Chain.join, absDet_joinGL _ ⟨k, rfl⟩, Real.log_abs, neg_add]; rfl

theorem val_dilation : (dilation n t).1 = ((Real.exp (t / n), 1) : 𝔸) • 1 := by
  ext1 i j
  change (((stretch n t).1 i j, (GeneralLinearGroup.map Zhat.subtype 1).1 i j) : 𝔸) = _
  rcases eq_or_ne i j with rfl | e <;> simp [stretch, *]

theorem commute_dilation (t) (h : GL (Fin n) 𝔸) : Commute (dilation n t) h := Units.ext (by simp [val_dilation])

theorem dilation_apply (h : GL (Fin n) 𝔸) (i j) : (dilation n t * h).1 i j = (Real.exp (t / n) * (h.1 i j).1, (h.1 i j).2) := by
  ext <;> simp [val_dilation]

theorem dilation_inv : (dilation n t)⁻¹ = dilation n (-t) := inv_eq_of_mul_eq_one_right <| by
  rw [← mul_one (dilation n (-t))]
  ext i j : 2
  simp only [dilation_apply, ← mul_assoc (Real.exp _), ← Real.exp_add]; simp [neg_div]

theorem position_dilation [NeZero n] : position (dilation n t * h) = position h - t := by
  rw [dilation, position_join]
  simp [stretch, mul_div_cancel₀, NeZero.ne n, neg_add_eq_sub]

theorem framed_mono {Q'} (f : Framed S Q h) (l : Q ≤ Q') : Framed S Q' h :=
  ⟨fun i j => (f.1 i j).imp l.trans' l.trans', f.2.imp fun _ d => ⟨d.1, d.2.1.trans l, d.2.2⟩⟩

theorem framed_dilation [NeZero n] (f : Framed S Q h) (t) : Framed S (Real.exp |t| * Q) (dilation n t * h) := by
  have e : (dilation n t * h)⁻¹ = dilation n (-t) * h⁻¹ := by rw [(commute_dilation t h).eq, _root_.mul_inv_rev, dilation_inv]
  have le (t : ℝ) {y : ℝ} (l : |y| ≤ Q) : |Real.exp (t / n) * y| ≤ Real.exp |t| * Q := by
    rw [abs_mul, Real.abs_exp]; gcongr
    exact le_trans (by gcongr; exact le_abs_self t) (div_le_self (abs_nonneg t) (Nat.one_le_cast.2 (NeZero.pos n)))
  obtain ⟨d, m, l, k⟩ := f.2
  refine ⟨fun i j => ?_, d, m, l.trans (le_mul_of_one_le_left (d.cast_nonneg.trans l) (by simp)), fun i j => ?_⟩ <;> simp only [e, dilation_apply]
  exacts [⟨le t (f.1 i j).1, abs_neg t ▸ le (-t) (f.1 i j).2⟩, k i j]

end GaussianTensorProducts.Cusp.Smooth
