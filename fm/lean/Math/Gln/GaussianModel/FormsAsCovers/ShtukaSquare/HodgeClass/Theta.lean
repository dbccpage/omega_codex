import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Defs

noncomputable section
namespace FormsAsCovers.Blur.Hodge
open Grand Chain 𝔸 MeasureTheory Set Real
open scoped FourierTransform SchwartzMap
variable {n a : ℕ} {φ ψ : Test (Fin n) ℝ} {R r : ℝ} {x : Fin n → 𝔸}

theorem widen_apply (h : R ≠ 0) (φ : Test (Fin n) ℝ) (x) : widen R φ x = φ (vec (R⁻¹ • real x) (finite x)) := by
  rw [widen, dite_eq_right_of_eq_false (eq_false h), Test.dilate_apply, idele_inv, idele_smul]; simp

@[simp] theorem widen_one (φ : Test (Fin n) ℝ) : widen 1 φ = φ := by ext x; simp [widen_apply]

@[simp] theorem widen_apply_zero (R) (φ : Test (Fin n) ℝ) : widen R φ 0 = φ 0 := by unfold widen; split_ifs <;> simp

theorem mirror_widen (p : 0 < R) (φ : Test (Fin n) ℝ) : Test.mirror (widen R φ) = R ^ n • widen R⁻¹ (Test.mirror φ) := by
  have e : (Units.mk0 R p.ne')⁻¹ = .mk0 R⁻¹ (inv_pos.2 p).ne' := Units.ext rfl
  simp [widen, p.ne', Test.mirror_dilate, inorm_idele, abs_of_pos p, e]

theorem mirror_spread (p : 0 < R) (φ : Test (Fin n) ℝ) : Test.mirror (spread R φ) = widen R⁻¹ (Test.mirror φ) := by
  rw [spread, map_smul, mirror_widen p, inv_smul_smul₀ (by positivity)]

theorem integral_spread (p : 0 < R) (φ : Test (Fin n) ℝ) : ∫ x, spread R φ x = ∫ x, φ x := by
  rw [← Test.mirror_apply_zero, mirror_spread p]; simp

@[simp] theorem spread_apply_zero (R) (φ : Test (Fin n) ℝ) : spread R φ 0 = (R ^ n)⁻¹ * φ 0 := by simp [spread]

@[simp] theorem spread_one (φ : Test (Fin n) ℝ) : spread 1 φ = φ := by simp [spread]

namespace IsTheta

theorem mirror_mirror (h : IsTheta φ) : Test.mirror (Test.mirror φ) = φ := by ext x; simp [Test.mirror_mirror, h.even]

protected theorem mirror (h : IsTheta φ) : IsTheta (Test.mirror φ) := ⟨Test.mirror_neg φ, h.mirror_nonneg, by rw [h.mirror_mirror]; exact h.nonneg⟩

protected theorem add (h : IsTheta φ) (k : IsTheta ψ) : IsTheta (φ + ψ) :=
  ⟨fun x => by simp [h.even, k.even], fun x => add_nonneg (h.nonneg x) (k.nonneg x), fun x => by
    rw [map_add]; exact add_nonneg (h.mirror_nonneg x) (k.mirror_nonneg x)⟩

protected theorem smul (h : IsTheta φ) (p : 0 ≤ r) : IsTheta (r • φ) :=
  ⟨fun x => by simp [h.even], fun x => mul_nonneg p (h.nonneg x), fun x => by rw [map_smul]; exact mul_nonneg p (h.mirror_nonneg x)⟩

protected theorem act (h : IsTheta φ) (g : GL (Fin n) 𝔸) : IsTheta (g • φ) :=
  ⟨fun x => by simp [Matrix.mulVec_neg, h.even], fun _ => h.nonneg _, fun x => by
    rw [mirror_act_apply]; exact mul_nonneg (absDet_pos g).le (h.mirror_nonneg _)⟩

protected theorem widen (h : IsTheta φ) (p : 0 < R) : IsTheta (widen R φ) :=
  ⟨fun x => by simp [widen_apply p.ne', vec_neg, h.even], fun x => widen_apply p.ne' φ x ▸ h.nonneg _, fun x => by
    rw [mirror_widen p, Test.smul_apply, widen_apply (inv_pos.2 p).ne']; exact mul_nonneg (by positivity) (h.mirror_nonneg _)⟩

protected theorem spread (h : IsTheta φ) (p : 0 < R) : IsTheta (spread R φ) := (h.widen p).smul (by positivity)

end IsTheta

open Classical in
theorem bell_apply (x) : bell n x = if finite x ∈ lattice (Fin n) 1 then exp (-π * ‖real x‖ ^ 2) else 0 := by
  rw [bell, Test.cell_apply _ _ one_ne_zero, sub_zero, (Blocks.exists_gaussian (κ := Fin n) pi_pos).choose_spec]

open Classical in
theorem widen_bell (z : R ≠ 0) (x) : widen R (bell n) x = if finite x ∈ lattice (Fin n) 1 then exp (-π * ‖R⁻¹ • real x‖ ^ 2) else 0 :=
  (widen_apply z ..).trans (bell_apply _)

@[simp] theorem bell_zero : bell n 0 = 1 := by simp [bell_apply]

@[simp] theorem level_bell : (bell n).level = 1 := Test.level_cell_one _

@[simp] theorem mirror_bell : Test.mirror (bell n) = bell n := by
  set f : 𝓢(Euc (Fin n), ℂ) := (Test.toComplex (bell n)).slice 0 with d
  have v : ⇑f = fun u => (Blocks.weight (Fintype.card (Fin n) - 0) (-0) u : ℂ) := by ext u; simp [d, bell_apply, Blocks.weight]
  have e : Test.toComplex (bell n) = .cell f 0 1 := by
    ext x; rw [Test.cell_apply _ _ one_ne_zero, sub_zero, Test.toComplex_apply, bell_apply, v]; split_ifs <;> simp [Blocks.weight]
  have t : 𝓕 f = f := by ext u; rw [SchwartzMap.fourier_coe, v, Blocks.fourier_weight]; simp [Blocks.weight]
  ext x
  rw [Test.mirror_apply, e, Test.transform_cell, t]; simp [← e]

@[simp] theorem integral_bell : ∫ x, bell n x = 1 := by rw [← Test.mirror_apply_zero, mirror_bell, bell_zero]

theorem bell_nonneg (x) : 0 ≤ bell n x := by rw [bell_apply]; positivity

theorem isTheta_bell : IsTheta (bell n) := ⟨fun x => by by_cases m : finite x ∈ lattice (Fin n) 1 <;> simp [bell_apply, m], bell_nonneg, by simpa using bell_nonneg⟩

theorem widen_bell_le (p : 0 < r) (l : r ≤ 1) (x) : widen r (bell n) x ≤ bell n x := by
  have : ‖real x‖ ≤ ‖r⁻¹ • real x‖ := by
    rw [norm_smul, norm_of_nonneg (inv_pos.2 p).le]; exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ p).2 l)
  simp only [widen_apply p.ne', bell_apply, finite_vec, real_vec, neg_mul]
  by_cases m : finite x ∈ lattice (Fin n) 1 <;> simp only [m, ite_true, ite_false, le_rfl]
  gcongr

theorem le_widen_bell (p : 0 < R) (m : x ∈ box R 1) : exp (-π) ≤ widen R (bell n) x := by
  have : ‖R⁻¹ • real x‖ ≤ 1 := by rw [norm_smul, norm_of_nonneg (inv_pos.2 p).le, inv_mul_le_one₀ p]; exact m.1
  simp only [widen_apply p.ne', bell_apply, finite_vec, real_vec, neg_mul, m.2, ite_true, exp_le_exp, neg_le_neg_iff]
  exact mul_le_of_le_one_right pi_pos.le (pow_le_one₀ (norm_nonneg _) this)

theorem exists_theta (z : n ≠ 0) {s t : ℝ} (p : 0 < s) (q : 0 < t) : ∃ φ : Test (Fin n) ℝ, IsTheta φ ∧ φ 0 = s ∧ ∫ x, φ x = t := by
  have r : 0 < (t / s) ^ (n : ℝ)⁻¹ := by positivity
  refine ⟨_, (isTheta_bell.widen r).smul p.le, by simp, ?_⟩
  rw [← Test.mirror_apply_zero, map_smul, mirror_widen r, rpow_inv_natCast_pow (by positivity) z]; simp [field]

theorem summable_dyadic (z : a ≠ 0) : Summable fun j : ℕ => ((2 ^ j : ℝ) ^ a)⁻¹ :=
  (summable_geometric_of_lt_one (r := (2 ^ a)⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two z))).congr fun j => by
    rw [inv_pow, pow_right_comm]

theorem summable_class (z : a ≠ 0) : Summable fun j : ℕ => ((2 ^ j : ℝ) ^ a)⁻¹ * (((2 ^ j : ℝ) ^ n)⁻¹ + 1) :=
  ((summable_dyadic (a := a + n) (by omega)).add (summable_dyadic z)).congr fun j => by rw [pow_add]; ring

theorem factor_nonneg : 0 ≤ factor n a := by unfold factor; positivity

theorem factor_pos (z : a ≠ 0) : 0 < factor n a := inv_pos.2 ((summable_class z).tsum_pos (fun _ => by positivity) 0 (by positivity))

theorem isTheta_term (a j) : IsTheta (term n a j) :=
  have h := (isTheta_bell (n := n)).spread (pow_pos two_pos j)
  (h.add h.mirror).smul (mul_nonneg factor_nonneg (by positivity))

@[simp] theorem mirror_term (a j) : Test.mirror (term n a j) = term n a j := by
  rw [term, map_smul, map_add, (isTheta_bell.spread (pow_pos two_pos j)).mirror_mirror, add_comm]

theorem hasSum_term_zero (z : a ≠ 0) : HasSum (fun j => term n a j 0) 1 := by
  convert! (summable_class (n := n) z).hasSum.mul_left (factor n a) using 1
  · ext j; simp [term, integral_spread, mul_assoc]; ring
  · exact (inv_mul_cancel₀ (inv_pos.1 (factor_pos z)).ne').symm

theorem hasSum_integral_term (z : a ≠ 0) : HasSum (fun j => ∫ x, term n a j x) 1 := by
  simpa only [← Test.mirror_apply_zero, mirror_term] using hasSum_term_zero z

end FormsAsCovers.Blur.Hodge
