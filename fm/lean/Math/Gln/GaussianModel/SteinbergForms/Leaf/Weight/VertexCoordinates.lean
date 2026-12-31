import Gln.GaussianModel.SteinbergForms.Leaf.Weight.GoodWeightReadings

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open Roots (log)
open Filter Finset
open scoped NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {n m : ℕ} [NeZero n]

theorem Roots.coord_sub_tilt (x : Roots ℂ_[ℓ]) : ‖untilt x.coord - untilt (Curve.tilt x - 1)‖₊ ≤ max (pw 1) (‖x‖₊ ^ (2 * ℓ : ℝ)⁻¹) * ‖x‖₊ := by
  suffices h : ‖x.coord - (Curve.tilt x - 1)‖₊ ≤ ‖x‖₊ ^ (2 * ℓ : ℝ)⁻¹ * ‖x‖₊ by
    convert nn_add_le ((untilt_add (x.coord - (Curve.tilt x - 1)) (Curve.tilt x - 1)).trans
      (mul_le_mul' le_sup_left (max_le (nn_sub_le (by simp) (by simp)) (by simp)))) ((nnnorm_untilt _).trans_le (h.trans (mul_le_mul_left (le_max_right (pw 1) _) _))) using 2
    rw [sub_add_cancel]; ring
  obtain rfl | o := eq_or_ne x 0; · simp
  have l := ell_gt
  obtain ⟨u, p, e⟩ : ∃ u > 0, ‖x‖₊ = pw (ℓ * u) := ⟨_, div_pos (size_pos o) (sub_pos.2 l), (nnnorm_eq o).trans (by ring_nf)⟩
  have r : 0 < ℓ * u - u / 2 := by nlinarith
  have c := onCircle_gauss r
  have A := Curve.gauss_log_sub_teichmuller_le (ρ := ℓ * u - u / 2) e.le (half_pos p) (by linarith) (by linarith)
  have B := gauss_fn_sub r x {0} (C := pw (ℓ * u + u / 2)) fun i m => by
    have two : (2 : ℝ) ≤ ℓ := mod_cast ell_prime.two_le
    rw [e, negPower_rpow, ← pw_add, negPower_le_negPower]
    obtain rfl | k | k : i = 1 ∨ 2 ≤ i ∨ i < 0 := by grind
    · simp [mul_right_comm _ u]; linarith
    · rify at k; nlinarith [show 0 < ℓ * u * (ℓ : ℝ) ^ (-i) by positivity]
    obtain ⟨j, rfl⟩ := Int.exists_eq_neg_ofNat k.le
    have a : (j + 1 : ℝ) ≤ ℓ ^ j := mod_cast Nat.lt_pow_self ell_prime.one_lt
    have b : (1 : ℝ) ≤ j := mod_cast (by omega)
    grw [neg_neg, zpow_natCast, ← a]; push_cast; nlinarith
  rw [e, negPower_rpow, ← pw_add, show ℓ * u * (2 * ℓ : ℝ)⁻¹ + ℓ * u = ℓ * u + u / 2 by field_simp; ring]
  refine (c.le_iff (c.sub (.teich (C := ‖x‖₊) (by simp)) (.teich (by simp))) (by rw [e, ← pw_add, negPower_le_negPower]; nlinarith)).1 ?_
  simpa [Curve.fn_eq] using Valuation.map_sub_le _ A B

theorem Bounded.leading_coord {Y : Set (Pt n)} (h : Bounded Y) (y) : Leading Y fun z => untilt (z.base - y).coord := by
  obtain ⟨r, l, b⟩ := (h.family_base.add (.const (-y))).1
  have p : 0 < (2 * ℓ : ℝ)⁻¹ := by have := ell_gt_zero; positivity
  refine (h.leading_tilt y).near (max_lt (powNeg_lt_one_iff.2 one_pos) (NNReal.rpow_lt_one (Real.toNNReal_lt_one.2 l) p)) fun z m => (Roots.coord_sub_tilt _).trans ?_
  rw [nnnorm_untilt, Roots.nnnorm_coord]; gcongr; exact sub_eq_add_neg z.base y ▸ (b z m).trans r.le_coe_toNNReal

theorem Shtuka.form_first (z : Pt n) (a : Fin n → Curve) :
    ‖z.form 0 a - ∑ j, (a j).theta * toC (z.period j)‖₊ ≤ pw 1 * ‖∑ j, (a j).theta * toC (z.period j)‖₊ := by
  rw [← nnnorm_neg]
  simpa [form, side, vector, Roots.sharp, Roots.leg_unity_eq, dotProduct, Function.surjInv_eq] using Roots.leg_sub_lead (a ⬝ᵥ z.vector 0) Roots.unity_ne

namespace Vertex
variable (v : Vertex m) {z : Pt (m + 1)} {Y : Set (Pt (m + 1))}

@[simp] theorem form_sl_smul (γ : SL(m + 1, ℚ_[ℓ])) (k i) : v.form k i (γ • z) = v.form k i z := by simp [form]
@[simp] theorem coord_sl_smul (γ : SL(m + 1, ℚ_[ℓ])) (j) : v.coord j (γ • z) = v.coord j z := by obtain _ | ⟨k, i⟩ := j <;> simp [coord]
@[simp] theorem sl_smul_mem_piece (γ : SL(m + 1, ℚ_[ℓ])) (F μ) : γ • z ∈ v.piece F μ ↔ z ∈ v.piece F μ := by simp [piece]

theorem form_near (k i) : ‖v.form k i z - z.form k (algebraMap ℚ_[ℓ] _ ∘ v.basis k i) / toC (scalar (v.height k i))‖₊ ≤ pw 1 * ‖v.form k i z‖₊ := by
  rw [form, ← sub_div, nnnorm_div, nnnorm_div, ← mul_div_assoc, ← nnnorm_neg]; gcongr
  fin_cases k; exacts [by simpa [Algebra.smul_def] using z.form_first (algebraMap ℚ_[ℓ] _ ∘ v.basis 0 i),
    by simp [Shtuka.form, Shtuka.side, Shtuka.vector, dotProduct, Algebra.smul_def]]

theorem nnnorm_form (o : log z.base ≠ 0) (k i) : ‖v.form k i z‖₊ = z.wall k (v.basis k i) / pw (v.height k i) := by
  rw [form, nnnorm_div, nnnorm_toC, nnnorm_scalar, Shtuka.wall]; congr 1; split; exacts [nnnorm_toC _, by simp [(z.isDual_kernel o).second]]

theorem leading_coord (h : Affinoid Y) (p : ∀ k, Above Y (·.wall k (v.basis k 0))) : ∀ᶠ U in patches Y, ∀ j, Leading U (v.coord j) := by
  rw [eventually_all]; rintro (_ | ⟨k, i⟩)
  · exact h.patch.mono fun U h => ((h.1.1.leading_coord v.centre).mul (.const (toC (scalar v.depth))⁻¹)).congr fun _ _ => (div_eq_mul_inv ..).symm
  filter_upwards [h.patch, h.leading_ratio (algebraMap ℚ_[ℓ] _ ∘ v.basis k i.succ) ((p k).mono fun z m => (z.wall_eq (h.1.log_ne m) ..).le)] with U ⟨_, l⟩ L
  refine (L.mul (.const (toC (scalar (v.height k 0)) / toC (scalar (v.height k i.succ))))).near (powNeg_lt_one_iff.2 one_pos) fun z m => ?_
  have o : v.form k 0 z ≠ 0 := by rw [← nnnorm_pos, v.nnnorm_form (h.1.log_ne (l m))]; exact div_pos ((p k).pos (l m)) (negPower_pos _)
  convert nn_div_sub_le o (powNeg_lt_one_iff.2 one_pos) ((v.form_near (z := z) k i.succ).trans (by simp [mul_assoc, o])) (v.form_near k 0) le_rfl using 2
  all_goals simp only [coord, Pi.mul_apply, div_eq_mul_inv, mul_inv, inv_inv]
  ring
end Vertex

end SteinbergForms.Leaf
