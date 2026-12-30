import Gln.GaussianModel.TensorProducts.CuspForms.SmoothVector

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.𝔸 Grand.Limit Filter GaussianTensorProducts.Cusp.Smooth

variable {n N : ℕ} {α : GaussianFoundations.Ideles.Place ℚ → Fin n → ℂ} {F : GL (Fin n) 𝔸 → ℂ} {ι : Type} {R a : ι → ℝ} {S : ι → Set ℕ}

theorem Cusp.floor_nonneg (F : GL (Fin n) 𝔸 → ℂ) (r) : 0 ≤ Cusp.floor F r := Real.iSup_nonneg fun _ => norm_nonneg _

theorem cutoff_mem (F : GL (Fin n) 𝔸 → ℂ) (r h) : cutoff F r h ∈ Set.Icc 0 1 :=
  ⟨by unfold cutoff; positivity, div_le_one_of_le₀ (by simp [Cusp.floor_nonneg]) (norm_nonneg _)⟩

theorem cutoff_congr {h h'} (e : ‖F h‖ = ‖F h'‖) (r) : cutoff F r h = cutoff F r h' := by simp only [cutoff, e]

theorem cutoff_mul_norm (F : GL (Fin n) 𝔸 → ℂ) (r h) : cutoff F r h * ‖F h‖ = max (‖F h‖ - Cusp.floor F r) 0 :=
  div_mul_cancel_of_imp fun z => by simp [z, Cusp.floor_nonneg]

theorem norm_trunc_le (F : GL (Fin n) 𝔸 → ℂ) (r h) : ‖trunc F r h‖ ≤ ‖F h‖ := by
  grw [trunc, norm_mul, Complex.norm_of_nonneg (cutoff_mem F r h).1, (cutoff_mem F r h).2, one_mul]

theorem norm_trunc_sub (F : GL (Fin n) 𝔸 → ℂ) (r h) : ‖trunc F r h - F h‖ ≤ Cusp.floor F r := by
  rw [norm_sub_rev, trunc, ← one_sub_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_of_nonneg (sub_nonneg.2 (cutoff_mem F r h).2),
    one_sub_mul, cutoff_mul_norm]
  exact sub_le_comm.1 (le_max_left ..)

theorem trunc_lipschitz (F : GL (Fin n) 𝔸 → ℂ) (r g h) : ‖trunc F r g - trunc F r h‖ ≤ 3 * ‖F g - F h‖ := by
  have a : |cutoff F r g| ≤ 1 := (abs_of_nonneg (cutoff_mem F r g).1).trans_le (cutoff_mem F r g).2
  have b : |cutoff F r g - cutoff F r h| * ‖F h‖ ≤ ‖F g - F h‖ + 1 * ‖F g - F h‖ := calc
    _ = |(cutoff F r g * ‖F g‖ - cutoff F r h * ‖F h‖) - cutoff F r g * (‖F g‖ - ‖F h‖)| := by
      nth_rw 1 [← abs_norm (F h)]; rw [← abs_mul]; congr 1; ring
    _ ≤ _ := by grw [abs_sub, abs_mul, a, cutoff_mul_norm, cutoff_mul_norm, abs_max_sub_max_le_abs, sub_sub_sub_cancel_right, abs_norm_sub_norm_le]
  rw [show trunc F r g - trunc F r h = cutoff F r g • (F g - F h) + (cutoff F r g - cutoff F r h) • F h by simp [trunc]; ring]
  grw [norm_add_le, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, a, b]
  linarith

namespace IsVector
variable (v : IsVector N α F)
include v

theorem negligible_floor (R : ι → ℝ) : Negligible R fun i => Cusp.floor F (R i) := fun k => by
  obtain ⟨C, le⟩ := v.rapid k
  refine ⟨|C|, fun i => ?_⟩
  have := big_pos (R i)
  rw [Real.norm_of_nonneg (Cusp.floor_nonneg ..), ← le_div_iff₀' (by positivity)]
  exact Real.iSup_le (fun ⟨h, l⟩ => (le_div_iff₀' (by positivity)).2 (by grw [l, le, ← le_abs_self])) (by positivity)

theorem high_lt {r h} (ne : trunc F r h ≠ 0) : Cusp.high h < big r := not_le.1 fun l => ne <| by
  obtain ⟨C, b⟩ := v.bounded
  have : ‖F h‖ ≤ Cusp.floor F r := le_ciSup (f := fun h : {h : GL (Fin n) 𝔸 // big r ≤ Cusp.high h} => ‖F h‖) ⟨C, Set.forall_mem_range.2 (b ·)⟩ ⟨h, l⟩
  simp [trunc, cutoff, this]

theorem weights [NeZero n] {χ : ι → ℝ → ℂ} {L : ι → ℝ} (b : Bounded R fun i => Real.exp |a i|) (m : ∀ i, N ∈ S i) (l : Bounded R L)
    (lip : ∀ i s t, ‖χ i s - χ i t‖ ≤ L i * |s - t|) (short : ∀ i t, χ i t ≠ 0 → |t| ≤ 1 / 4) :
    Weights R S a fun i => cuspWeight F (χ i) (R i) (a i) := by
  obtain ⟨B, pos, small⟩ := exists_small n
  obtain ⟨D, bound⟩ := v.bounded
  obtain ⟨C, form, spot, one, large⟩ := (v.lipschitz.and <| (eventually_lipschitz ((contDiffAt_logDet (n := n)).differentiableAt (by simp))
    (eventually_true _)).and <| (eventually_gt_atTop 0).and (eventually_ge_atTop D)).exists
  have le (r h) : ‖trunc F r h‖ ≤ C := by grw [norm_trunc_le, bound, large]
  have z (i) : 0 ≤ L i := by simpa using (norm_nonneg _).trans (lip i 1 0)
  have sup (i t) : ‖χ i t‖ ≤ L i := by
    by_cases e : χ i t = 0
    · simpa [e] using z i
    have o : χ i (1 / 2) = 0 := not_not.1 (mt (short i _) (by norm_num))
    simpa only [o, sub_zero] using (lip i t (1 / 2)).trans (mul_le_of_le_one_right (z i) (by have := short i t e; grind))
  refine ⟨⟨fun i => max (max N C) (max (max (L i * C) (L i * C * (C + 3))) (Real.exp (1 / 4) * Real.exp |a i| * (B * big (R i)))), by bounded,
    fun i => ⟨N, m i, by simp, fun h γ => ?_, fun k d h => ?_, fun h => (norm_mul_le_of_le (sup ..) (le ..)).trans (by simp), fun g h ε p q e => ?_,
    fun {h} ne => ?_⟩⟩, fun ne => short _ _ (left_ne_zero_of_mul ne)⟩
  · simp [cuspWeight, trunc, cutoff, v.right, position]
  · simp [cuspWeight, trunc, cutoff, v.level k d, Cusp.Smooth.position_join]
  · replace q := q.trans (inv_anti₀ one (by simp))
    obtain ⟨x, o, -, k⟩ := spot g ε p q e
    have k : |position (Chain.join g 1 * h) - a i - (position h - a i)| ≤ C * ε := by simpa [Cusp.Smooth.position_join, o] using k
    have split (a b c d : ℂ) : a * b - c * d = (a - c) * b + c * (b - d) := by ring
    have := z i
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (b := L i * C * (C + 3)) (by simp) p)
    grw [cuspWeight, cuspWeight, split, norm_add_le, norm_mul, norm_mul, lip, k, le, sup, trunc_lipschitz, form g h ε p q e]
    exact le_of_eq (by ring)
  obtain ⟨g, k, γ, s, e⟩ := small h
  have l : Real.exp |position h| * (B * Cusp.high h) ≤ Real.exp (1 / 4) * Real.exp |a i| * (B * big (R i)) := by
    have := high_pos h
    rw [← Real.exp_add]; gcongr
    exacts [sub_le_iff_le_add.1 ((abs_sub_abs_le_abs_sub ..).trans (short _ _ (left_ne_zero_of_mul ne))), (v.high_lt (right_ne_zero_of_mul ne)).le]
  exact ⟨g, k, γ, fun a b => by simp [(s a b).1.trans l, (s a b).2.trans l, -one_div, -Matrix.coe_units_inv], e⟩

end IsVector
end GaussianTensorProducts
