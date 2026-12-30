import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.FunctionalEquations
import Gln.GaussianModel.SteinbergRankThree.Automorphic.EntireLFunction
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Moments

noncomputable section

namespace SteinbergRankThree.Analysis.Standard.Twists

open NumberField GaussianFoundations.Ideles Filter Topology Finset
open Complex (I)

variable [Datum] {S : Finset (Place E)} {α : Place E → Fin 3 → ℂ} (T : Twists S α) {s : ℂ}

variable (S α) in
def Small : Prop := ∀ v ∉ S, ∀ i, ‖α v i‖ ≤ (pnorm v : ℝ) ^ 3

open Classical in
variable (S α) in
def cut (v : Place E) : Fin 3 → ℂ := if v ∈ S then 0 else α v

theorem Small.cut (h : Small S α) (v i) : ‖cut S α v i‖ ≤ (pnorm v : ℝ) ^ 3 := by
  unfold Twists.cut; split_ifs with m
  exacts [by simp, h v m i]

theorem norm_value (χ v) : ‖value χ v‖ ≤ 1 := by unfold value; split <;> simp

theorem norm_variable (χ v) (l : 6 ≤ s.re) : (pnorm v : ℝ) ^ 3 * ‖value χ v * (pnorm v : ℂ) ^ (-s)‖ ≤ ((pnorm v : ℝ) ^ 3)⁻¹ := by
  have p := pnorm_pos v
  grw [norm_mul, norm_value, Complex.norm_natCast_cpow_of_pos (mod_cast p),
    Real.rpow_le_rpow_of_exponent_le (one_lt_pnorm' v).le (show (-s).re ≤ -6 by simpa), Real.rpow_neg p.le, Real.rpow_ofNat]
  apply le_of_eq; field_simp

theorem cube_le (v : Place E) : ((pnorm v : ℝ) ^ 3)⁻¹ ≤ 1 / 8 := by
  grw [← show (2 : ℝ) ≤ pnorm v from mod_cast one_lt_pnorm v]; norm_num

theorem summable_cube : Summable fun v : Place E => ((pnorm v : ℝ) ^ 3)⁻¹ := by simpa using Automorphic.summable_pnorm (F := E) (σ := 3) (by norm_num)

theorem hasProd_cut (χ) (l : 5 < s.re) : HasProd (fun v => ∏ i, (1 - cut S α v i * (value χ v * (pnorm v : ℂ) ^ (-s)))⁻¹) (T.L χ s) :=
  (hasProd_subtype_iff_of_mulSupport_subset (s := {v | v ∉ S}) fun v n m => n (by simp [cut, m])).1
    ((T.hasProd χ l).congr_fun fun v => by simp [cut, v.2, mul_assoc])

theorem right (h : Small S α) : ∃ C, ∀ χ s, 6 ≤ s.re → ‖T.L χ s‖ ∈ Set.Icc (Real.exp (-C)) (Real.exp C) := by
  have mul {ι : Type} (P : Finset ι) {f : ι → ℂ} {c : ι → ℝ} (k : ∀ i, ‖f i‖ ∈ Set.Icc (Real.exp (-c i)) (Real.exp (c i))) :
      ‖∏ i ∈ P, f i‖ ∈ Set.Icc (Real.exp (-∑ i ∈ P, c i)) (Real.exp (∑ i ∈ P, c i)) := by
    simp only [← sum_neg_distrib, Real.exp_sum, norm_prod]
    constructor <;> gcongr with i
    exacts [(k i).1, (k i).2]
  have one {z : ℂ} {x} (l : ‖z‖ ≤ x) (u : x ≤ 1 / 8) : ‖(1 - z)⁻¹‖ ∈ Set.Icc (Real.exp (-(2 * x))) (Real.exp (2 * x)) := by
    have a := norm_sub_le 1 z; have b := norm_sub_norm_le 1 z; have := norm_nonneg z; have := Real.add_one_le_exp (2 * x)
    rw [norm_one] at a b
    have p : 0 < ‖1 - z‖ := by linarith
    rw [norm_inv, Real.exp_neg]
    exact ⟨inv_anti₀ p (by linarith), (inv_le_iff_one_le_mul₀ p).2 (by nlinarith)⟩
  refine ⟨∑' v : Place E, ∑ _ : Fin 3, 2 * ((pnorm v : ℝ) ^ 3)⁻¹, fun χ s l =>
    isClosed_Icc.mem_of_tendsto (Tendsto.norm (T.hasProd_cut χ (by linarith))) (.of_forall fun P => ?_)⟩
  have := (summable_sum fun (_ : Fin 3) (_ : _ ∈ univ) => summable_cube.mul_left 2).sum_le_tsum P fun _ _ => by positivity
  refine Set.Icc_subset_Icc (Real.exp_le_exp.2 (neg_le_neg this)) (Real.exp_le_exp.2 this) (mul P fun v => mul _ fun i => one ?_ (cube_le v))
  grw [norm_mul, h.cut, norm_variable χ v l]

theorem hasSum (h : Small S α) {ψ : Hecke E} {χ} (e : ∀ v, value χ v = ψ.χ v.asIdeal) (l : 6 ≤ s.re) :
    HasSum (fun 𝔫 => euler (fun v => sym₃ (cut S α v)) 𝔫 * ψ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ s) (T.L χ s) := by
  have n : s ≠ 0 := Complex.ne_zero_of_one_lt_re (by linarith)
  have o (v) : sym₃ (cut S α v) 0 = 1 := by simp [sym₃]
  have b (v k) : ‖sym₃ (cut S α v) k‖ ≤ (4 * (pnorm v : ℝ) ^ 3) ^ k := by
    have t : (k + 1 : ℝ) ≤ 2 ^ k := mod_cast Nat.lt_two_pow_self
    refine (norm_sum_le_of_le _ (n := fun _ => 2 ^ k * ((pnorm v : ℝ) ^ 3) ^ k) fun j m => ?_).trans ?_
    · have m := mem_range_succ_iff.1 m
      grw [norm_mul, norm_pow, h.cut, Automorphic.norm_sym_le (h.cut v 0) (h.cut v 1), mul_assoc, pow_mul_pow_sub _ m, ← t]; gcongr
    · grw [sum_const, card_range, nsmul_eq_mul, Nat.cast_succ, t, ← mul_assoc, ← mul_pow, ← mul_pow]; norm_num
  have a := Automorphic.summable_euler (s := s) (c := fun v k => sym₃ (cut S α v) k * ψ.χ v.asIdeal ^ k) (by simp [o]) <|
    ((summable_cube.mul_left 4).mul_of_nonneg summable_geometric_two (fun _ => by positivity) fun _ => by positivity).of_norm_bounded fun ⟨v, k⟩ => by
      grw [mul_assoc, ← mul_pow, norm_mul, b, norm_pow, ← mul_pow, ← e, mul_assoc 4, norm_variable χ _ l, pow_succ']
      gcongr; linarith [cube_le v]
  have p := Automorphic.hasProd_euler (by simp [o]) n a
  rw [(T.hasProd_cut χ (by linarith)).unique (p.congr_fun fun v => ?_)]
  · refine a.hasSum.congr_fun fun 𝔫 => ?_
    obtain rfl | z := eq_or_ne 𝔫 ⊥
    exacts [by simp [n], by rw [Automorphic.euler_twist o _ z]]
  · simp only [mul_assoc, ← mul_pow, ← e]
    exact (Finish.hasSum_sym₃ fun i => by grw [norm_mul, h.cut, norm_variable χ v l, cube_le]; norm_num).tsum_eq.symm

theorem strip {χ B} {n : ℕ} (h : ∀ s : ℂ, s.re = -5 ∨ s.re = 6 → ‖T.L χ s‖ ≤ B * (2 + |s.im|) ^ n) (p : 0 ≤ B) (a : -5 ≤ s.re) (b : s.re ≤ 6) :
    ‖T.L χ s‖ ≤ 2 * B * (13 * (2 + |s.im|)) ^ n := by
  obtain ⟨m, d, e, C, k⟩ := T.damped χ 6 s
  have l {z : ℂ} (a : -5 ≤ z.re) : 2 + |z.im| ≤ ‖2 * (z + 7)‖ := by
    have x := (z + 7).re_le_norm; have y := (z + 7).abs_im_le_norm
    norm_num at x y ⊢; linarith
  have o {z : ℂ} (a : -5 ≤ z.re) : 1 ≤ ‖(2 * (z + 7)) ^ n‖ := by rw [norm_pow]; exact one_le_pow₀ (by linarith [l a, abs_nonneg z.im])
  have edge (z : ℂ) (c : z.re = -5 ∨ z.re = 6) : ‖m z * T.L χ z / (2 * (z + 7)) ^ n‖ ≤ 2 * B := by
    have a : -5 ≤ z.re := by grind
    grw [norm_div, div_le_iff₀ (one_pos.trans_le (o a)), norm_mul, (k z (by grind)).1, h z c, norm_pow, ← l a, mul_assoc]
  have := PhragmenLindelof.vertical_strip (f := fun z => m z * T.L χ z / (2 * (z + 7)) ^ n) (DifferentiableOn.diffContOnCl <|
    (d.mul (T.entire χ)).differentiableOn.div (by fun_prop) fun z c => norm_pos_iff.1 (one_pos.trans_le (o (by
      rw [Complex.closure_preimage_re, closure_Ioo (by norm_num)] at c; exact c.1))))
    ⟨0, by norm_num [Real.pi_pos], 0, .of_bound C (mem_inf_of_right fun z c => by
      simpa only [Set.mem_ofPred, zero_mul, Real.exp_zero, norm_one, mul_one, norm_div] using
        (div_le_self (norm_nonneg _) (o c.1.le)).trans (k z (abs_le.2 ⟨by linarith [c.1], c.2.le⟩)).2)⟩
    (fun z c => edge z (.inl c)) (fun z c => edge z (.inr c)) a b
  rw [e, one_mul, norm_div, div_le_iff₀ (one_pos.trans_le (o a)), norm_pow] at this
  grw [this]; gcongr
  have := (s + 7).norm_le_abs_re_add_abs_im
  norm_num at this ⊢; grind

end SteinbergRankThree.Analysis.Standard.Twists
