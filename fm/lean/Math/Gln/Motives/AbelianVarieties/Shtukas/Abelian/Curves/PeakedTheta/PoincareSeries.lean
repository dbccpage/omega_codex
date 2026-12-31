import Gln.Motives.Shtukas.AbelianVarieties.Statement.Curves

noncomputable section
namespace ShtukaTheory.Abelian.Peak
open Matrix Real Filter Topology

namespace Series
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem summable : Summable fun a : ι → ℤ => exp (-‖a‖) := by
  classical
  set c : ℝ := (Fintype.card ι + 1 : ℝ)⁻¹ with hc
  have c0 : 0 < c := by positivity
  have s : Summable fun n : ℤ => exp (‖n‖ * -c) := by
    have := summable_exp_nat_mul_iff.2 (neg_neg_of_pos c0)
    exact .of_nat_of_neg (by simpa using this) (by simpa using this)
  refine summable_of_sum_le (c := ∏ _ : ι, ∑' n : ℤ, exp (‖n‖ * -c)) (fun _ => (exp_pos _).le) fun u => ?_
  calc _ ≤ ∑ a ∈ u, ∏ i, exp (‖a i‖ * -c) := Finset.sum_le_sum fun a _ => by
        rw [← exp_sum, exp_le_exp, ← Finset.sum_mul, mul_neg, neg_le_neg_iff, hc, mul_inv_le_iff₀ (by positivity)]
        have := Pi.sum_norm_apply_le_norm a
        rw [nsmul_eq_mul] at this
        nlinarith [norm_nonneg a]
    _ ≤ ∑ a ∈ Fintype.piFinset fun i => u.image (· i), ∏ i, exp (‖a i‖ * -c) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun a h => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ h)
        fun _ _ _ => by positivity
    _ ≤ _ := by
      rw [← Finset.prod_univ_sum _ fun _ (n : ℤ) => exp (‖n‖ * -c)]
      gcongr with i
      exact s.sum_le_tsum _ fun _ _ => (exp_pos _).le

def term (z l w : E) : ℂ :=
  Complex.exp (6 * π * inner ℂ (z - l) w + (6 * π * inner ℂ z l - (3 * π * (‖z‖ ^ 2 + ‖l‖ ^ 2) : ℝ)))

theorem norm_term (z l w : E) : ‖term z l w‖ = exp (3 * π * ‖w‖ ^ 2 - 3 * π * ‖w - z + l‖ ^ 2) := by
  have a := norm_sub_sq (𝕜 := ℂ) (z - l) w
  have b := norm_sub_sq (𝕜 := ℂ) z l
  rw [term, Complex.norm_exp, sub_add, norm_sub_rev, a, b]
  congr 1
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, RCLike.re_to_complex]
  ring

theorem term_add (z l m w : E) (k : ℤ) (h : (inner ℂ l m).im = k) :
    term z l (w + m) = Complex.exp (6 * π * inner ℂ m w + 3 * π * ‖m‖ ^ 2) * term z (l + m) w := by
  rw [term, term, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-3 * k, ?_⟩
  have e := Complex.re_add_im (inner ℂ l m)
  rw [h] at e
  simp only [norm_add_sq (𝕜 := ℂ), inner_add_right, inner_sub_left, inner_add_left, RCLike.re_to_complex]
  push_cast at e ⊢
  linear_combination 6 * π * e

theorem linear_le (x : ℝ) : 3 * x - 1 ≤ 3 * π * x ^ 2 := by
  nlinarith [sq_nonneg (3 * x - 1), mul_le_mul_of_nonneg_right pi_gt_three.le (sq_nonneg x), sq_nonneg x]

variable (L : (ι → ℤ) →+ E) (hL : ∀ a, ‖a‖ ≤ ‖L a‖)
include hL

theorem exists_le (z w : E) : ∃ b, ∀ a,
    ‖term z (L a) w‖ ≤ exp (3 * π * ‖w‖ ^ 2 + 3 - ‖w - z + L b‖) * exp (-‖a - b‖) := by
  have bd : BddBelow (Set.range fun a => ‖w - z + L a‖) := ⟨0, by rintro _ ⟨a, rfl⟩; exact norm_nonneg _⟩
  obtain ⟨b, hb⟩ := exists_lt_of_ciInf_lt (lt_add_one (⨅ a, ‖w - z + L a‖))
  refine ⟨b, fun a => ?_⟩
  have h₁ := ciInf_le bd a
  have h₂ := norm_sub_le (w - z + L a) (w - z + L b)
  rw [add_sub_add_left_eq_sub, ← map_sub] at h₂
  rw [norm_term, ← exp_add, exp_le_exp]
  linarith [hL (a - b), linear_le ‖w - z + L a‖]

theorem summable_term (z w : E) : Summable fun a => term z (L a) w := by
  obtain ⟨b, h⟩ := exists_le L hL z w
  exact .of_norm_bounded ((summable.comp_injective (sub_left_injective (b := b))).mul_left _) h

theorem differentiable (z : E) : Differentiable ℂ fun w => ∑' a, term z (L a) w := fun w => by
  set R := ‖w‖ + 1
  have hw : w ∈ Metric.ball 0 R := by simp [R]
  refine (hasFDerivAt_tsum_of_isPreconnected (f := fun a => term z (L a))
    (f' := fun a y => term z (L a) y • (6 * π : ℂ) • innerSL ℂ (z - L a))
    ((summable (ι := ι)).mul_left (6 * π * exp (3 * π * R ^ 2 + R + ‖z‖ + R + 1))) Metric.isOpen_ball
    (by let := InnerProductSpace.complexToReal (G := E); exact (convex_ball 0 R).isPreconnected)
    (fun a y _ => (((innerSL ℂ (z - L a)).hasFDerivAt.const_mul (6 * π : ℂ)).add_const _).cexp)
    (fun a y hy => ?_) hw (summable_term L hL z w) hw).differentiableAt
  rw [mem_ball_zero_iff] at hy
  have n : ‖(6 * π : ℂ)‖ = 6 * π := by simp [abs_of_pos pi_pos]
  rw [norm_smul, norm_smul, innerSL_apply_norm, n, norm_term, mul_left_comm, mul_assoc (6 * π)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)) (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp]
  have h₁ : 3 * π * ‖y‖ ^ 2 ≤ 3 * π * R ^ 2 := by gcongr
  have h₂ := norm_sub_le y (y - z + L a)
  have h₃ := norm_sub_le z (z - L a)
  rw [show y - (y - z + L a) = z - L a by abel] at h₂
  rw [sub_sub_cancel] at h₃
  linarith [hL a, linear_le ‖y - z + L a‖, norm_nonneg (y - z + L a)]

theorem upper (z w : E) : ∃ b, ‖∑' a, term z (L a) w‖ ≤
    exp (3 * π * ‖w‖ ^ 2 + 3 - ‖w - z + L b‖) * ∑' a : ι → ℤ, exp (-‖a‖) := by
  obtain ⟨b, h⟩ := exists_le L hL z w
  exact ⟨b, tsum_of_norm_bounded (((Equiv.subRight b).hasSum_iff.2 summable.hasSum).mul_left _) h⟩

theorem lower {K : ℝ} (hK : 1 ≤ K) (h : ∀ a, K * ‖a‖ ≤ ‖L a‖) (z : E) :
    exp (3 * π * ‖z‖ ^ 2) ≤ ‖∑' a, term z (L a) z‖ + exp (3 * π * ‖z‖ ^ 2 - K) * ∑' a : ι → ℤ, exp (-‖a‖) := by
  classical
  have e := (summable_term L hL z z).tsum_eq_add_tsum_ite 0
  have n : exp (3 * π * ‖z‖ ^ 2) = ‖term z (L 0) z‖ := by simp [norm_term]
  rw [n, eq_sub_of_add_eq e.symm]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl (tsum_of_norm_bounded (summable.hasSum.mul_left _) fun a => ?_))
  split_ifs with ha
  · rw [norm_zero]; positivity
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  have : 1 ≤ ‖a‖ := le_trans (by rw [Int.norm_eq_abs]; exact_mod_cast Int.one_le_abs hi) (norm_le_pi_norm a i)
  rw [norm_term, ← exp_add, exp_le_exp, sub_self, zero_add]
  nlinarith [linear_le ‖L a‖, h a, hL a]

end Series

open Series in
theorem poincare (g : ℕ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (period : (HomologyBasisIndex g → ℝ) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin g)) (N : ℕ)
    (A ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ), (∀ a b, (inner ℂ (period a) (period b)).im = a ⬝ᵥ intMat ℝ ψ *ᵥ b) → IsUnit A →
    (∀ a, K * ‖a‖ ≤ N * ‖period (intMat ℝ A *ᵥ a)‖) →
    ∀ z, ∃ φ, IsTheta period N 1 φ ∧ exp (3 * π * ‖z‖ ^ 2 - K) ≤ ‖φ z‖ ∧
      ∀ w, ∃ a : HomologyBasisIndex g → ℤ, ‖φ w‖ ≤ exp (3 * π * ‖w‖ ^ 2 + K - ‖w - z + period fun i => N * a i‖) := by
  set S := ∑' a : HomologyBasisIndex g → ℤ, exp (-‖a‖) with hS
  have S0 : 0 ≤ S := tsum_nonneg fun _ => (exp_pos _).le
  refine ⟨S + 3, by linarith, fun period N A ψ hψ hA h z => ?_⟩
  let L : (HomologyBasisIndex g → ℤ) →+ EuclideanSpace ℂ (Fin g) := .mk' (fun a => period fun i => N * ((A *ᵥ a) i : ℤ)) fun a b => by
    rw [← map_add]; congr 1; ext i; simp [mulVec_add, mul_add]
  have hK (a : HomologyBasisIndex g → ℤ) : (S + 3) * ‖a‖ ≤ ‖L a‖ := by
    have e : L a = (N : ℝ) • period (intMat ℝ A *ᵥ fun i => a i) := by
      rw [← map_smul]; refine congrArg period ?_; ext i; simp [mulVec, dotProduct]
    rw [e, norm_smul, Real.norm_natCast]
    exact h fun i => a i
  have hL (a : HomologyBasisIndex g → ℤ) : ‖a‖ ≤ ‖L a‖ := by nlinarith [hK a, norm_nonneg a]
  refine ⟨fun w => ∑' a, term z (L a) w, ⟨differentiable L hL z, fun a w => ?_⟩, ?_, fun w => ?_⟩
  · obtain ⟨b, rfl⟩ := mulVec_surjective_iff_isUnit.2 hA a
    change ∑' a, term z (L a) (w + L b) =
      Complex.exp ((1 : ℕ) * (6 * π * inner ℂ (L b) w + 3 * π * ‖L b‖ ^ 2)) * ∑' a, term z (L a) w
    rw [Nat.cast_one, one_mul, ← (Equiv.addRight b).tsum_eq fun a => term z (L a) w, ← tsum_mul_left]
    refine tsum_congr fun a => ?_
    rw [Equiv.coe_addRight, map_add]
    refine term_add _ _ _ _ ((fun i => N * (A *ᵥ a) i) ⬝ᵥ ψ *ᵥ fun i => N * (A *ᵥ b) i) ((hψ _ _).trans ?_)
    generalize A *ᵥ a = u; generalize A *ᵥ b = v
    simp [mulVec, dotProduct]
  · have l := lower L hL (by linarith) hK z
    have := mul_le_mul_of_nonneg_left (add_one_le_exp (S + 3)) (exp_pos (3 * π * ‖z‖ ^ 2 - (S + 3))).le
    rw [← exp_add, sub_add_cancel] at this
    rw [← hS] at l
    linarith [exp_pos (3 * π * ‖z‖ ^ 2 - (S + 3))]
  · obtain ⟨b, hb⟩ := upper L hL z w
    refine ⟨A *ᵥ b, hb.trans ((mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp S))
      (exp_pos _).le).trans_eq ?_)⟩
    rw [← exp_add]
    change _ = exp (3 * π * ‖w‖ ^ 2 + (S + 3) - ‖w - z + L b‖)
    congr 1; ring

end ShtukaTheory.Abelian.Peak
