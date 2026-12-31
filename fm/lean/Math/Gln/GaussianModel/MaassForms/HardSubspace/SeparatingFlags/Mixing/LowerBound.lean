import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Mixing.GaussianToSigns
import Mathlib.InformationTheory.Hamming

noncomputable section
namespace Maass.HardSubspace₂.SeparatingFlags₂.Mixing
open GaussianFoundations Finset Function MeasureTheory ProbabilityTheory Real
open Permutations (gauss meanPos)
variable {L : Lin} [Ranked L] {α ι κ : Type} [Fintype α] [Fintype ι] [Fintype κ] {θ : ℝ}

theorem integral_bump_le (p : 0 < θ) (u : ℝ) : ∫ t, exp (1 - ((t - u) / θ) ^ 2) ∂gaussianReal 0 1 ≤ 3 * θ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg (gaussianPDFReal_nonneg ..) (exp_pos _).le)
    (((integrable_exp_neg_mul_sq (b := (θ ^ 2)⁻¹) (by positivity)).comp_sub_right u).const_mul ((√π)⁻¹ * 1 * 3)) (ae_of_all _ fun t => ?_)).trans_eq ?_
  · simp only [gaussianPDFReal, sub_eq_add_neg (1 : ℝ), exp_add, ← mul_assoc]; gcongr
    exacts [by simp; linarith [pi_pos], by simp [neg_div]; positivity, exp_one_lt_three.le, le_of_eq (by ring)]
  · rw [integral_const_mul, integral_sub_right_eq_self fun t => exp (-(θ ^ 2)⁻¹ * t ^ 2), integral_gaussian]; simp [sq_nonneg, p.le]; field_simp

def close (θ : ℝ) (s : Finset κ) (i j : ι) (y : ι × κ → ℝ) : ℝ := ∏ k ∈ s, exp (1 - ((y (i, k) - y (j, k)) / θ) ^ 2)

theorem integrable_close (s : Finset κ) (i j : ι) : Integrable (close θ s i j) (gauss _) :=
  .of_bound (by unfold close; fun_prop) (∏ _ ∈ s, exp 1) (ae_of_all _ fun y => by simp only [close, norm_prod, norm_eq_abs, abs_exp]; gcongr; exact sub_le_self _ (sq_nonneg _))

theorem integral_close_le (p : 0 < θ) (s : Finset κ) {i j : ι} (n : i ≠ j) : ∫ y, close θ s i j y ∂gauss _ ≤ (3 * θ) ^ #s := by
  classical
  induction s using Finset.induction with
  | empty => simp [close]
  | insert k s m ih =>
    grw [integral_update (i, k) (integrable_close ..), card_insert_of_notMem m, pow_succ', ← ih, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => by unfold close; positivity) ((integrable_close ..).const_mul _) (ae_of_all _ fun y => ?_)
    have (t : ℝ) : close θ (insert k s) i j (update y (i, k) t) = exp (1 - ((t - y (j, k)) / θ) ^ 2) * close θ s i j y := by
      rw [close, prod_insert m, close]; congr! 2 with l o; exacts [by simp [n.symm], by simp [ne_of_mem_of_not_mem o m]]
    simp only [this, integral_mul_const]; gcongr; exacts [by unfold close; positivity, integral_bump_le p _]

variable (F : GaussianFoundations.Flag (L.Sub α))

theorem compare_mix {ν ν' : Type} [Fintype ν] [Fintype ν'] (A : ν → α → ℝ) (B : ν' → α → ℝ) (h : ∀ a b, ∑ k, (B k a - B k b) ^ 2 ≤ ∑ k, (A k a - A k b) ^ 2) :
    ∫ x, mix F (comb B x) ∂gauss ν' ≤ ∫ x, mix F (comb A x) ∂gauss ν :=
  Submodular.compare ⟨mix_submodular F, fun f c => mix_add_const F f (c * 1)⟩ (lipschitz_mix F) A B h

theorem mix_large {n r : ℕ} [NeZero n] [NeZero r] {σ : α → Equiv.Perm (Fin r × Bits (4 * n))} (blocks : ∀ a i, (σ a i).1 = i.1)
    (apart : Pairwise fun a b => Fintype.card (Fin r × Bits (4 * n)) < 2 * hammingDist (σ a ·) (σ b ·)) (S : Set α) :
    meanPos / 24576 * mixSet F S ≤ ∫ z, mix F (part (Fin n) σ univ z.1 z.2) ∂gauss₂ _ := by
  obtain ⟨θ, e⟩ : ∃ θ : ℝ, θ = 6144⁻¹ := ⟨_, rfl⟩
  have p : 0 < θ := by simp [e]
  have := NeZero.pos n; have := NeZero.pos r; have := Permutations.meanPos_pos
  have : 0 ≤ mixSet F S := mix_indicator F S ▸ mix_nonneg ..
  let bad (y : (Fin r × Bits (4 * n)) × Fin n → ℝ) (b) := ∑ j ∈ univ.offDiag, close θ univ (b, j.1) (b, j.2) y
  have i (b) : Integrable (bad · b) (gauss _) := integrable_finsetSum _ fun _ _ => integrable_close ..
  have nn (y b) : 0 ≤ bad y b := by simp only [bad, close]; positivity
  have rare (b) : ∫ y, bad y b ∂gauss _ ≤ 8⁻¹ := by
    grw [integral_finsetSum _ fun _ _ => integrable_close .., sum_le_sum fun j m => integral_close_le p univ (by simpa using m), sum_const, nsmul_eq_mul, card_le_univ]
    refine le_trans (le_of_eq ?_) (pow_le_of_le_one (by simp) (by norm_num) (NeZero.ne n))
    simp [pow_mul, ← mul_pow]; norm_num [e]; simp
  have good (y) (l : ∑ b, bad y b ≤ r / 4) : θ / 2 * mixSet F S * meanPos ≤ ∫ x, mix F (part (Fin n) σ univ x y) ∂gauss _ := by
    refine le_trans ?_ ((compare_mix F (fun (k : _ × Fin n) a => y (σ a k.1, k.2) / √(Fintype.card (Fin r × Bits (4 * n)) * n))
      (fun _ : Unit => (θ / 2) • S.indicator 1) fun a b => ?_).trans_eq ?_)
    · rw [← Permutations.integral_max_gauss (), ← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) (integrable_comb (lipschitz_mix F) _) (ae_of_all _ fun x => ?_)
      simp only [comb, Fintype.sum_unique, mix_smul, mix_indicator, abs_of_pos (half_pos p)]; rw [mul_comm]; gcongr; simp [le_abs_self]
    · obtain rfl | ne := eq_or_ne a b; · simp
      have k (i) : θ ^ 2 * n * ((if σ a i ≠ σ b i then 1 else 0) - bad y i.1) ≤ ∑ k, (y (σ a i, k) - y (σ b i, k)) ^ 2 := by
        split_ifs with h; swap; · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by simp [nn])).trans (by positivity)
        have u (a) : (i.1, (σ a i).2) = σ a i := by rw [← blocks a]
        have : close θ univ (i.1, (σ a i).2) (i.1, (σ b i).2) y ≤ bad y i.1 := single_le_sum (f := fun j : _ × _ => close θ univ (i.1, j.1) (i.1, j.2) y)
          (a := (_, _)) (fun _ _ => by unfold close; positivity) (by simpa [Prod.ext_iff, blocks] using h)
        rw [u, u, close, ← exp_sum] at this; by_contra! o
        have v : ∑ k, (y (σ a i, k) - y (σ b i, k)) ^ 2 ≤ θ ^ 2 * n := o.le.trans (mul_le_of_le_one_right (by positivity) (by simp [nn]))
        refine o.not_ge ((mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 ((one_le_exp ?_).trans this))).trans (by positivity))
        simpa [div_pow, ← sum_div, div_le_iff₀' (pow_pos p 2)] using v
      have k := sum_le_sum fun i (_ : i ∈ univ) => k i
      have h : (r * 2 ^ (4 * n) / 2 : ℝ) ≤ #{i | σ a i ≠ σ b i} := by
        rw [div_le_iff₀' two_pos]; norm_cast; exact le_trans (by simp) (apart ne).le
      have v : ∑ i : Fin r × Bits (4 * n), bad y i.1 = 2 ^ (4 * n) * ∑ b, bad y b := by simp [Fintype.sum_prod_type, mul_sum]
      grw [← mul_sum, sum_sub_distrib, sum_boole, ← h, v, l] at k
      simp only [← sub_div, div_pow, ← sum_div]; grw [Fintype.sum_prod_type, ← k, sq_sqrt (by positivity)]
      trans (θ / 2) ^ 2; · by_cases u : a ∈ S <;> by_cases v : b ∈ S <;> simp [u, v, sq_nonneg]
      apply le_of_eq; simp; field_simp; ring
    · congr! 3 with x; ext a; simp only [comb, Finset.sum_apply, part_apply, sum_div]; rw [Fintype.sum_prod_type]; simp only [mul_div_assoc, Fintype.card_fin]; rfl
  have j := (small_part (κ := Fin n) σ univ).integrable F
  have k := (integrable_finsetSum univ fun b _ => i b).div_const (r / 4)
  rw [integral_prod_symm _ j]
  refine le_trans ?_ (integral_mono (((integrable_const 1).sub k).const_mul (θ / 2 * mixSet F S * meanPos)) j.integral_prod_right fun y => ?_)
  · grw [integral_const_mul, integral_sub' (integrable_const 1) k, integral_div, integral_finsetSum _ fun b _ => i b, sum_le_sum fun b _ => rare b]
    apply le_of_eq; simp [e]; field_simp; ring
  obtain l | l := le_total (∑ b, bad y b) (r / 4)
  · exact (mul_le_of_le_one_right (by positivity) (sub_le_self _ (div_nonneg (sum_nonneg fun _ _ => nn ..) (by positivity)))).trans (good y l)
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 ((one_le_div (by positivity)).2 l))).trans (integral_nonneg fun _ => mix_nonneg ..)

end Maass.HardSubspace₂.SeparatingFlags₂.Mixing
