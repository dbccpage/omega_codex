import Gln.GaussianModel.MaassForms.Variety.Defs

namespace Maass.Cut
open Filter Topology Finset Real
open scoped Nat

section
variable {I : Type*} {l : Filter I} {ε : I → ℝ} {j : I → ℕ} {τ : ℝ} (e : Tendsto ε l (𝓝 0)) (t : Tendsto (fun n => j n * ε n) l (𝓝 τ))
include e t

theorem tendsto_sub (r : ℕ) : Tendsto (fun n => (j n - r : ℕ) * ε n) l (𝓝 τ) := by
  have : Tendsto (fun n => (min (j n) r : ℕ) * ε n) l (𝓝 0) := bdd_le_mul_tendsto_zero (b := 0) (B := (r : ℝ)) (by simp) (by simp) e
  convert t.sub this using 2
  · rw [← sub_mul, ← Nat.cast_sub (by simp), tsub_min]
  · simp

theorem tendsto_choose (r : ℕ) : Tendsto (fun n => (j n).choose r * ε n ^ r) l (𝓝 (τ ^ r / r !)) := by
  induction r with
  | zero => simpa using tendsto_const_nhds
  | succ r h =>
    convert (h.mul (tendsto_sub e t r)).div_const (r + 1) using 2 with n
    · have := congrArg (Nat.cast (R := ℝ)) ((j n).choose_succ_right_eq r)
      push_cast at this
      rw [eq_div_iff (by positivity)]
      linear_combination ε n ^ (r + 1) * this
    · push_cast [Nat.factorial_succ]; field_simp; ring

theorem tendsto_pow : Tendsto (fun n => (1 + ε n) ^ j n) l (𝓝 (exp τ)) := by
  have o : Tendsto (1 + ε ·) l (𝓝 1) := by simpa using e.const_add 1
  have := (t.mul ((continuousAt_dslope_same.2 (differentiableAt_log one_ne_zero)).tendsto.comp o)).rexp
  simp only [dslope_same, deriv_log, inv_one, mul_one] at this
  refine this.congr' ((o.eventually_const_lt one_pos).mono fun n p => ?_)
  have := sub_smul_dslope log 1 (1 + ε n)
  simp only [add_sub_cancel_left, smul_eq_mul, log_one, sub_zero] at this
  simp [mul_assoc, this, exp_nat_mul, exp_log p]

theorem tendsto_pow_neg : Tendsto (fun n => (1 - ε n) ^ j n) l (𝓝 (exp (-τ))) :=
  tendsto_pow (ε := (-ε ·)) (by simpa using e.neg) (by simpa using t.neg)

end

variable {τ y θ : ℝ}

theorem hasSum_exp (τ : ℝ) : HasSum (fun r : ℕ => τ ^ r / r !) (exp τ) := exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp τ

theorem hasSum_falling (τ : ℝ) (m : ℕ) : HasSum (fun r : ℕ => τ ^ r / r ! * ∏ i ∈ range m, (r - i : ℝ)) (τ ^ m * exp τ) := by
  induction m with
  | zero => simpa using hasSum_exp τ
  | succ m h =>
    rw [← hasSum_nat_add_iff' 1]
    convert h.mul_left τ using 2 with r
    · simp [prod_range_succ', Nat.factorial_succ]; field_simp; ring
    · simp [prod_range_succ']; ring

theorem hasSum_poly (τ a b c d : ℝ) : HasSum (fun r : ℕ => τ ^ r / r ! * (a + b * (r - τ) + c * (r - τ) ^ 2 + d * (r - τ) ^ 4))
    ((a + c * τ + d * (3 * τ ^ 2 + τ)) * exp τ) := by
  have h (m c) := (hasSum_falling τ m).mul_left c
  convert ((((h 0 (a - b * τ + c * τ ^ 2 + d * τ ^ 4)).add (h 1 (b + c * (1 - 2 * τ) + d * (1 - 4 * τ + 6 * τ ^ 2 - 4 * τ ^ 3)))).add
    (h 2 (c + d * (7 - 12 * τ + 6 * τ ^ 2)))).add (h 3 (d * (6 - 4 * τ)))).add (h 4 d) using 1
  · ext r; simp only [prod_range_succ, prod_range_zero]; push_cast; ring
  · ring

theorem tendsto_tail (t : 0 ≤ τ) (l : 1 ≤ y) : Tendsto (fun m => y ^ m * (exp τ - ∑ r ∈ range m, τ ^ r / r !)) atTop (𝓝 0) := by
  have h (τ m) := (hasSum_nat_add_iff' m).2 (hasSum_exp τ)
  refine squeeze_zero (fun m => ((h τ m).mul_left _).nonneg fun _ => by positivity)
    (fun m => hasSum_le (fun r => ?_) ((h τ m).mul_left _) (h (y * τ) m)) (by simpa using (hasSum_exp (y * τ)).tendsto_sum_nat.const_sub (exp (y * τ)))
  rw [mul_pow, mul_div_assoc]
  gcongr; simp

theorem exists_lower (t : 0 ≤ τ) (y0 : 0 ≤ y) (l : τ * y ^ 2 ≤ 1 / 16) : ∃ (g : ℕ → ℝ) (G : ℝ), HasSum (fun r => τ ^ r / r ! * g r) G ∧ exp τ / 54 ≤ G ∧
    ∀ r : ℕ, g r ≤ if r ≤ τ then exp ((r - τ) * y) else 0 := by
  have e := exp_one_lt_three.le
  have third {x : ℝ} (h : -1 ≤ x) : 1 / 3 ≤ exp x := by grw [← h, exp_neg, one_div]; gcongr
  obtain o | o := le_total τ 1
  · refine ⟨fun r => if r = 0 then 1 / 3 else 0, _, hasSum_single 0 (by simp +contextual), by grw [exp_le_exp.2 o, e]; norm_num, fun r => ?_⟩
    obtain rfl | n := eq_or_ne r 0
    · simpa [t] using third (x := -(τ * y)) (by nlinarith [mul_nonneg t (sq_nonneg (y - 1))])
    · simp only [n, ite_false]; positivity
  have p : 0 < τ := by linarith
  refine ⟨_, _, hasSum_poly τ 0 (-16 * τ * √τ / (432 * τ ^ 2)) (12 * τ / (432 * τ ^ 2)) (-1 / (432 * τ ^ 2)), by field_simp; linarith, fun r => ?_⟩
  obtain ⟨s, s0, rfl⟩ : ∃ s > 0, s ^ 2 = τ := ⟨_, sqrt_pos.2 p, sq_sqrt t⟩
  simp only [← sub_nonpos (a := (r : ℝ)), sqrt_sq s0.le]
  generalize r - s ^ 2 = z
  refine le_of_eq_of_le (b := -z * (z + 4 * s) * (z - 2 * s) ^ 2 / (432 * s ^ 4)) (by field_simp; ring) ?_
  by_cases h : -z * (z + 4 * s) ≤ 0
  · exact (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)) (by positivity)).trans (by positivity)
  have a : z ≤ 0 := by nlinarith
  have b : -4 * s ≤ z := by nlinarith
  have c : s * y ≤ 1 / 4 := by nlinarith [sq_nonneg (s * y - 1 / 4)]
  rw [ite_eq_left a]
  calc _ ≤ 4 * s ^ 2 * (36 * s ^ 2) / (432 * s ^ 4) := by gcongr ?_ * ?_ / _ <;> nlinarith [sq_nonneg (z + 2 * s)]
    _ = 1 / 3 := by field_simp; norm_num
    _ ≤ _ := third (by nlinarith)

theorem exists_weights (t : 0 ≤ τ) (y0 : 0 ≤ y) (l : 200 * (τ * y ^ 2 * exp y) < θ) (o : θ ≤ 1) : ∃ (f : ℕ → ℝ) (S : ℝ),
    HasSum (fun r => τ ^ r / r ! * f r) S ∧ S < exp τ ∧ ∀ r : ℕ, (if r ≤ τ then 1 - θ else 1) * exp ((r - τ) * y) ≤ f r := by
  have q : 0 ≤ τ * y ^ 2 * exp y := by positivity
  have p : 0 ≤ θ := by linarith
  obtain ⟨g, G, h, lo, le⟩ := exists_lower t y0 (by linarith [le_mul_of_one_le_right (by positivity : 0 ≤ τ * y ^ 2) (one_le_exp y0)])
  refine ⟨fun r => exp ((r - τ) * y) - θ * g r, exp (-(τ * y)) * exp (τ * exp y) - θ * G, ?_, ?_, fun r => ?_⟩
  · convert ((hasSum_exp (τ * exp y)).mul_left _).sub (h.mul_left θ) using 2 with r
    dsimp only
    rw [sub_mul, sub_eq_add_neg (_ * y), exp_add, exp_nat_mul]; ring
  · have a := mul_le_mul_of_nonneg_right (add_one_le_exp (-y)) (exp_nonneg y)
    rw [← exp_add, neg_add_cancel, exp_zero] at a
    have b : -(τ * y) + τ * exp y ≤ τ * y ^ 2 * exp y + τ := by linear_combination τ * (1 + y) * a
    generalize τ * y ^ 2 * exp y = x at *
    have c := (abs_le.1 (abs_exp_sub_one_le (x := x) (abs_le.2 ⟨by linarith, by linarith⟩))).2
    rw [abs_of_nonneg q] at c
    grw [← exp_add, b, exp_add, ← lo]
    nlinarith [exp_pos τ]
  · have := mul_le_mul_of_nonneg_left (le r) p
    split_ifs at this ⊢ <;> linarith

end Maass.Cut
