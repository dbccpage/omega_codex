import Gln.GaussianModel.SteinbergRankThree.Automorphic.Blocks.LogarithmIncrements
import Gln.GaussianModel.SteinbergRankThree.Automorphic.PrimeMeans

noncomputable section

namespace SteinbergRankThree.Analysis.Blocks

open NumberField Finset Filter Topology Automorphic Real ComplexConjugate

theorem doubling {T U : ℝ → ℝ} (m : Monotone T) (h : ∀ᶠ y in atTop, 0 ≤ U y ∧ T (2 * y) - T y ≤ U (2 * y) - U y) :
    ∃ C, ∀ᶠ y in atTop, T y ≤ U y + C := by
  obtain ⟨a, h⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop 0))
  have p := (h a le_rfl).2
  refine ⟨T (2 * a), eventually_atTop.2 ⟨a, fun y l => ?_⟩⟩
  obtain ⟨n, k⟩ := pow_unbounded_of_one_lt (y / a) one_lt_two
  rw [div_lt_iff₀ p] at k
  induction n generalizing y with
  | zero => linarith
  | succ n i =>
    rcases le_total y (2 * a) with s | s
    · linarith [m s, (h y l).1.1]
    have e := (h (y / 2) (by linarith)).1.2
    rw [mul_div_cancel₀ _ two_ne_zero] at e
    linarith [i (y / 2) (by linarith) (by rw [pow_succ] at k; linarith)]

theorem root_le {α : Fin 3 → ℂ} (h : IsUnitary α) (i) : ‖α i‖ ≤ 2 * ‖∑ i, α i‖ + 1 := by
  have z (i) : α i ≠ 0 := fun e => by simpa [prod_eq_zero (mem_univ i) e] using h.1
  have e : α i = ∑ i, α i - (∏ i, α i) * conj (∑ i, α i) * (α i)⁻¹ + (∏ i, α i) * (α i)⁻¹ ^ 2 := by
    rw [h.2]; simp only [Fin.sum_univ_three, Fin.prod_univ_three]; field_simp [z]
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals ring
  rcases le_total ‖α i‖ 1 with l | l
  · linarith [norm_nonneg (∑ i, α i)]
  have o : ‖(α i)⁻¹‖ ≤ 1 := by simpa using inv_le_one_of_one_le₀ l
  grw [e, norm_add_le, norm_sub_le, norm_mul, norm_mul, norm_mul, norm_pow, h.1, Complex.norm_conj, o]; linarith

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} {m ε : ℝ} {q : Place F → ℕ → ℂ}

theorem powers_mono : Monotone (powers F) := fun _ _ l _ m => mem_powers.2 ((mem_powers.1 m).imp_right (·.trans l))

def Slow (q : Place F → ℕ → ℂ) (m : ℝ) : Prop := ∃ h : Place F → ℝ, HasMean h m ∧ ∀ v (s : Finset ℕ), ∑ k ∈ s, k * weight q (v, k) ≤ h v / pnorm v

namespace Slow

theorem dyadic (h : Slow q m) (l : m < ε / 2) : ∀ᶠ y in atTop, ∀ θ ≥ (0 : ℝ),
    ∑ x ∈ powers F (exp (2 * y)), primePowerLog x ^ θ * weight q x - ∑ x ∈ powers F (exp y), primePowerLog x ^ θ * weight q x ≤ ε * (2 * y) ^ θ := by
  classical
  obtain ⟨h, t, le⟩ := h
  filter_upwards [(tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos)).eventually (t.eventually_le_const l), eventually_gt_atTop 0] with y t p θ z
  simp only [Function.comp, id, log_exp, smul_eq_mul] at t
  rw [inv_mul_le_iff₀ (by positivity)] at t
  have s : ∑ x ∈ powers F (exp (2 * y)) \ powers F (exp y), primePowerLog x * weight q x ≤ 2 * y * (ε / 2) := by
    refine (sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans (filter_subset ..)) fun x _ _ => mul_nonneg (primePower_freq_nonneg x) (weight_nonneg q x)).trans (.trans ?_ t)
    rw [sum_product]; refine sum_le_sum fun v _ => ?_
    grw [div_mul_comm, ← le v, sum_mul]; exact sum_le_sum fun k _ => (mul_right_comm ..).le
  rw [← sum_sdiff_eq_sub (powers_mono (by gcongr; linarith))]
  calc _ ≤ ∑ x ∈ powers F (exp (2 * y)) \ powers F (exp y), (2 * y) ^ θ / y * (primePowerLog x * weight q x) := sum_le_sum fun x n => by
        rw [Finset.mem_sdiff] at n
        have : y ≤ primePowerLog x := by
          rw [primePowerLog, ← log_pow, le_log_iff_exp_le (pow_pos (pnorm_pos _) _)]
          exact le_of_not_ge fun k => n.2 (mem_powers.2 ⟨(mem_powers.1 n.1).1, k⟩)
        have w := weight_nonneg q x; have f := primePower_freq_nonneg x
        trans (2 * y) ^ θ / y * (y * weight q x)
        · grw [primePowerLog_le_log n.1, log_exp]; exact le_of_eq (by field_simp)
        · gcongr
    _ ≤ _ := by grw [← mul_sum, s]; exact le_of_eq (by field_simp)

theorem energy_le (h : Slow q m) (p : 0 < ε) (l : m < ε / 2) : ∀ᶠ Q in atTop, energy Q q ≤ 17 * ε := by
  have a : (8 / 7 : ℝ) ≤ 2 ^ (1 / 4 : ℝ) := by rw [one_div, le_rpow_inv_iff_of_pos] <;> norm_num
  have b : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := rpow_le_self_of_one_le one_le_two (by norm_num)
  obtain ⟨C, k⟩ := doubling (T := fun y => ∑ x ∈ powers F (exp y), primePowerLog x ^ (1 / 4 : ℝ) * weight q x) (U := fun y => 8 * ε * y ^ (1 / 4 : ℝ))
    (fun _ _ l => sum_le_sum_of_subset_of_nonneg (powers_mono (by gcongr)) fun x _ _ => mul_nonneg (rpow_nonneg (primePower_freq_nonneg x) _) (weight_nonneg q x)) <| by
      filter_upwards [h.dyadic l, eventually_gt_atTop 0] with y h z
      refine ⟨by positivity, (h _ (by simp)).trans ?_⟩
      rw [mul_rpow zero_le_two z.le]; nlinarith [mul_pos p (rpow_pos_of_pos z (1 / 4))]
  filter_upwards [(tendsto_log_atTop.const_mul_atTop two_pos).eventually k, eventually_gt_atTop 1,
    (((tendsto_rpow_atTop (y := 1 / 4) (by simp)).comp tendsto_log_atTop).const_mul_atTop p).eventually_ge_atTop C] with Q k o c
  have L := log_pos o
  rw [mul_rpow zero_le_two L.le, two_mul, exp_add, exp_log (by positivity), ← sq] at k
  simp only [energy, div_rpow (primePower_freq_nonneg _) L.le, div_mul_eq_mul_div, ← sum_div]
  grw [div_le_iff₀ (by positivity), k, b, c, Function.comp]; linarith

theorem total (h : Slow q m) : ∃ C, ∀ᶠ Q in atTop, ∑ x ∈ powers F (Q ^ 2), weight q x ≤ C * log (log Q) := by
  have t := log_pos one_lt_two
  obtain ⟨C, k⟩ := doubling (T := fun y => ∑ x ∈ powers F (exp (2 * y)), weight q x) (U := fun y => (2 * |m| + 1) / log 2 * log y)
    (fun _ _ l => sum_le_sum_of_subset_of_nonneg (powers_mono (by gcongr)) fun x _ _ => weight_nonneg q x) <| by
      filter_upwards [(tendsto_id.const_mul_atTop two_pos).eventually (h.dyadic (ε := 2 * |m| + 1) (by grind)), eventually_gt_atTop 1] with y h o
      have := log_pos o
      rw [← mul_sub, log_mul two_ne_zero (by positivity), add_sub_cancel_right, div_mul_cancel₀ _ t.ne']
      exact ⟨by positivity, by simpa using h 0 le_rfl⟩
  refine ⟨(2 * |m| + 1) / log 2 + 1, ?_⟩
  filter_upwards [tendsto_log_atTop.eventually (k.and (tendsto_log_atTop.eventually_ge_atTop C)), eventually_gt_atTop 0] with Q ⟨k, c⟩ p
  rw [two_mul, exp_add, exp_log p, ← sq] at k; linarith

end Slow

theorem sum_weight_le {v : Place F} {r : ℝ} (h : ∀ k, ‖q v k‖ ≤ 6 * r ^ k) (l : r ^ 2 / pnorm v < 1) (s : Finset ℕ) :
    ∑ k ∈ s, k * weight q (v, k) ≤ (‖q v 1‖ ^ 2 + 36 * r ^ 2 * (r ^ 2 / pnorm v / (1 - r ^ 2 / pnorm v))) / pnorm v := by
  have g := (hasSum_geometric_of_lt_one (by positivity) l).mul_left (36 * (r ^ 2 / pnorm v) ^ 2)
  obtain ⟨n, u⟩ := s.exists_nat_subset_range
  grw [sum_le_sum_of_subset_of_nonneg (u.trans (range_mono (n.le_add_right 2))) fun k _ _ => mul_nonneg k.cast_nonneg (weight_nonneg ..),
    sum_range_succ', sum_range_succ', (sum_le_sum fun k _ => ?_).trans (sum_le_hasSum (range n) (fun _ _ => by positivity) g)]
  · simp [weight]; exact le_of_eq (by ring)
  calc _ = ‖q v (k + 2)‖ ^ 2 / pnorm v ^ (k + 2) / (k + 2 : ℕ) := by simp only [weight, norm_div, Complex.norm_natCast]; field_simp
    _ ≤ _ := by grw [div_le_self (by positivity) (by norm_cast; omega), h]; exact le_of_eq (by ring)

variable {A A' : Series S}

theorem norm_sums {v r} (h : ∀ i, ‖A.α v i‖ ≤ r) (k) : ‖sums A v k‖ ≤ 3 * r ^ k :=
  (norm_sum_le_of_le (n := fun _ => r ^ k) _ fun i _ => by grw [norm_pow, h]).trans (by simp)

@[simp] theorem sums_one (v) : sums A v 1 = A.trace v := by simp [sums, Series.trace]

theorem root_le_one (c : A.IsCover) (v i) : ‖A.α v i‖ ≤ 1 := by
  by_cases m : v ∈ S; exacts [by simp [A.zero v m], (c.tempered v m i).le]

theorem norm_sums_cover (c : A.IsCover) (v k) : ‖sums A v k‖ ≤ 3 := by simpa using norm_sums (root_le_one c v) k

theorem slow_cover (c : A.IsCover) : Slow (sums A) 45 := ⟨_, hasMean_const _, fun v s => by
  have l : (1 ^ 2 / pnorm v : ℝ) ≤ 1 / 2 := by grw [← two_le_pnorm]; simp
  refine (sum_weight_le (r := 1) (fun k => by grw [norm_sums_cover c]; norm_num) (by linarith) s).trans ?_
  gcongr
  calc _ ≤ (3 ^ 2 + 36 * 1 ^ 2 * (1 / 2 / (1 - 1 / 2)) : ℝ) := by gcongr ?_ ^ 2 + _ * (?_ / (1 - ?_)); exact norm_sums_cover c ..
    _ = _ := by norm_num⟩

theorem tendsto_div_pnorm {g : Place F → ℝ} (h : HasMean g 0) (p : ∀ v, 0 ≤ g v) : Tendsto (fun v => g v / pnorm v) cofinite (𝓝 0) :=
  squeeze_zero (fun v => div_nonneg (p v) (by simp)) (fun v => by
    simp only [Function.comp, smul_eq_mul]
    rw [le_inv_mul_iff₀ (log_pos (by linarith [two_le_pnorm v]))]
    exact le_trans (le_of_eq (by ring)) (single_le_sum (fun v _ => mul_nonneg (weight_pos v).le (p v)) (mem_primes.2 le_rfl))) (h.comp tendsto_pnorm)

variable [HasRankin F]

theorem slow_sub (c : A'.IsCover) (n : A.Near A') : Slow (sums A - sums A') 0 := by
  choose j big using fun v => Finite.exists_max (‖A.α v ·‖)
  let r (v) := max 1 ‖A.α v (j v)‖
  have o (v) : 1 ≤ r v := le_max_left ..
  have le (v) : r v ^ 2 ≤ 8 * ‖A.trace v - A'.trace v‖ ^ 2 + 98 := by
    have : r v ≤ 2 * ‖A.trace v‖ + 1 := max_le (by simp) <| by
      by_cases m : v ∈ S; exacts [by simp [A.zero v m]; positivity, root_le (A.unitary v m) _]
    grw [this, norm_le_insert' _ (A'.trace v), ← sums_one (A := A'), norm_sums_cover c]
    nlinarith [sq_nonneg (2 * ‖A.trace v - sums A' v 1‖ - 7)]
  have t : Tendsto (fun v => r v ^ 2 / pnorm v) cofinite (𝓝 0) := squeeze_zero (fun _ => by positivity) (fun v => by grw [le, add_div, mul_div_assoc]) <| by
    simpa using ((tendsto_div_pnorm n (by simp)).const_mul 8).add (tendsto_pnorm.const_div_atTop 98)
  refine ⟨_, ?_, fun v => sum_weight_le (r := r v) (fun k => ?_) ((div_lt_one (pnorm_pos v)).2 ?_)⟩
  · simp only [Pi.sub_apply, sums_one]
    refine (HasMean.add n (hasMean_zero_of_le fun ε p => ⟨_, _, ((HasMean.const_mul n 8).add (hasMean_const 98)).const_mul (36 * (ε / 3600)), by linarith, ?_⟩)).of_eq
      (fun _ => rfl) (add_zero _)
    filter_upwards [(t.div (t.const_sub 1) (by simp)).norm.eventually_le_const (u := ε / 3600) (by simpa)] with v l
    rw [Pi.div_apply] at l
    grw [norm_mul, l, norm_of_nonneg (by positivity), le]; linarith
  · grw [Pi.sub_apply, Pi.sub_apply, norm_sub_le, norm_sums (r := r v) fun i => (big v i).trans (le_max_right ..),
      norm_sums fun i => (root_le_one c v i).trans (o v)]
    linarith
  · rcases max_choice 1 ‖A.α v (j v)‖ with e | e <;> simp only [r, e]
    exacts [by linarith [two_le_pnorm v], HasRankin.generic v _ c n]

theorem slow_near (c : A'.IsCover) (n : A.Near A') : Slow (sums A) (2 * (0 + 45)) := by
  obtain ⟨g, a, b⟩ := slow_sub c n
  obtain ⟨h, c, d⟩ := slow_cover c
  refine ⟨_, (a.add c).const_mul 2, fun v s => ?_⟩
  grw [mul_div_assoc, add_div, ← b v s, ← d v s, ← sum_add_distrib, mul_sum]; refine sum_le_sum fun k _ => ?_
  rw [← mul_add, mul_left_comm]; gcongr
  simp only [weight, ← add_div, ← mul_div_assoc, Pi.sub_apply, sub_div]; gcongr
  grw [← add_sq_le, ← norm_le_norm_sub_add]

end SteinbergRankThree.Analysis.Blocks
