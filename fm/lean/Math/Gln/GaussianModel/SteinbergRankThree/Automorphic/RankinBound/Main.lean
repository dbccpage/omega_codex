import Gln.GaussianModel.SteinbergRankThree.Automorphic.RankinBound.Concavity

noncomputable section

namespace SteinbergRankThree.Analysis.Rankin

open NumberField Filter Topology Finset Real
open Automorphic (pnorm_pos two_le_pnorm)

variable {F : Type} [Field F] [NumberField F] {S S' : Finset (Place F)} (A : Series S) {s u δ : ℝ}

def factor (s : ℝ) (v : Place F) : ℝ := ∑' k, ‖sym₃ (A.α v) k‖ ^ 2 * ((pnorm v : ℝ) ^ (1 + s))⁻¹ ^ k

def rate (s : ℝ) (v : Place F) : ℝ := log (pnorm v) * ‖A.trace v‖ ^ 2 / ((pnorm v : ℝ) ^ (1 + s) + ‖A.trace v‖ ^ 2)

theorem rate_nonneg (s v) : 0 ≤ rate A s v := by unfold rate; positivity

variable {A} in
theorem le_sum_rate {B : Series S'} (c : B.IsCover) (n : A.Near B) (w) : ∀ᶠ s in 𝓝[>] 0, ∃ P : Finset (Place F), w ∉ P ∧ 16⁻¹ ≤ s * ∑ v ∈ P, rate A s v := by
  classical
  have t := ((Tendsto.sub c.mean (Tendsto.const_mul 2 n)).comp (tendsto_exp_atTop.comp tendsto_inv_nhdsGT_zero) |>.div_const 15).sub
    ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (log (pnorm w)))
  filter_upwards [t.eventually_const_le (u := 16⁻¹) (by norm_num), self_mem_nhdsWithin] with s h (p : 0 < s)
  refine ⟨(primes F (exp s⁻¹)).erase w, by simp, h.trans ?_⟩
  simp only [Function.comp_apply, log_exp, inv_inv, smul_eq_mul, id, mul_left_comm 2 s, ← mul_sub, mul_div_assoc s]
  gcongr
  have : rate A s w ≤ log (pnorm w) := div_le_of_le_mul₀ (by positivity) (by positivity) (by gcongr; exact le_add_of_nonneg_left (by positivity))
  grw [← this, sub_le_iff_le_add', ← sum_insert (notMem_erase w _), ← sum_le_sum_of_subset_of_nonneg (insert_erase_subset w _) fun _ _ _ => rate_nonneg ..,
    mul_sum, ← sum_sub_distrib, sum_div]
  gcongr with v m
  have q := two_le_pnorm v
  have e : (pnorm v : ℝ) ^ s ≤ 3 := by grw [Automorphic.mem_primes.1 m, ← exp_mul, inv_mul_cancel₀ p.ne', exp_one_lt_three]
  have b : ‖B.trace v‖ ≤ 3 * 1 := norm_trace_le fun i => by
    by_cases o : v ∈ S'
    exacts [by simp [B.zero v o], (c.tempered v o i).le]
  have one : ‖B.trace v‖ ^ 2 - 2 * ‖A.trace v - B.trace v‖ ^ 2 ≤ 2 * ‖A.trace v‖ ^ 2 := by
    grw [norm_le_insert (A.trace v) (B.trace v)]; linarith [sq_nonneg (‖A.trace v‖ - ‖A.trace v - B.trace v‖)]
  have two : ‖B.trace v‖ ^ 2 - 2 * ‖A.trace v - B.trace v‖ ^ 2 ≤ 9 * pnorm v := by grw [b]; linarith [sq_nonneg ‖A.trace v - B.trace v‖]
  have l : 0 < log (pnorm v) := log_pos (by linarith)
  grw [rate, rpow_add (pnorm_pos v), rpow_one, e]
  field_simp
  linear_combination 3 * pnorm v * one + ‖A.trace v‖ ^ 2 * two

variable [Sieve.HasHeckeFamilyEstimates F] [IsTotallyReal F]

theorem hasSum_factor (p : 0 < s) (v) : HasSum (fun k => ‖sym₃ (A.α v) k‖ ^ 2 * ((pnorm v : ℝ) ^ (1 + s))⁻¹ ^ k) (factor A s v) :=
  (summable_at A (summable_term A p) v).hasSum

theorem le_factor (p : 0 < s) (v) : 1 + ‖A.trace v‖ ^ 2 / (pnorm v : ℝ) ^ (1 + s) ≤ factor A s v := by
  simpa [sum_range_succ, sym₃_one, Series.trace, div_eq_mul_inv] using sum_le_hasSum (range 2) (fun _ _ => by positivity) (hasSum_factor A p v)

theorem one_le_factor (p : 0 < s) (v) : 1 ≤ factor A s v := le_of_add_le_of_nonneg_left (le_factor A p v) (by positivity)

theorem hasProd_factor (p : 0 < s) : HasProd (factor A s) (∑' 𝔫, term A.coeff s 𝔫) := by
  have n : ((1 + s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have pow (m : ℕ) : (m : ℂ) ^ ((1 + s : ℝ) : ℂ) = ((m : ℝ) ^ (1 + s) : ℝ) := (Complex.ofReal_cpow m.cast_nonneg _).symm
  have e (𝔫 : Ideal (𝓞 F)) : euler (fun v k => (‖sym₃ (A.α v) k‖ ^ 2 : ℝ)) 𝔫 / (𝔫.absNorm : ℂ) ^ ((1 + s : ℝ) : ℂ) = term A.coeff s 𝔫 := by
    rw [pow]
    by_cases h : 𝔫 = ⊥
    · simp [h, term, show 1 + s ≠ 0 by positivity]
    rw [← Automorphic.norm_euler_pow (by simp) 2 h, ← Complex.ofReal_div]; rfl
  have := Automorphic.hasProd_euler (by simp) n ((Complex.summable_ofReal.2 (summable_term A p)).congr fun 𝔫 => (e 𝔫).symm)
  simp only [e] at this
  simp only [Complex.cpow_neg, pow, ← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_tsum, HasProd, ← Complex.ofReal_prod] at this
  exact tendsto_ofReal_iff.1 this

theorem rate_le (p : 0 < s) (m : u ∈ Set.Ioo 0 1) (v) : u * (s * rate A s v) ≤ factor A ((1 - u) * s) v / factor A s v - 1 := by
  have q := pnorm_pos v
  have z := m.1
  have one := one_le_factor A p v
  have : (1 + u * s * log (pnorm v)) * (factor A s v - 1) ≤ factor A ((1 - u) * s) v - 1 := by
    have h {s} (p : 0 < s) := (hasSum_nat_add_iff' 1).2 (hasSum_factor A p v)
    simp only [range_one, sum_singleton, sym₃_zero, norm_one, one_pow, pow_zero, mul_one] at h
    refine hasSum_le (fun k => ?_) ((h p).mul_left _) (h (mul_pos (sub_pos.2 m.2) p))
    grw [le_self_pow₀ (a := 1 + u * s * log (pnorm v)) (le_add_of_nonneg_right (by positivity)) k.succ_ne_zero, mul_left_comm, ← mul_pow]
    gcongr _ * ?_ ^ _
    grw [add_comm, add_one_le_exp]
    simp only [rpow_def_of_pos q, ← exp_neg, ← exp_add]; exact le_of_eq (by congr 1; ring)
  have r : rate A s v = log (pnorm v) * (1 - (1 + ‖A.trace v‖ ^ 2 / (pnorm v : ℝ) ^ (1 + s))⁻¹) := by rw [rate]; field_simp; ring
  grw [r, le_factor A p v, ← le_sub_iff_add_le.1 this]
  exact le_of_eq (by field_simp; ring)

theorem sum_ratio_le (d : 0 < δ) : ∃ u ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ s in 𝓝[>] 0, ∀ P, ∑ v ∈ P, (factor A ((1 - u) * s) v / factor A s v - 1) ≤ u * (1 + δ) := by
  obtain ⟨u, m, h⟩ := ratio_le A (half_pos d)
  have z := m.1
  obtain ⟨C, le⟩ := tsum_term_le (fun _ => summable_term A) (sub_pos.2 m.2) (by positivity) h
  refine ⟨u, m, ?_⟩
  filter_upwards [((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const C).eventually_le_const (u := u * δ / 2) (by rw [zero_mul]; positivity), self_mem_nhdsWithin]
    with s (small : s * C ≤ _) (p : 0 < s) P
  have pos (v) := (mul_nonneg z.le (mul_nonneg p.le (rate_nonneg ..))).trans (rate_le A p m v)
  have one : 1 ≤ ∑' 𝔫, term A.coeff s 𝔫 := ge_of_tendsto' (hasProd_factor A p) fun _ => one_le_prod₀ fun v _ => one_le_factor A p v
  have t := (Tendsto.div (hasProd_factor A (mul_pos (sub_pos.2 m.2) p)) (hasProd_factor A p) (by positivity)).sub_const 1
  refine (ge_of_tendsto t ((eventually_ge_atTop P).mono fun T sub => (sum_le_sum_of_subset_of_nonneg sub fun v _ _ => pos v).trans ?_)).trans ?_
  · clear sub
    rw [Pi.div_apply, ← prod_div_distrib]
    induction T using Finset.cons_induction with
    | empty => simp
    | cons v T _ ih => rw [sum_cons, prod_cons]; nlinarith [pos v, sum_nonneg (s := T) fun v _ => pos v]
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  linear_combination le s p + small + u * δ / 2 * one

variable {A} in
theorem generic {B : Series S'} (c : B.IsCover) (n : A.Near B) (v i) : ‖A.α v i‖ ^ 2 < pnorm v := by
  by_contra! big
  obtain ⟨u, m, h⟩ := sum_ratio_le A (δ := 16⁻¹) (by simp)
  have z := m.1
  have y := sub_pos.2 m.2
  have : ∀ᶠ s in 𝓝[>] 0, factor A ((1 - u) * s) v ≤ (1 + u) * factor A s v := by
    filter_upwards [h, le_sum_rate c n v, self_mem_nhdsWithin] with s h ⟨P, o, l⟩ (p : 0 < s)
    specialize h (cons v P o)
    grw [sum_cons, ← sum_le_sum fun w _ => rate_le A p m w, ← mul_sum, ← mul_sum, ← l] at h
    exact (div_le_iff₀ (one_pos.trans_le (one_le_factor A p v))).1 (by linarith)
  obtain ⟨s, p : 0 < s, step⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 this
  have all (k : ℕ) : factor A ((1 - u) ^ k * s) v ≤ (1 + u) ^ k * factor A s v := by
    induction k with
    | zero => simp
    | succ k ih =>
      grw [pow_succ', pow_succ', mul_assoc, mul_assoc, ← ih]
      exact step ⟨by positivity, mul_le_of_le_one_left p.le (pow_le_one₀ y.le (by linarith))⟩
  obtain ⟨C, g⟩ := geometric_le (A.α v) i
  have q := two_le_pnorm v
  have pole (s) (p : 0 < s) : 1 ≤ s * log (pnorm v) * (|C| * factor A s v) := by
    obtain ⟨a, b⟩ := g _ ⟨by positivity, inv_le_one_of_one_le₀ (one_le_rpow (by linarith) (by positivity))⟩ _ (hasSum_factor A p v)
    have := one_le_factor A p v
    grw [← le_abs_self, ← b, le_mul_inv_iff₀ (sub_pos.2 a), ← big, rpow_add (by positivity), rpow_one, mul_inv, mul_inv_cancel_left₀ (by positivity),
      rpow_def_of_pos (by positivity), ← exp_neg, ← add_one_le_exp]
    linarith
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 - u) * (1 + u)) (by positivity) (by nlinarith)).mul_const (s * log (pnorm v) * (|C| * factor A s v))
  refine (ge_of_tendsto' t fun k => (pole ((1 - u) ^ k * s) (by positivity)).trans ?_).not_gt (by simp)
  grw [all, mul_pow]; exact le_of_eq (by ring)

instance hasRankin : HasRankin F where
  mass_le A δ d := by
    filter_upwards [tendsto_log_atTop.eventually (upTo_le A d), eventually_gt_atTop 0] with Z h p
    rwa [upTo, exp_log p] at h
  generic v i c n := generic c n v i
  primes_le A δ d := by
    obtain ⟨u, m, h⟩ := sum_ratio_le A d
    filter_upwards [h, self_mem_nhdsWithin] with s h p P
    refine le_of_mul_le_mul_left ?_ m.1
    rw [mul_sum, mul_sum]
    exact (sum_le_sum fun v _ => rate_le A p m v).trans (h P)

end SteinbergRankThree.Analysis.Rankin
