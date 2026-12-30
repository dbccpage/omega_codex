import Gln.GaussianModel.SteinbergRankThree.Automorphic.PhaseRigidity.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Moments
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.DegreeOnePrimes

noncomputable section

namespace SteinbergRankThree.Analysis.Phase

open Finset Filter Topology ComplexConjugate
open Automorphic (mem_primes weight_pos pnorm_pos two_le_pnorm tendsto_pnorm)

theorem root_le {α : Fin 3 → ℂ} (h : IsUnitary α) (i) : ‖α i‖ ≤ ‖∑ i, α i‖ + 2 := by
  have n (i : Fin 3) : α i ≠ 0 := prod_ne_zero_iff.1 (norm_ne_zero_iff.1 (h.1 ▸ one_ne_zero)) i (mem_univ _)
  have e : α i ^ 3 = (∑ i, α i) * α i ^ 2 - (∏ i, α i) * conj (∑ i, α i) * α i + ∏ i, α i := by
    rw [h.2, Fin.sum_univ_three, Fin.sum_univ_three, Fin.prod_univ_three]
    field_simp [n 0, n 1, n 2]
    fin_cases i <;> simp <;> ring
  have := congr(‖$e‖).le
  grw [norm_add_le, norm_sub_le] at this
  simp only [norm_mul, norm_pow, h.1, RCLike.norm_conj] at this
  by_contra! l
  have p := norm_nonneg (∑ i, α i)
  nlinarith [mul_le_mul_of_nonneg_right l.le (sq_nonneg ‖α i‖)]

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} {g : Place F → ℝ} {c : Place F → ℕ → ℂ}

theorem tendsto_block (h : HasMean (fun v => g v ^ 2 * pnorm v) 0) : Tendsto (fun i => ∑ v ∈ block F i, g v ^ 2) atTop (𝓝 0) := by
  have := (h.comp <| (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).comp <|
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)).const_mul 2
  rw [mul_zero] at this
  refine squeeze_zero (fun _ => by positivity) (fun i => ?_) this
  simp only [Function.comp, smul_eq_mul, mul_sum, Real.log_pow]
  refine le_trans (sum_le_sum fun v m => ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset (level · = i) _) fun _ _ _ => by positivity)
  grw [← Real.log_le_log (by positivity) (level_le v), mem_block.1 m, Real.log_pow]
  exact le_of_eq (by push_cast; field_simp [(pnorm_pos v).ne']; ring)

theorem tendsto_level : Tendsto (level (F := F)) cofinite atTop :=
  Nat.cofinite_eq_atTop ▸ .cofinite_of_finite_preimage_singleton fun i => (block F i).finite_toSet.subset fun _ => mem_block.2

theorem tendsto_of_hasMean (h : HasMean (fun v => g v ^ 2 * pnorm v) 0) : Tendsto g cofinite (𝓝 0) :=
  squeeze_zero_norm (fun v => Real.abs_le_sqrt (single_le_sum (fun w _ => sq_nonneg (g w)) (mem_block.2 rfl)))
    (by simpa using ((tendsto_block h).comp tendsto_level).sqrt)

theorem Small.mul (h : Small c) {w : Place F → ℕ → ℂ} {C : ℝ} (b : ∀ v k, ‖w v k‖ ≤ C) : Small fun v k => w v k * c v k := by
  obtain ⟨r, ρ, m, l, t⟩ := h
  exact ⟨(C * r ·), ρ, m, fun v k => by rw [mul_assoc]; exact norm_mul_le_of_le (b v k) (l v k), by simpa [mul_pow, mul_sum] using t.const_mul (C ^ 2)⟩

def gap (A A' : Series S) (v : Place F) (k : ℕ) : ℂ := (∑ i, A.α v i ^ k - ∑ i, A'.α v i ^ k) / (√(pnorm v) : ℂ) ^ k / k

theorem small_gap [HasRankin F] {A A' : Series S} (cover : A'.IsCover) (near : A.Near A') : Small (gap A A') := by
  let x := fun v => ‖A.trace v - A'.trace v‖ / √(pnorm v)
  have hx : HasMean (fun v => x v ^ 2 * pnorm v) 0 := by simpa [x, div_pow, (pnorm_pos _).ne'] using! near
  have one (v i) : ‖A'.α v i‖ ≤ 1 := by by_cases s : v ∈ S <;> simp [A'.zero, cover.tempered, s]
  let m := fun v => max ‖A.α v‖ 1 / √(pnorm v)
  have le (v : Place F) : m v ≤ x v + 5 / √(pnorm v) := by
    refine (div_le_div_of_nonneg_right (max_le ((pi_norm_le_iff_of_nonempty _).2 fun i => ?_) ?_) (by positivity)).trans (add_div ..).le
    · by_cases s : v ∈ S
      · simp [A.zero v s]; positivity
      have : ‖A'.trace v‖ ≤ 3 := by grw [Series.trace, norm_sum_le, one]; simp
      linarith [show _ ≤ ‖A.trace v‖ + 2 from root_le (A.unitary v s) i, norm_sub_norm_le (A.trace v) (A'.trace v)]
    · linarith [norm_nonneg (A.trace v - A'.trace v)]
  have lt (v : Place F) : m v < 1 := by
    have p := Real.sqrt_pos.2 (pnorm_pos v)
    exact (div_lt_one p).2 (max_lt ((pi_norm_lt_iff p).2 fun i => Real.lt_sqrt_of_sq_lt (HasRankin.generic v i cover near))
      (Real.lt_sqrt_of_sq_lt (by linarith [two_le_pnorm v])))
  have fin := eventually_cofinite.1 <| ((tendsto_of_hasMean hx).add ((Real.tendsto_sqrt_atTop.comp tendsto_pnorm).const_div_atTop 5)).eventually_le_const
    (u := 1 / 2) (by simp)
  obtain ⟨ρ, all, p, q⟩ := (((fin.eventually_all.2 fun v _ => eventually_ge_nhds (lt v)).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT one_half_lt_one)).exists
  replace all (v : Place F) : m v ≤ ρ := by_cases (fun h => ((le v).trans h).trans p.le) (all v)
  replace p := one_half_pos.trans p
  refine ⟨fun v => 6 * (2 * x v + 25 / pnorm v) / ρ ^ 2, ρ, ⟨p, q⟩, fun v k => ?_, ?_⟩
  · have nn : 0 ≤ x v := by positivity
    obtain _ | _ | k := k
    · simp [gap]; positivity
    · rw [show ‖gap A A' v 1‖ = x v by simp [gap, x, Series.trace, abs_of_nonneg], div_mul_eq_mul_div, pow_one, sq, mul_div_mul_right _ _ p.ne', le_div_iff₀ p]
      nlinarith [show (0 : ℝ) ≤ 25 / pnorm v by positivity]
    have sq : m v ^ 2 ≤ 2 * x v + (5 / √(pnorm v)) ^ 2 := by
      have : 0 ≤ m v := by positivity
      obtain _ | _ := le_total (m v) (5 / √(pnorm v)) <;> nlinarith [le v, lt v]
    have : ‖gap A A' v (k + 2)‖ ≤ 6 * m v ^ (k + 2) := by
      grw [gap, norm_div, div_le_self (norm_nonneg _) (by norm_cast; omega), norm_div, norm_sub_le, norm_sum_le, norm_sum_le]
      simp only [norm_pow]
      grw [(norm_le_pi_norm (A.α v) _).trans (le_max_left _ 1), (one v _).trans (le_max_right ‖A.α v‖ 1)]
      exact le_of_eq (by simp [m, div_pow, abs_of_nonneg]; ring)
    grw [this, pow_add, sq, all, div_pow, Real.sq_sqrt (by positivity)]
    exact le_of_eq (by field_simp; ring)
  have inv : Tendsto (fun i => ∑ v ∈ block F i, ((pnorm v : ℝ) ^ (2 : ℝ))⁻¹) atTop (𝓝 0) :=
    ((Automorphic.summable_pnorm (F := F) one_lt_two).hasSum.tsum_fiberwise level).summable.tendsto_atTop_zero.congr fun i => by
      rw [← Finset.tsum_subtype', show level ⁻¹' {i} = (block F i : Set (Place F)) by ext; simp]
  refine squeeze_zero (fun _ => by positivity) (fun i => ?_)
    (((((tendsto_block hx).const_mul 4).add (inv.const_mul 625)).const_mul (72 / ρ ^ 4)).trans_eq (by simp))
  simp only [mul_sum, ← sum_add_distrib, Real.rpow_two]
  refine sum_le_sum fun v _ => ?_
  grw [div_pow, mul_pow, add_sq_le]
  exact le_of_eq (by ring)

end SteinbergRankThree.Analysis.Phase
