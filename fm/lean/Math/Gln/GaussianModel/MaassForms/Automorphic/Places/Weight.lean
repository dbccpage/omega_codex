import Gln.GaussianModel.MaassForms.Automorphic.LSeries.PrimeSums
import Gln.GaussianModel.Foundations.Integers.PrimeIntervals

noncomputable section
namespace Maass.Automorphic.PrimeDensity.Selection
open Filter Topology Set Real Series GaussianFoundations.Integers
variable {a : ℕ → ℝ}

variable (a) in
def largeIn (t : ℝ) : Finset Nat.Primes := {p ∈ primesIn 1 t | 1 / 2 ≤ |a (p : Nat.Primes)|}

theorem tendsto_neg_log : Tendsto (fun s : ℝ => -log (s - 1)) (𝓝[>] 1) atTop :=
  tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp (((continuous_sub_right 1).tendsto' _ _ (sub_self _)).inf (by simp)))

theorem tendsto_div_log {f : ℝ → ℝ} {C : ℝ} (h : ∀ᶠ s in 𝓝[>] 1, |f s + log (s - 1)| ≤ C) : Tendsto (fun s => f s / -log (s - 1)) (𝓝[>] 1) (𝓝 1) := by
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ?_ (tendsto_neg_log.const_div_atTop C))
  filter_upwards [h, tendsto_neg_log.eventually_gt_atTop 0] with s h p
  rw [div_sub_one p.ne', sub_neg_eq_add, norm_div, norm_of_nonneg p.le]
  exact div_le_div_of_nonneg_right h p.le

theorem tendsto_prime_zeta : Tendsto (fun s : ℝ => (∑' p : Nat.Primes, (p : ℝ) ^ (-s)) / -log (s - 1)) (𝓝[>] 1) (𝓝 1) := by
  obtain ⟨C, h⟩ := log_series (q := fun _ => 1) (K := 1) (by simp) rfl (by simp) fun p P => ⟨1, by simp [P.two_le]⟩
  refine tendsto_div_log (C := C + 1) ?_
  filter_upwards [(tendsto_sub_mul_tsum_nat_rpow.log one_ne_zero).abs.eventually_le_const (u := 1) (by simp),
    tendsto_sub_mul_tsum_nat_rpow.eventually_ne one_ne_zero, self_mem_nhdsWithin] with s u v (l : 1 < s)
  have k := h s l (by simpa)
  rw [log_mul (left_ne_zero_of_mul v) (right_ne_zero_of_mul v)] at u
  simp only [one_mul, one_div, ← rpow_neg (Nat.cast_nonneg _), abs_le] at k u ⊢
  constructor <;> linarith

variable (a) in
def MeanOne : Prop := Tendsto (fun s : ℝ => (∑' p : Nat.Primes, a p ^ 2 * (p : ℝ) ^ (-s)) / ∑' p : Nat.Primes, (p : ℝ) ^ (-s)) (𝓝[>] 1) (𝓝 1)

theorem meanOne (m : ∃ C, ∀ s ∈ Ioc (1 : ℝ) 2, |∑' p : Nat.Primes, a p ^ 2 * (p : ℝ) ^ (-s) + log (s - 1)| ≤ C) : MeanOne a := by
  obtain ⟨C, m⟩ := m
  have := (tendsto_div_log (eventually_of_mem (Ioc_mem_nhdsGT one_lt_two) m)).div tendsto_prime_zeta one_ne_zero
  rw [div_one] at this
  exact this.congr' ((tendsto_neg_log.eventually_gt_atTop 0).mono fun _ p => div_div_div_cancel_right₀ p.ne' ..)

theorem frequently_weight (b : ∀ᶠ p : Nat.Primes in cofinite, a p ^ 2 ≤ 4) (m : MeanOne a) {c : ℝ} (o : 0 ≤ c) (l : c < 1 / 5) :
    ∃ᶠ t : ℕ in atTop, c ≤ ∑ p ∈ largeIn a t, log p / p := by
  by_contra! h
  obtain ⟨T, h⟩ := h.exists_forall_of_atTop
  have F := eventually_cofinite.1 (b.and (tendsto_log_prime.eventually_ge_atTop (T + 1)))
  have key {s : ℝ} (i : 1 < s) : ∑' p : Nat.Primes, a p ^ 2 * (p : ℝ) ^ (-s) ≤
      ∑ p ∈ F.toFinset, a p ^ 2 + ((∑' p : Nat.Primes, (p : ℝ) ^ (-s)) / 4 + 15 / 4 * ((log s - log (s - 1)) * c)) := by
    refine tsum_le_of_sum_le (fun _ => by dsimp; positivity) fun u => ?_
    rw [← u.sum_inter_add_sum_sdiff F.toFinset]
    refine add_le_add ((Finset.sum_le_sum fun (p : Nat.Primes) _ => mul_le_of_le_one_right (sq_nonneg _)
      (rpow_le_one_of_one_le_of_nonpos (mod_cast p.2.pos) (by linarith))).trans
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => sq_nonneg _)) ?_
    have k : ∀ p ∈ u \ F.toFinset, a p ^ 2 ≤ 4 ∧ T + 1 ≤ log p := fun p j => not_not.1 (mt F.mem_toFinset.2 (Finset.mem_sdiff.1 j).2)
    generalize u \ F.toFinset = u at k
    trans (∑ p ∈ u, (p : ℝ) ^ (-s)) / 4 + 15 / 4 * ∑ p ∈ u with 1 / 2 ≤ |a (p : Nat.Primes)|, (p : ℝ) ^ (-s)
    · rw [Finset.sum_filter, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p j => ?_
      split_ifs with n
      · grw [(k p j).1]; linarith
      · grw [← sq_abs, le_of_not_ge n]; linarith
    gcongr
    · exact (Nat.Primes.summable_rpow.2 (neg_lt_neg i)).sum_le_tsum _ fun _ _ => by positivity
    refine sum_windows_le i (fun p j => by linarith [(k p (Finset.mem_filter.1 j).1).2, T.cast_nonneg (α := ℝ)]) fun n => ?_
    obtain l | l := le_or_gt T n
    · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun p j => ?_) fun p _ _ => (weight_pos p).le) (h n l).le
      simp only [Finset.mem_filter] at j
      exact Finset.mem_filter.2 ⟨mem_primesIn.2 ((Nat.floor_eq_iff (by positivity)).1 j.2), j.1.2⟩
    · rwa [Finset.filter_false_of_mem fun p j e => by
        linarith [e ▸ Nat.lt_floor_add_one (log p), (k p (Finset.mem_filter.1 j).1).2, Nat.cast_lt (α := ℝ).2 l], Finset.sum_empty]
  have e : Tendsto (fun s : ℝ => ∑ p ∈ F.toFinset, a p ^ 2 + 15 / 4 * (log s * c)) (𝓝[>] 1) _ :=
    ((((continuousAt_log one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds).mul_const c).const_mul _).const_add _
  have := le_of_tendsto_of_tendsto (Tendsto.mul m tendsto_prime_zeta)
    (((e.div_atTop tendsto_neg_log).add (tendsto_prime_zeta.div_const 4)).add_const (15 / 4 * c)) <| by
      filter_upwards [self_mem_nhdsWithin, tendsto_neg_log.eventually_gt_atTop 0, tendsto_prime_zeta.eventually_ne one_ne_zero] with s i p n
      rw [div_mul_div_cancel₀ (div_ne_zero_iff.1 n).1]
      refine (div_le_div_of_nonneg_right (key i) p.le).trans_eq ?_
      have := neg_ne_zero.1 p.ne'
      field_simp; ring
  linarith

theorem exists_weight (b : ∀ᶠ p : Nat.Primes in cofinite, a p ^ 2 ≤ 4) (m : MeanOne a) :
    ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ ∀ n, 1 / 6 ≤ ∑ p ∈ largeIn a (t n), log p / p :=
  have ⟨_, s, h⟩ := extraction_of_frequently_atTop (frequently_weight b m (c := 1 / 6) (by norm_num) (by norm_num))
  ⟨_, tendsto_natCast_atTop_atTop.comp s.tendsto_atTop, h⟩

end Maass.Automorphic.PrimeDensity.Selection
