import Gln.Reciprocity.FontaineMazur.Heights.LogFrequency
import Gln.Reciprocity.FontaineMazur.WeilPairing.ExplicitFormula

open Set Filter Topology MeasureTheory Real
noncomputable section
namespace FontaineMazurTheory.Heights

open Weil (Regular primeTerm primeForm form)

variable {A B : ℝ → ℝ} {s t M : ℝ} {w p : ℕ}

theorem tsum_orbit_le (hp : p.Prime) (hM : 0 ≤ M) (le : ∀ u, B u ≤ M) (high : ∀ u, B u ≠ 0 → u ∈ Ioc t (t + w))
    {u : ℝ} (hu : u ≤ t) : ∑' i : ℕ, B (u + i * log p) ≤ 2 * w * M := by
  have big : 1 / 2 ≤ log p := le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos (mod_cast hp.two_le))
  have pos : 0 < log p := by linarith
  rw [tsum_eq_sum (s := Finset.Ioc ⌊(t - u) / log p⌋₊ (⌊(t - u) / log p⌋₊ + 2 * w))]
  · exact (Finset.sum_le_sum fun i _ => le _).trans (by simp)
  refine fun i h => not_not.1 fun ne => h ?_
  have nonneg : 0 ≤ (t - u) / log p := div_nonneg (by linarith) pos.le
  rw [Finset.mem_Ioc, Nat.floor_lt nonneg, ← Nat.floor_add_natCast nonneg, div_lt_iff₀ pos]
  refine ⟨by linarith [(high _ ne).1], Nat.le_floor ?_⟩
  rw [← sub_le_iff_le_add, le_div_iff₀ pos]
  push_cast
  nlinarith [(high _ ne).2, Nat.cast_nonneg (α := ℝ) w]

theorem primeTerm_of_below {u : ℝ} (zero : ∀ v ≤ u, B v = 0) (p : ℕ) :
    primeTerm p B u = exp u * log p * ∑' i : ℕ, B (u + i * log p) := by
  rw [← Nat.succ_injective.tsum_eq (f := fun i : ℕ => B (u + i * log p)) fun i ne => by
    cases i; exacts [(ne (zero _ (by simp))).elim, ⟨_, rfl⟩]]
  refine congrArg _ (tsum_congr fun i => ?_)
  rw [zero (u - _) (sub_le_self _ (by positivity))]
  simp

theorem exists_primes_form_le (P : ℕ) (hP : 0 < P) (hA : Regular A) (hB : Regular B) (A₀ : 0 ≤ A) (B₀ : 0 ≤ B)
    (low : ∀ u, s < u → A u = 0) (high : ∀ u, B u ≠ 0 → u ∈ Ioc t (t + w)) (st : s + 1 ≤ t) (le : ∀ u, B u ≤ M)
    {ε : ℝ} (pos : 0 < ε) : ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ P ≤ p) ∧ form A B ≤
      (∑ p ∈ S, log p * ∫ μ in Ioc (exp s / p) (exp s), ofLog A μ * ∑' i : ℕ, ofLog B (p ^ i * μ)) +
        2 * w * (1 + log 4 * P) * (exp s * Weil.deg A * M) + ε := by
  have hM : 0 ≤ M := (B₀ 0).trans (le 0)
  have zero {u} (hu : u ≤ t) (v) (hv : v ≤ u) : B v = 0 := not_not.1 fun ne => by linarith [(high v ne).1]
  obtain ⟨n, hn⟩ := ((Weil.tendsto_sum_primeForm hB hA).eventually_const_le (sub_lt_self _ pos)).exists
  refine ⟨{p ∈ n.primesBelow | P ≤ p}, fun p h => (Finset.mem_filter.1 h).imp_left Nat.prime_of_mem_primesBelow, ?_⟩
  have arch : Weil.archForm A B ≤ 2 * (exp s * Weil.deg A) * (M * w) := by
    have h : Weil.deg B ≤ M * w := by
      rw [Weil.deg, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun u h => not_not.1 (mt (high u) h)]
      exact (setIntegral_mono hB.integrable.integrableOn (integrableOn_const measure_Ioc_lt_top.ne) le).trans
        (by simp [mul_comm])
    have := Weil.deg_nonneg A₀
    have := Weil.deg_nonneg B₀
    grw [Weil.archForm_le hA hB A₀ B₀ low fun v lt => zero le_rfl v (by linarith [log_two_lt_d9]),
      Weil.wt_le_exp_mul_deg hA A₀ low, h]
  let U (p : ℕ) := if P ≤ p then Ioc (s - log p) s else ∅
  have meas (p) : MeasurableSet (U p) := by simp only [U]; split_ifs <;> simp
  have int (p) (h : p ∈ n.primesBelow) :=
    Weil.integrable_primeTerm_mul hB hA (Nat.prime_of_mem_primesBelow h).two_le
  have split (p) (h : p ∈ n.primesBelow) : primeForm p B A =
      (if P ≤ p then log p * ∫ μ in Ioc (exp s / p) (exp s), ofLog A μ * ∑' i : ℕ, ofLog B (p ^ i * μ) else 0) +
        ∫ u, (U p)ᶜ.indicator (fun u => primeTerm p B u * A u) u := by
    have hp : (0 : ℝ) < p := mod_cast (Nat.prime_of_mem_primesBelow h).pos
    rw [primeForm, ← integral_add_compl (meas p) (int p h), integral_indicator (meas p).compl]
    congr 1
    simp only [U]
    split_ifs
    swap
    · simp
    rw [show exp s / p = exp (s - log p) by rw [exp_sub, exp_log hp], ← image_exp_Ioc,
      integral_image_exp measurableSet_Ioc, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have e (i : ℕ) : p ^ i * exp u = exp (u + i * log p) := by rw [exp_add, exp_nat_mul, exp_log hp, mul_comm]
    simp only [e, ofLog_exp, primeTerm_of_below (zero (show u ≤ t by linarith [hu.2]))]
    ring
  have rest : ∑ p ∈ n.primesBelow, ∫ u, (U p)ᶜ.indicator (fun u => primeTerm p B u * A u) u ≤
      2 * w * M * (log 4 * P * exp s) * Weil.deg A := by
    have int' (p h) := (int p h).indicator (meas p).compl
    rw [← integral_finset_sum _ int', Weil.deg, ← integral_const_mul]
    refine integral_mono (integrable_finset_sum _ int') (hA.integrable.const_mul _) fun u => ?_
    classical
    simp only [indicator_apply, ← Finset.sum_filter, ← Finset.sum_mul]
    obtain lt | hu := lt_or_ge s u
    · simp [low u lt]
    refine mul_le_mul_of_nonneg_right ?_ (A₀ u)
    calc _ ≤ ∑ p ∈ n.primesBelow with u ∈ (U p)ᶜ, exp u * log p * (2 * w * M) := Finset.sum_le_sum fun p h => by
          rw [primeTerm_of_below (zero (show u ≤ t by linarith))]
          gcongr
          exact tsum_orbit_le (Nat.prime_of_mem_primesBelow (Finset.mem_filter.1 h).1) hM le high (by linarith)
      _ ≤ exp u * Chebyshev.theta (P * exp (s - u)) * (2 * w * M) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          gcongr
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun p h => ?_) fun _ _ _ => by positivity
          obtain ⟨h, off⟩ := Finset.mem_filter.1 h
          have hp := Nat.prime_of_mem_primesBelow h
          refine Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hp.pos, Nat.le_floor ?_⟩, hp⟩
          simp only [U] at off
          split_ifs at off with big
          · exact (le_exp_of_log_le (not_lt.1 fun lt => off ⟨by linarith, hu⟩)).trans
              (le_mul_of_one_le_left (exp_pos (s - u)).le (mod_cast hP))
          · exact (Nat.cast_le.2 (not_le.1 big).le).trans
              (le_mul_of_one_le_right (by positivity) (one_le_exp (by linarith)))
      _ ≤ exp u * (log 4 * (P * exp (s - u))) * (2 * w * M) := by
          grw [Chebyshev.theta_le_log4_mul_x (by positivity)]
      _ = _ := by rw [exp_sub]; field_simp
  rw [Finset.sum_congr rfl split, Finset.sum_add_distrib, ← Finset.sum_filter, Weil.form_comm hB hA,
    Weil.archForm_comm hB hA] at hn
  linarith

end FontaineMazurTheory.Heights
