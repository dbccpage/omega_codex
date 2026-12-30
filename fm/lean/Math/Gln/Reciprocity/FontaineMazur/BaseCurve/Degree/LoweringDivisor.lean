import Gln.Reciprocity.FontaineMazur.BaseCurve.Degree.Decay
import Gln.Reciprocity.FontaineMazur.BaseCurve.Basic
import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors
import Gln.Reciprocity.FontaineMazur.Primes.Main

noncomputable section

open MeasureTheory Real Set Filter Topology

namespace FontaineMazurTheory.BaseCurve.Degree

open Weil

variable {D : ℝ → ℝ} {d ε : ℝ}

theorem Decays.of_regular (hD : Regular D) (h0 : 0 ≤ D) (cont : Continuous D) : Decays D := by
  obtain ⟨K, h⟩ := hD
  refine ⟨h0, cont, K, h.nonneg, fun u => ⟨?_, ?_⟩⟩
  · exact (abs_le.1 (h.abs_le_exp (σ := 1 / 2) (by norm_num) u)).2.trans_eq (by ring_nf)
  · exact (abs_le.1 (h.abs_le_exp (σ := -3 / 2) (by norm_num) u)).2.trans_eq (by ring_nf)

structure IsThinlySpread (N : ℕ → ℝ → ℝ) : Prop where
  balanced : ∀ n, IsBalancedDivisor (N n)
  deg_eq : ∀ᶠ n in atTop, deg (N n) = 1
  eq_zero : ∀ {n : ℕ} {u : ℝ}, -n < u → N n u = 0
  small : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ n in atTop, ∀ u, |u| * N n u ≤ ε
  primes : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, |u| ≤ n / 8 →
    1 - ε * ((n : ℝ) ^ 3)⁻¹ ≤ ∑ p ∈ primeRange n, log p / p * N n (u - log p)

theorem exists_isThinlySpread : ∃ N, IsThinlySpread N := by
  obtain ⟨ν, hν, one, -, vanish⟩ := exists_low_balanced zero_le_one one_pos 0
  replace vanish : ∀ u, 0 < u → ν u = 0 := fun u hu => vanish u hu.le
  obtain ⟨K, hK, le⟩ := (Decays.of_regular hν.regular hν.nonneg hν.continuous).bound
  have e (n : ℕ) : spread ν n = ∑ k ∈ Finset.Ico n (n ^ 2), spreadWeight n k • translate (-(k : ℝ)) ν := by
    ext u; simp [spread]
  have bal (n k : ℕ) := (hν.translate (-(k : ℝ))).smul (spreadWeight_nonneg n k)
  obtain ⟨A, hA⟩ := hν.regular
  have := hA.nonneg
  obtain ⟨C, hC, pnt⟩ := Primes.hasDensity_one.abs_primeSum_regular_sub_le
  refine ⟨spread ν, fun n => e n ▸ .sum _ fun k _ => bal n k, eventually_sum_spreadWeight.mono fun n h => ?_,
    spread_eq_zero vanish, eventually_abs_mul_spread_le hν.nonneg vanish hK fun u => (le u).1,
    eventually_le_sum_spread hν.nonneg vanish hK (fun u => (le u).1) (C := C * A + 1) (by positivity)
      (div_pos Primes.hasDensity_one.saving_pos four_pos) fun x _ => ?_⟩
  · rw [e, deg_sum _ fun k _ => (bal n k).regular]
    simpa [one]
  have lower := (abs_le.1 (pnt ν A x hA)).1
  generalize hv : exp (_ * x) = v at lower
  obtain ⟨n, hn⟩ := ((Primes.hasDensity_one.hasSum_of_regular hν.regular x).tendsto_sum_nat.eventually_const_lt
    (sub_lt_self _ (show 0 < v from hv ▸ exp_pos _))).exists
  refine ⟨(Finset.range n).filter Nat.Prime, fun p hp => (Finset.mem_filter.1 hp).2, ?_⟩
  simp only [mul_one] at hn
  rw [Finset.sum_filter]
  linarith

theorem isThinlySpread_choose : IsThinlySpread exists_isThinlySpread.choose := exists_isThinlySpread.choose_spec

def lowering (d : ℝ) (n : ℕ) : ℝ → ℝ := max (1 - d * unit n) 0 • exists_isThinlySpread.choose n

theorem balanced_lowering (d : ℝ) (n : ℕ) : IsBalancedDivisor (lowering d n) :=
  (isThinlySpread_choose.balanced n).smul (le_max_right _ _)

theorem isDivisor_lowering (d : ℝ) (n : ℕ) : IsDivisor (lowering d n) :=
  .of_regular (balanced_lowering d n).regular (balanced_lowering d n).nonneg

theorem lowering_eq_zero {n : ℕ} {u : ℝ} (h : -n < u) : lowering d n u = 0 := by
  simp [lowering, isThinlySpread_choose.eq_zero h]

theorem lowering_anti {d' : ℝ} (h : d ≤ d') (n : ℕ) : lowering d' n ≤ lowering d n :=
  have := unit_pos n
  smul_le_smul_of_nonneg_right (by gcongr) (isThinlySpread_choose.balanced n).nonneg

theorem eventually_deg_lowering (d : ℝ) : ∀ᶠ n in atTop, deg (lowering d n) = 1 - d * unit n := by
  filter_upwards [isThinlySpread_choose.deg_eq, eventually_unit_mul_le d one_pos] with n e le
  rw [lowering, deg_smul, e, mul_one, max_eq_left (by linarith)]

theorem eventually_abs_mul_lowering_le (hd : 0 ≤ d) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ u, |u| * lowering d n u ≤ ε := by
  filter_upwards [isThinlySpread_choose.small hε] with n h u
  exact (mul_le_mul_of_nonneg_left (lowering_anti hd n u) (abs_nonneg u)).trans (by simpa [lowering] using h u)

theorem eventually_lowering_le (hd : 0 ≤ d) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ u, lowering d n u ≤ ε := by
  filter_upwards [eventually_abs_mul_lowering_le hd hε, eventually_ge_atTop 1] with n h hn u
  rcases lt_or_ge (-n : ℝ) u with lt | le
  · rw [lowering_eq_zero lt]; exact hε.le
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact (le_mul_of_one_le_left ((isDivisor_lowering d n).apply_nonneg u) (by linarith [neg_le_abs u])).trans (h u)

theorem eventually_wt_lowering_le (hd : 0 ≤ d) (hε : 0 < ε) : ∀ᶠ n in atTop, d * wt (lowering d n) ≤ ε * unit n := by
  filter_upwards [eventually_deg_lowering d, eventually_mul_exp_le_unit d one_pos hε] with n e le
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hd) le
  refine (wt_le_exp_mul_deg (balanced_lowering d n).regular (balanced_lowering d n).nonneg fun _ => lowering_eq_zero).trans ?_
  rw [e, neg_one_mul]
  exact mul_le_of_le_one_right (exp_pos _).le (sub_le_self _ (mul_nonneg hd (unit_pos n).le))

theorem eventually_le_sum_lowering (hd : 0 ≤ d) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, |u| ≤ n / 8 →
    1 - (d + ε) * unit n ≤ ∑ p ∈ primeRange n, log p / p * lowering d n (u - log p) := by
  filter_upwards [isThinlySpread_choose.primes hε, eventually_unit_mul_le d one_pos, eventually_unit_eq] with n h le e u hu
  rw [← e] at h
  have nonneg : 0 ≤ 1 - d * unit n := by linarith
  simp only [lowering, max_eq_left nonneg, Pi.smul_apply, smul_eq_mul, mul_left_comm _ (1 - d * unit n), ← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left (h u hu) nonneg, show 0 ≤ d * ε * unit n ^ 2 by positivity]

theorem eventually_disjoint_lowering (hD : HasCompactSupport D) (d : ℝ) :
    ∀ᶠ n in atTop, ∀ u, (unit n • D) u = 0 ∨ lowering d n u = 0 := by
  obtain ⟨R, -, h⟩ := exists_eq_zero_of_hasCompactSupport hD
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop R] with n hn u
  exact (le_or_gt u (-n)).imp (fun le => by simp [h u (by linarith [neg_le_abs u])]) lowering_eq_zero

theorem eventually_unit_smul_le (hD : Regular D) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ u, (unit n • D) u ≤ ε := by
  obtain ⟨C, hC⟩ := hD.exists_abs_le
  filter_upwards [eventually_unit_mul_le C hε] with n h u
  exact (mul_le_mul_of_nonneg_left (abs_le.1 (hC u)).2 (unit_pos n).le).trans h

theorem eventually_fold_le (hD : Regular D) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime →
    log p ≤ 8 * (n : ℝ) ^ 2 → ∀ u, fold p (unit n • D) u ≤ ε / log p := by
  obtain ⟨C, hC⟩ := hD
  filter_upwards [eventually_unit_mul_sq_le (64 * C) hε] with n h p hp le u
  have lp : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  rw [fold_smul, le_div_iff₀ lp]
  linarith [mul_le_mul_of_nonneg_left
    (mul_le_mul (abs_le.1 (hC.abs_fold_le hp.two_le u)).2 le lp.le (by linarith [hC.nonneg])) (unit_pos n).le]

end FontaineMazurTheory.BaseCurve.Degree
