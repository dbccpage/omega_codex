import Gln.GaussianModel.SteinbergRankThree.Frames.LeftFractions.Defs
import Gln.GaussianModel.MaassForms.RichFields.RichSubfields

namespace SteinbergRankThree.Fractions
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset

theorem exists_small_gain {h p : ℕ → ℝ → ℝ} {θ c : ℝ} (θ0 : 0 < θ) (θ1 : θ ≤ 1) (c1 : 1 ≤ c) (nonneg : ∀ m, ∀ t > 0, 0 ≤ h m t)
    (le_one : ∀ m, ∀ t > 0, h m t ≤ 1) (size : ∀ m, ∀ t > 0, h m t ≤ c ^ m / t) (anti : ∀ m, ∀ t > 0, ∀ u ≥ t, h m u ≤ h m t)
    (lim : ∀ q > 1, Tendsto (fun m => h m (q ^ m)) atTop (𝓝 0)) (one : ∀ m, p m 1 = 1) (share : ∀ m, ∀ t > 0, p m t ≤ h m t) :
    ∃ m, ∃ t > 0, h (m + 1) (t / θ) - h m (t / θ) < θ ^ 2 * (p m t - p m ((1 + θ) * t)) := by
  by_contra! gain
  have q1 : 1 < 1 + θ := by linarith
  generalize 1 + θ = q at gain q1
  have q0 (j : ℕ) : 0 < q ^ j := by positivity
  obtain ⟨b, big⟩ := pow_unbounded_of_one_lt (2 * c) q1
  obtain ⟨d, long⟩ := exists_nat_gt (4 / θ ^ 2)
  have d0 : 0 < d := Nat.cast_pos.1 (lt_trans (by positivity) long)
  have small := ((lim (q ^ (d : ℝ)⁻¹) (Real.one_lt_rpow q1 (by positivity))).comp (tendsto_id.const_mul_atTop' d0)).const_mul (b * d : ℝ)
  simp only [Function.comp, id, pow_mul, Real.rpow_inv_natCast_pow (zero_le_one.trans q1.le) d0.ne', mul_zero] at small
  obtain ⟨i, small, i0⟩ := ((small.eventually (gt_mem_nhds one_pos)).and (eventually_gt_atTop 0)).exists
  let n := i + b * (d * i)
  let E (m : ℕ) := ∑ j ∈ range n, h m (q ^ j / θ)
  have step m (l : m ∈ range (d * i)) : θ ^ 2 / 2 ≤ E (m + 1) - E m := by
    have a := sum_le_sum fun j (_ : j ∈ range n) => gain m _ (q0 j)
    simp only [← pow_succ'] at a
    rw [← mul_sum, sum_range_sub' fun j => p m (q ^ j), pow_zero, one, sum_sub_distrib] at a
    have e : p m (q ^ n) ≤ 1 / 2 := by
      refine ((share m _ (q0 n)).trans (size m _ (q0 n))).trans ((div_le_div_iff₀ (q0 n) two_pos).2 ?_)
      calc c ^ m * 2 ≤ c ^ (d * i) * 2 ^ (d * i) :=
            mul_le_mul (pow_le_pow_right₀ c1 (mem_range.1 l).le) (le_self_pow₀ one_le_two (by positivity)) two_pos.le (by positivity)
        _ ≤ (q ^ b) ^ (d * i) := by rw [← mul_pow, mul_comm c]; gcongr
        _ ≤ _ := by rw [one_mul, ← pow_mul]; exact pow_le_pow_right₀ q1.le (Nat.le_add_left ..)
    exact le_trans (by nlinarith [sq_nonneg θ]) a
  have all := sum_le_sum step
  have lo : 0 ≤ E 0 := sum_nonneg fun j _ => nonneg _ _ (div_pos (q0 j) θ0)
  have hi : E (d * i) ≤ ∑ _j ∈ range i, 1 + ∑ _j ∈ range (b * (d * i)), h (d * i) (q ^ i) :=
    (sum_range_add ..).trans_le (add_le_add (sum_le_sum fun j _ => le_one _ _ (div_pos (q0 j) θ0)) (sum_le_sum fun j _ =>
      anti _ _ (q0 i) _ ((pow_le_pow_right₀ q1.le (Nat.le_add_right ..)).trans (le_div_self (q0 _).le θ0 θ1))))
  simp only [sum_range_sub, sum_const, card_range, nsmul_eq_mul, Nat.cast_mul] at all hi
  have i' : (0 : ℝ) < i := Nat.cast_pos.2 i0
  linarith [mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity)).1 long) i', mul_lt_mul_of_pos_left small i']

variable {Ω : Lin} [Tensor Ω] {C : Class Ω} {N A N' A' : Ω.Sub Unit}

theorem of_sys_pow (c : ∀ g {X : Ω.Sub Unit}, C X → C (perm g X)) (n : C N) (a : C A) {m : ℕ} (e : sys N' A' = sys N A ^ m) :
    C N' ∧ C A' ∧ (N = ⊤ → N' = ⊤) ∧ (A = ⊥ → A' = ⊥) := by
  induction m generalizing N' A' with
  | zero =>
    obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 (e.trans (pow_zero _)).symm
    simpa using ⟨C.top, C.bot⟩
  | succ m i =>
    obtain ⟨S, s, on, oa⟩ := Sys.exists_sites N A
    obtain ⟨M, B, T, -, d, om, ob, f⟩ := (sys N A ^ m).exists_off s
    obtain ⟨x, y, u, w⟩ := i f
    rw [pow_succ', ← f, sys_mul_of_disjoint d on oa om ob] at e
    obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e.symm
    exact ⟨c g (C.inf n x), c g (C.sup a y), fun h => by simp [h, u h], fun h => by simp [h, w h]⟩

end SteinbergRankThree.Fractions
