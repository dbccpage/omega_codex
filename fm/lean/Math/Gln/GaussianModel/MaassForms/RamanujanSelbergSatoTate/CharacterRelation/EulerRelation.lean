import Gln.GaussianModel.MaassForms.RamanujanSelbergSatoTate.Statement
import Gln.GaussianModel.MaassForms.RamanujanSelbergSatoTate.CharacterRelation.Order
import Gln.GaussianModel.MaassForms.RamanujanSelbergSatoTate.CharacterRelation.Character
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

noncomputable section
namespace Maass.Further.Relation
open Filter Topology Complex Finset Statement

variable {N m p : ℕ} {a : ℕ → ℂ} {z w s : ℂ}

theorem satake_mul (c : ℂ) : satake c * (c - satake c) = 1 := by
  have : ((c ^ 2 - 4) ^ (1 / 2 : ℂ)) ^ 2 = c ^ 2 - 4 := by simp
  unfold satake
  linear_combination -this / 4

theorem satake_ne_zero (c : ℂ) : satake c ≠ 0 := left_ne_zero_of_mul_eq_one (satake_mul c)

theorem satake_add_inv (c : ℂ) : satake c + (satake c)⁻¹ = c := by
  rw [inv_eq_of_mul_eq_one_right (satake_mul c), add_sub_cancel]

theorem norm_satake (θ : ℝ) : ‖satake (2 * Real.cos θ)‖ = 1 := by
  have h := satake_mul (2 * Real.cos θ)
  generalize satake _ = z at h
  have e : exp (θ * I) * exp (-θ * I) = 1 := by simp [← exp_add]
  rw [ofReal_cos, two_cos] at h
  obtain k | k := mul_eq_zero.1 (show (z - exp (θ * I)) * (z - exp (-θ * I)) = 0 by linear_combination e - h) <;>
    simp [sub_eq_zero.1 k, norm_exp]

def logFactor (m : ℕ) (z w : ℂ) : ℂ := ∑ j ∈ range (m + 1), -log (1 - z ^ (m - 2 * j : ℤ) * w)

theorem hasSum_logFactor (h : ‖z‖ = 1) (k : ‖w‖ < 1) (m : ℕ) :
    HasSum (fun n : ℕ => character m (z ^ n) * (w ^ n / n)) (logFactor m z w) := by
  simp only [character, sum_mul]
  refine hasSum_sum fun j _ => ?_
  convert hasSum_taylorSeries_neg_log (z := z ^ (m - 2 * j : ℤ) * w) (by simpa [h]) using 2 with n
  rw [mul_pow, mul_div_assoc, ← zpow_natCast z, zpow_comm, zpow_natCast]

theorem norm_logFactor (h : ‖z‖ = 1) (k : ‖w‖ ≤ 1 / 2) (m : ℕ) : ‖logFactor m z w‖ ≤ (m + 1) * (3 / 2 * ‖w‖) := by
  refine (norm_sum_le_of_le (n := fun _ => 3 / 2 * ‖w‖) _ fun j _ => ?_).trans (by simp)
  simpa [h, ← sub_eq_add_neg] using norm_log_one_add_half_le_self (z := -(z ^ (m - 2 * j : ℤ) * w)) (by simpa [h] using k)

theorem one_sub_mem_slitPlane (h : ‖z‖ = 1) (k : ‖w‖ < 1) (j : ℤ) : 1 - z ^ j * w ∈ slitPlane :=
  mem_slitPlane_of_norm_lt_one (z := -(z ^ j * w)) (by simpa [h])

theorem differentiableAt_logFactor (h : ‖z‖ = 1) (k : ‖w‖ < 1) (m : ℕ) : DifferentiableAt ℂ (logFactor m z) w :=
  .fun_sum fun j _ => .fun_neg (.clog (by fun_prop) (one_sub_mem_slitPlane h k _))

theorem norm_cpow_le (h : p.Prime) (k : 1 ≤ s.re) : ‖(p : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
  have two : (2 : ℝ) ≤ p := mod_cast h.two_le
  rw [norm_natCast_cpow_of_pos h.pos, neg_re, Real.rpow_neg (by positivity), one_div]
  exact inv_anti₀ two_pos (two.trans (Real.self_le_rpow_of_one_le (by linarith) k))

theorem norm_cpow_lt (h : p.Prime) (k : 1 ≤ s.re) : ‖(p : ℂ) ^ (-s)‖ < 1 := (norm_cpow_le h k).trans_lt (by norm_num)

theorem norm_cpow_ne_one (h : p.Prime) (k : s.re ≠ 0) : ‖(p : ℂ) ^ (-s)‖ ≠ 1 := by
  rw [norm_natCast_cpow_of_pos h.pos, ← Real.rpow_zero p, Ne, Real.rpow_right_inj (mod_cast h.pos) (mod_cast h.ne_one)]
  simpa

theorem analyticAt_cpow (h : p.Prime) (s : ℂ) : AnalyticAt ℂ (fun s => (p : ℂ) ^ (-s)) s :=
  (differentiable_neg.const_cpow (.inl (mod_cast h.ne_zero))).analyticAt s

theorem differentiableAt_logarithm (h : p.Prime) (r : ‖z‖ = 1) (k : 1 ≤ s.re) (m : ℕ) :
    DifferentiableAt ℂ (fun s => logFactor m z (p ^ (-s))) s :=
  DifferentiableAt.comp (g := logFactor m z) s (differentiableAt_logFactor r (norm_cpow_lt h k) m) (analyticAt_cpow h s).differentiableAt

theorem symmetricFactor_eq : symmetricFactor a m s p = ∏ j ∈ range (m + 1), (1 - satake (a p) ^ (m - 2 * j : ℤ) * p ^ (-s))⁻¹ := by
  simp [symmetricFactor, cpow_neg, div_eq_mul_inv]

theorem exp_logFactor (h : p.Prime) (r : ‖satake (a p)‖ = 1) (k : 1 ≤ s.re) :
    exp (logFactor m (satake (a p)) (p ^ (-s))) = symmetricFactor a m s p := by
  rw [logFactor, exp_sum, symmetricFactor_eq]
  exact prod_congr rfl fun j _ => by rw [exp_neg, exp_log (slitPlane_ne_zero (one_sub_mem_slitPlane r (norm_cpow_lt h k) _))]

theorem meromorphic_factor (h : p.Prime) : Meromorphic fun s => symmetricFactor a m s p := fun s => by
  simp only [symmetricFactor_eq]
  exact .fun_prod fun j _ => (analyticAt_const.sub (analyticAt_const.mul (analyticAt_cpow h s))).meromorphicAt.inv

theorem hasOrder_factor (h : p.Prime) (r : ‖satake (a p)‖ = 1) (k : s.re ≠ 0) : HasOrder (fun s => symmetricFactor a m s p) s 0 := by
  have (j : ℤ) : HasOrder (fun s => 1 - satake (a p) ^ j * p ^ (-s)) s 0 :=
    .zero (analyticAt_const.sub (analyticAt_const.mul (analyticAt_cpow h s))) fun e =>
      norm_cpow_ne_one h k (by simpa [r] using congr(‖$((sub_eq_zero.1 e).symm)‖))
  simpa only [symmetricFactor_eq, neg_zero, sum_const_zero] using HasOrder.prod (T := range (m + 1)) fun j _ => (this (m - 2 * j)).inv

structure IsPower (N : ℕ) (a : ℕ → ℂ) (m : ℕ) (L : ℂ → ℂ) : Prop where
  meromorphic : Meromorphic L
  hasProd : ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → HasProd (fun p : Unramified N => symmetricFactor a m s p) (L s)

variable (r : ∀ p : Unramified N, ‖satake (a p)‖ = 1)
include r

theorem exists_logarithm (m : ℕ) : ∃ G : ℂ → ℂ, ∀ s : ℂ, 2 < s.re →
    AnalyticAt ℂ G s ∧ HasSum (fun p : Unramified N => logFactor m (satake (a p)) ((p : ℕ) ^ (-s))) (G s) := by
  have o : IsOpen {s : ℂ | 2 < s.re} := isOpen_lt continuous_const continuous_re
  have u : Summable fun p : Unramified N => (m + 1) * (3 / 2 * ((p : ℕ) : ℝ) ^ (-2 : ℝ)) :=
    (((Real.summable_nat_rpow.2 (by norm_num)).comp_injective Subtype.val_injective).mul_left _).mul_left _
  have b (p : Unramified N) (s : ℂ) (k : 2 < s.re) :
      ‖logFactor m (satake (a p)) ((p : ℕ) ^ (-s))‖ ≤ (m + 1) * (3 / 2 * ((p : ℕ) : ℝ) ^ (-2 : ℝ)) := by
    refine (norm_logFactor (r p) (norm_cpow_le p.2.1 (by linarith)) m).trans ?_
    rw [norm_natCast_cpow_of_pos p.2.1.pos, neg_re]
    gcongr
    exact mod_cast p.2.1.one_le
  refine ⟨_, fun s k => ⟨(differentiableOn_tsum_of_summable_norm u (fun p s (k : 2 < s.re) => ?_) o b).analyticAt (o.mem_nhds k),
    (u.of_norm_bounded fun p => b p s k).hasSum⟩⟩
  exact (differentiableAt_logarithm p.2.1 (r p) (by linarith) m).differentiableWithinAt

theorem sum_orders_powers {T : Finset ℕ} {L : ℕ → ℂ → ℂ} {c : ℕ → ℂ} (h : ∀ m ∈ T, IsPower N a m (L m))
    (rel : ∀ᶠ p : Unramified N in cofinite, ∀ k : ℕ, ∑ m ∈ T, c m * character m (satake (a p) ^ k) = 0) (k : s.re ≠ 0) :
    ∃ n : ℕ → ℤ, (∀ m ∈ T, meromorphicOrderAt (L m) s = n m) ∧ ∑ m ∈ T, c m * n m = 0 := by
  choose G g using exists_logarithm r
  let S := (eventually_cofinite.1 rel).toFinset
  let l (m : ℕ) (p : Unramified N) (s : ℂ) := logFactor m (satake (a p)) ((p : ℕ) ^ (-s))
  obtain ⟨σ, two, prod⟩ : ∃ σ : ℝ, 2 ≤ σ ∧ ∀ m ∈ T, ∀ s : ℂ, σ < s.re → HasProd (fun p : Unramified N => symmetricFactor a m s p) (L m s) := by
    refine ((eventually_ge_atTop 2).and (T.eventually_all.2 fun m i => ?_)).exists
    obtain ⟨σ, e⟩ := (h m i).hasProd
    exact (eventually_ge_atTop σ).mono fun τ le s lt => e s (le.trans_lt lt)
  have near : ∀ᶠ s : ℂ in 𝓝 (σ + 1), σ < s.re := continuous_re.continuousAt.eventually_const_lt (by simp)
  obtain ⟨n, o, e⟩ := by
    refine sum_orders (T := T) (c := c) (x := σ + 1) (F := fun m s => L m s / ∏ p ∈ S, symmetricFactor a m s p)
      (G := fun m s => G m s - ∑ p ∈ S, l m p s) (fun m i s => ((h m i).1 s).div (.fun_prod fun p _ => meromorphic_factor p.2.1 s))
      (fun m _ => ?_) (fun m i => ?_) ?_ s
    · refine (g m _ (two.trans_lt near.self_of_nhds)).1.sub (analyticAt_iff_eventually_differentiableAt.2 (near.mono fun s k => ?_))
      exact .fun_sum fun p _ => differentiableAt_logarithm p.2.1 (r p) (by linarith) m
    · filter_upwards [near] with s k
      have e (p : Unramified N) : exp (l m p s) = _ := exp_logFactor p.2.1 (r p) (by linarith)
      have := (prod m i s k).unique ((g m s (by linarith)).2.cexp.congr_fun fun p => (e p).symm)
      simp only [exp_sub, exp_sum, e, this]
    · filter_upwards [near] with s k
      have z (p) (n : p ∉ S) : ∑ m ∈ T, c m * l m p s = 0 := by
        simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at n
        refine (hasSum_sum fun m _ => (hasSum_logFactor (r p) (norm_cpow_lt p.2.1 (by linarith)) m).mul_left (c m)).unique ?_
        simp only [← mul_assoc, ← sum_mul, n, zero_mul, hasSum_zero]
      have := (hasSum_sum fun m (_ : m ∈ T) => (g m s (by linarith)).2.mul_left (c m)).unique (hasSum_sum_of_ne_finset_zero z)
      simp only [mul_sub, sum_sub_distrib, this, mul_sum]
      exact sub_eq_zero.2 sum_comm
  refine ⟨n, fun m i => ?_, e⟩
  rw [← (HasOrder.prod (T := S) fun p _ => hasOrder_factor (m := m) p.2.1 (r p) k).order_div ((h m i).1 s), (o m i).eq]
  simp

end Maass.Further.Relation
