import Gln.GaussianModel.Foundations.Laurent.Dirichlet.Riesz
import Gln.GaussianModel.Foundations.Laurent.Clifford.Defs

noncomputable section
namespace GaussianFoundations.Laurent.Dirichlet
open Set Function Filter Topology MeasureTheory Matrix

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] {ν : Measure G} (ρ : Irrep G)

@[local fun_prop] theorem continuous_rep {G : Type} [Group G] [TopologicalSpace G] (ρ : Irrep G) : Continuous ρ.hom := ρ.continuous

def fourier (ν : Measure G) : ℂ := ∫ x, (ρ.hom x).trace / ρ.dim ∂ν

namespace Central
variable (h : Central ν)
include h

theorem integrable {E : Type} [NormedAddCommGroup E] {f : G → E} (c : Continuous f := by fun_prop) : Integrable f ν :=
  have := h.1; c.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem continuous {f : G → ℝ} (c : Continuous f) : Continuous fun g => ∫ x, f (x * g) ∂ν := by
  have := h.1
  simpa using continuous_parametric_integral_of_continuous (μ := ν) (f := fun g x => f (x * g)) (by fun_prop) isCompact_univ

theorem schur (M) : ∫ x, (M * ρ.hom x).trace ∂ν = fourier ρ ν * M.trace := by
  let A := Matrix.of fun i j => ∫ x, ρ.hom x i j ∂ν
  have e (M) : ∫ x, (M * ρ.hom x).trace ∂ν = (M * A).trace := by
    have k (i j) := (h.integrable (ρ.continuous.matrix_elem j i)).const_mul (M i j)
    simp only [trace, diag, Matrix.mul_apply]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => k i j]
    simp only [integral_finsetSum _ fun j _ => k _ j, integral_const_mul]; rfl
  obtain ⟨c, k⟩ := ρ.schur A fun g => ext_iff_trace_mul_left.2 fun M => by
    rw [← mul_assoc, ← mul_assoc, trace_mul_cycle, ← e, ← e]
    conv_lhs => rw [← h.conj g, integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
    congr! 2 with x
    rw [← trace_mul_cycle]; simp only [mul_assoc, ← map_mul]; simp
  have := ρ.dim_pos.ne'
  have one := e 1
  simp only [one_mul] at one
  simp [fourier, integral_div, e, one, k, this]

theorem mean (M g) : ∫ x, (M * ρ.hom (x * g)).trace.re ∂ν = (fourier ρ ν • M * ρ.hom g).trace.re := by
  refine (integral_re (𝕜 := ℂ) (f := fun x => (M * ρ.hom (x * g)).trace) h.integrable).trans (congrArg Complex.re ?_)
  simp [← mul_assoc, trace_mul_comm _ (ρ.hom g), h.schur]

theorem norm_le : ‖fourier ρ ν‖ ≤ 1 := by
  have := h.1
  refine (norm_integral_le_of_norm_le_const (C := 1) (.of_forall fun x => ?_)).trans (by simp)
  rw [norm_div]
  exact div_le_one_of_le₀ ((norm_sum_le_of_le _ fun i _ => entry_norm_bound_of_unitary
    (mem_unitaryGroup_iff.2 (by rw [ρ.star_eq, ← map_mul]; simp)) i i).trans (by simp)) (by simp)

end Central

theorem exists_small (z : Subgroup.center G = ⊥) {U : Set G} (n : U ∈ 𝓝 1) :
    ∃ V ∈ 𝓝 (1 : G), IsOpen V ∧ ∀ g, (∀ k, ∃ x, x * g ∈ V ∧ k * x * k⁻¹ * g ∈ V) → ∀ x, x * g ∈ V → x ∈ U := by
  have : ∀ᶠ V in (𝓝 (1 : G)).smallSets ×ˢ 𝓝ˢ (univ : Set G), (∀ k, ∃ x, x * V.2 ∈ V.1 ∧ k * x * k⁻¹ * V.2 ∈ V.1) → ∀ x, x * V.2 ∈ V.1 → x ∈ U := by
    refine isCompact_univ.mem_prod_nhdsSet_of_forall fun g _ => ?_
    obtain ⟨W, w, h⟩ : ∃ W ∈ 𝓝 g⁻¹, (∀ k, ∃ x ∈ W, k * x * k⁻¹ ∈ W) → W ⊆ U := by
      by_cases e : g⁻¹ = 1; · exact ⟨U, e ▸ n, by simp⟩
      obtain ⟨k, e⟩ : ∃ k, k * g⁻¹ * k⁻¹ ≠ g⁻¹ := by
        simpa only [← Subgroup.mem_bot, ← z, Subgroup.mem_center_iff, not_forall, ← mul_inv_eq_iff_eq_mul] using e
      obtain ⟨A, B, a, b, d⟩ := t2_separation_nhds e
      exact ⟨(k * · * k⁻¹) ⁻¹' A ∩ B, inter_mem (ContinuousAt.preimage_mem_nhds (by fun_prop) a) b,
        fun h => (h k).elim fun _ m => (d.notMem_of_mem_left m.1.1 m.2.2).elim⟩
    have : ∀ᶠ v : G × G in 𝓝 (1, g), v.1 * v.2⁻¹ ∈ W := ContinuousAt.eventually_mem (by fun_prop) (by simpa)
    obtain ⟨A, a, B, b, s⟩ := mem_nhds_prod_iff.1 this
    filter_upwards [(eventually_smallSets_subset.2 a).prod_mk b] with V ⟨i, j⟩ k x m
    have {x} (m : x * V.2 ∈ V.1) : x ∈ W := by simpa using s (a := (_, _)) ⟨i m, j⟩
    exact h (fun c => (k c).imp fun _ => And.imp this this) (this m)
  obtain ⟨V, ⟨m, o⟩, h⟩ := (nhds_basis_opens _).smallSets.eventually_iff.1 this.curry
  exact ⟨V, o.mem_nhds m, o, fun g => (h (mem_powerset .rfl)).self_of_nhdsSet g trivial⟩

open Complex in
theorem exists_exponent (κ : ℕ → ℕ → ℂ) (mul : ∀ {n m k}, 0 < k → k < m → m < n → κ n k = κ n m * κ m k)
    (scale : ∀ {c n m}, 0 < c → 0 < m → m < n → κ (c * n) (c * m) = κ n m) {N : ℕ}
    (near : ∀ {n m}, 0 < m → m < n → N * n < (N + 1) * m → ‖κ n m - 1‖ ≤ 1 / 2) : ∃ j : ℂ, ∀ {n m}, 0 < m → m < n → κ n m = n ^ (-j) * m ^ j := by
  let L (n) := ∑ i ∈ .range n, log (κ (i + 1) i)
  have succ (n) : L (n + 1) = L n + log (κ (n + 1) n) := Finset.sum_range_succ ..
  have half {z : ℂ} (h : ‖z - 1‖ ≤ 1 / 2) : z ≠ 0 ∧ |arg z| < Real.pi / 2 ∧ ‖log z‖ ≤ 1 := by
    have := (abs_le.1 ((abs_re_le_norm _).trans h)).1
    have l := norm_log_one_add_half_le_self h
    rw [add_sub_cancel] at l; rw [sub_re, one_re] at this
    exact ⟨ne_zero_of_re_pos (by linarith), abs_arg_lt_pi_div_two_iff.2 (.inl (by linarith)), by linarith⟩
  have chain {n m} (i : N < m) (l : m < n) : κ n m = exp (L n - L m) ∧ (N * n < (N + 1) * m → L n - L m = log (κ n m)) := by
    have step {n} (l : m ≤ n) := half (near (n := n + 1) (m := n) (by omega) (by omega) (by linarith))
    induction n, l using Nat.le_induction with
    | base => simp [succ, exp_log (step le_rfl).1]
    | succ n l h =>
      have s := step (n := n) (by omega)
      rw [mul (by omega) l n.lt_add_one, succ, add_sub_right_comm, add_comm (_ - _), exp_add, exp_log s.1, ← h.1]
      refine ⟨rfl, fun k => ?_⟩
      have t := half (near (by omega) l (by linarith))
      rw [h.2 (by linarith), log_mul s.1 t.1]; constructor <;> linarith [abs_lt.1 s.2.1, abs_lt.1 t.2.1]
  obtain ⟨M, rfl'⟩ : ∃ M, M = N + 1 := ⟨_, rfl⟩
  have pos : 0 < M := by omega
  have ratio : (1 : ℝ) < (M + 1) / M := by rw [one_lt_div (by positivity)]; simp
  have ln {n m : ℕ} (i : 0 < m) (j : 0 < n) : log n - log m = Real.log (n / m) := by rw [Real.log_div (by positivity) (by positivity)]; simp
  obtain ⟨j, e⟩ : ∃ j, j * (log ↑(M + 1) - log M) = L M - L (M + 1) :=
    ⟨_, div_mul_cancel₀ _ (by rw [ln pos M.add_one_pos]; exact_mod_cast (Real.log_pos ratio).ne')⟩
  let K (n : ℕ) := L n + j * log n - (L M + j * log M)
  have add {c n} (p : 0 < c) (l : M ≤ n) : K (c * n) = K (c * M) + K n := by
    have lg {n : ℕ} (l : 0 < n) : log ↑(c * n) = log c + log n := by simpa using log_ofReal_mul (r := c) (x := n) (by simpa) (by simp; omega)
    suffices L (c * n) - L n = L (c * M) - L M by simp only [K, lg pos, lg (pos.trans_le l)]; linear_combination this
    induction n, l using Nat.le_induction with
    | base => rfl
    | succ n l h =>
      have := (chain (n := c * (n + 1)) (m := c * n) (by nlinarith) (by linarith)).2 (by nlinarith)
      rw [scale p (by omega) (by omega)] at this; linear_combination this + h - succ n
  have pow {c} (p : 0 < c) (k : ℕ) : K (c ^ k * M) = k * K (c * M) := by
    induction k with
    | zero => simp [K]
    | succ k h => rw [pow_succ', mul_assoc, add p (Nat.le_mul_of_pos_left _ (by positivity)), h]; push_cast; ring
  have small {n m} (i : M ≤ m) (l : m ≤ n) (k : M * n < (M + 1) * m) : ‖K n - K m‖ ≤ 1 + ‖j‖ * 2 := by
    obtain rfl | l := l.eq_or_lt; · simp; positivity
    have close : N * n < (N + 1) * m := by nlinarith
    have p : (0 : ℝ) < m := by simp; omega
    rw [show K n - K m = L n - L m + j * (log n - log m) by unfold K; ring, (chain (by omega) l).2 close, ln (by omega) (by omega)]
    refine norm_add_le_of_le (half (near (by omega) l close)).2.2 (norm_mul_le_of_le le_rfl ?_)
    rw [norm_real, Real.norm_of_nonneg (Real.log_nonneg ((one_le_div p).2 (mod_cast l.le)))]
    exact (Real.log_le_self (by positivity)).trans ((div_le_iff₀ p).2 (by norm_cast; nlinarith))
  have bound {c} (p : 0 < c) : ‖K (c * M)‖ ≤ 1 + ‖j‖ * 2 := by
    obtain ⟨k, a, b⟩ := exists_nat_pow_near (x := (c : ℝ)) (mod_cast p) ratio
    rw [div_pow, div_le_iff₀ (by positivity)] at a; rw [div_pow, lt_div_iff₀ (by positivity), pow_succ, pow_succ] at b
    norm_cast at a b
    have := small (m := (M + 1) ^ k * M) (n := c * (M ^ k * M)) (Nat.le_mul_of_pos_left _ (by positivity)) (by nlinarith) (by nlinarith)
    rwa [add p (Nat.le_mul_of_pos_left _ (by positivity)), pow pos, pow M.add_one_pos, mul_comm (M + 1), add pos (M.le_add_right 1),
      show K (M + 1) = 0 by unfold K; linear_combination e, add_zero, add_sub_cancel_right] at this
  have zero {c} (p : 0 < c) : K (c * M) = 0 := norm_le_zero_iff.1 <| le_of_multiples (1 + ‖j‖ * 2) fun k => by simpa [pow p] using bound (pow_pos p k)
  refine ⟨j, fun {n m} p l => ?_⟩
  have q := p.trans l
  have := ln (mul_pos p pos) (mul_pos q pos)
  rw [Nat.cast_mul (α := ℝ), Nat.cast_mul (α := ℝ), mul_div_mul_right _ _ (by positivity), ← ln p q] at this
  rw [← scale pos p l, (chain (by nlinarith) (by gcongr)).1, cpow_def_of_ne_zero (by simp; omega), cpow_def_of_ne_zero (by simp; omega), ← exp_add,
    mul_comm M, mul_comm M]
  congr 1; linear_combination (norm := (unfold K; ring)) zero q - zero p - j * this

end GaussianFoundations.Laurent.Dirichlet
