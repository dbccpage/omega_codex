import Gln.GaussianModel.RankTwo.Square.Defs
import Gln.GaussianModel.RankTwo.Square.Tilings

noncomputable section
namespace RankTwoForms.Square.Moderate
open Filter Topology MeasureTheory Set Real

def Poly (b : ℝ → ℝ) : Prop := ∃ C : ℕ, ∀ H ≥ (2 : ℝ), |b H| ≤ H ^ C

namespace Poly
variable {a b : ℝ → ℝ}

theorem id : Poly fun H => H := ⟨1, fun H h => by rw [abs_of_nonneg (by linarith), pow_one]⟩

theorem const (c : ℝ) : Poly fun _ => c :=
  (pow_unbounded_of_one_lt |c| one_lt_two).imp fun _ l _ h => l.le.trans (by gcongr)

theorem mul : Poly a → Poly b → Poly fun H => a H * b H := fun ⟨C, x⟩ ⟨D, y⟩ =>
  ⟨C + D, fun H h => by rw [abs_mul, pow_add]; exact mul_le_mul (x H h) (y H h) (abs_nonneg _) (by positivity)⟩

theorem add : Poly a → Poly b → Poly fun H => a H + b H := fun ⟨C, x⟩ ⟨D, y⟩ => ⟨C + D + 1, fun H h => by
  have c : H ^ C ≤ H ^ (C + D) := pow_le_pow_right₀ (by linarith) (by omega)
  have d : H ^ D ≤ H ^ (C + D) := pow_le_pow_right₀ (by linarith) (by omega)
  rw [pow_succ]; nlinarith [x H h, y H h, abs_add_le (a H) (b H), abs_nonneg (a H)]⟩

theorem pow (x : Poly a) (n : ℕ) : Poly fun H => a H ^ n := by
  induction n with
  | zero => simpa using const 1
  | succ n h => exact h.mul x

macro "poly" : tactic => `(tactic| repeat' with_reducible first
  | exact Poly.const _ | exact Poly.id | apply Poly.add | apply Poly.mul | apply Poly.pow)

end Poly

theorem exists_pow (b : ℝ → ℝ) (h : Poly b := by poly) : ∃ C : ℕ, ∀ H ≥ (2 : ℝ), b H ≤ H ^ C :=
  h.imp fun _ x H l => (le_abs_self _).trans (x H l)

variable {ℓ ε c : ℝ} {ξ σ t : Posn} {n : ℕ} {f g : Posn → ℝ}

theorem exists_net {R M : ℝ} (r : 0 ≤ R) (m : 0 < M) (a : ℝ) : ∃ s : Finset ℝ, s.card ≤ R * M + 1 ∧ (∀ y ∈ s, y ∈ Icc a (a + R)) ∧
    ∀ x ∈ Icc a (a + R), ∃ y ∈ s, y ≤ x ∧ x ≤ y + M⁻¹ := by
  refine ⟨(Finset.range (⌊R * M⌋₊ + 1)).image fun j : ℕ => a + j / M, ?_, ?_, fun x h => ?_⟩
  · grw [Finset.card_image_le]; simpa using Nat.floor_le (by positivity)
  · refine Finset.forall_mem_image.2 fun j h => ⟨le_add_of_nonneg_right (by positivity), ?_⟩
    gcongr; rw [div_le_iff₀ m, ← Nat.le_floor_iff (by positivity)]; exact Finset.mem_range_succ_iff.1 h
  · have p : 0 ≤ x - a := by linarith [h.1]
    refine ⟨_, Finset.mem_image_of_mem _ (a := ⌊(x - a) * M⌋₊) (Finset.mem_range_succ_iff.2 (by gcongr; linarith [h.2])), ?_, ?_⟩
    · linarith [(div_le_iff₀ m).2 (Nat.floor_le (mul_nonneg p m.le))]
    · have := (le_div_iff₀ m).2 (Nat.lt_floor_add_one ((x - a) * M)).le
      rw [add_div, one_div] at this; linarith

theorem volOf_add_le {a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) : volOf (a + b) ≤ volOf a + boxDim * b := by
  obtain rfl | p := p.eq_or_lt
  · simpa using (volOf_le q).trans (le_mul_of_one_le_left q (Nat.one_le_cast.2 (show 1 ≤ boxDim by simp)))
  have k : (a / (a + b)) ^ boxDim * volOf (a + b) ≤ volOf a := by
    have := volOf_mul_le p.le ((one_le_div p).2 (le_add_of_nonneg_right q))
    rwa [div_mul_cancel₀ _ p.ne', ← inv_mul_le_iff₀ (by positivity), ← inv_pow, inv_div] at this
  have z := volOf_nonneg (add_nonneg p.le q)
  grw [← one_add_mul_sub_le_pow (le_trans (by simp) (show 0 ≤ a / (a + b) by positivity)), show a / (a + b) - 1 = -(b / (a + b)) by field] at k
  have : boxDim * (b / (a + b) * volOf (a + b)) ≤ boxDim * b := by grw [volOf_le (by positivity), div_mul_cancel₀ _ (by positivity)]
  linarith

theorem two_le_boxDim : (2 : ℝ) ≤ boxDim := by have := rayNum_pos; norm_cast; unfold boxDim; omega

theorem exists_fine {a : ℝ} (l : 1 ≤ a) : ∃ ℓ > 0, 2 * sideOf ℓ ≤ exp (-a) ∧ log (2 / ℓ) ≤ 6 * boxDim * a ∧ ∃ n, ∃ z : Fin n → Posn, Tiling 1 ℓ z := by
  obtain ⟨m, lo, hi⟩ : ∃ m : ℕ, 2 * exp a ≤ m ∧ m ≤ 2 * (2 * exp a) := ⟨_, Nat.le_ceil _, Nat.ceil_le_two_mul (by linarith [add_one_le_exp a])⟩
  have o : (2 : ℝ) ≤ m := by linarith [add_one_le_exp a]
  have p : 0 < (m : ℝ)⁻¹ := by positivity
  have v := volOf_pos p
  refine ⟨_, v, ?_, ?_, _, exists_tiling_one (mod_cast o)⟩
  · grw [sideOf_volOf p.le, ← lo, exp_neg]; field_simp; rfl
  have two : log 2 ≤ a := by linarith [log_le_sub_one_of_pos two_pos]
  grw [← pow_le_volOf p.le (inv_le_one_of_one_le₀ (by linarith)), inv_pow, div_inv_eq_mul, hi]; simp (disch := positivity) only [log_mul, log_pow, log_exp]; grw [two]
  nlinarith [two_le_boxDim]

theorem sideOf_le_inv {H : ℝ} {C} (o : 1 ≤ H) (l : ℓ ≤ (H ^ C)⁻¹) (c : boxDim ≤ C) : sideOf ℓ ≤ H⁻¹ :=
  sideOf_le (by positivity) (inv_le_one_of_one_le₀ o) (by grw [l, inv_pow]; gcongr)

def nearBox (ξ : Posn) (ℓ : ℝ) : Set Posn := {σ | ξ.1 ≤ σ.1 ∧ ‖σ - ξ‖ ≤ sideOf ℓ}

theorem boxAt_subset_nearBox : boxAt ξ ℓ ⊆ nearBox ξ ℓ := fun _ m => ⟨m.1.1.le, (norm_lt_of_mem_boxAt m).le⟩
theorem nearBox_subset : nearBox ξ ℓ ⊆ Metric.closedBall ξ (sideOf ℓ) := fun _ m => mem_closedBall_iff_norm.2 m.2
theorem fst_le_of_nearBox (m : σ ∈ nearBox ξ ℓ) : σ.1 ≤ ξ.1 + sideOf ℓ := sub_le_iff_le_add'.1 ((le_abs_self _).trans ((Posn.abs_fst_le (σ - ξ)).trans m.2))

abbrev piece (ℓ : ℝ) (n : ℕ) : ℝ := ℓ / n ^ (datum.d + 1)

theorem piece_le (l : 0 ≤ ℓ) (p : 0 < n) : piece ℓ n ≤ ℓ / n := by unfold piece; gcongr; exact le_self_pow₀ (mod_cast p) (by simp)

theorem tendsto_piece (l : 0 < ℓ) : Tendsto (piece ℓ) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨((tendsto_pow_atTop (by simp)).comp tendsto_natCast_atTop_atTop).const_div_atTop ℓ,
    (eventually_gt_atTop 0).mono fun _ _ => mem_Ioi.2 (by positivity)⟩

open scoped Classical in
def node (n : ℕ) (ℓ : ℝ) : Fin (n ^ (datum.d + 1)) → Posn := if h : (0 < ℓ ∧ sideOf ℓ ≤ 2⁻¹) ∧ 0 < n then (exists_tiling h.1.1 h.1.2 h.2).choose else 0

theorem tiling_node (l : 0 < ℓ ∧ sideOf ℓ ≤ 2⁻¹) (p : 0 < n) : Tiling ℓ (piece ℓ n) (node n ℓ) := by
  rw [node, dite_eq_left ⟨l, p⟩]; exact (exists_tiling l.1 l.2 p).choose_spec

def avg (n : ℕ) (ξ : Posn) (ℓ : ℝ) (g : Posn → ℝ) : ℝ := (∑ j, g (ξ + node n ℓ j)) / n ^ (datum.d + 1)

def mean (ξ : Posn) (ℓ : ℝ) (g : Posn → ℝ) : ℝ := (∫ σ in boxAt ξ ℓ, g σ) / ℓ

theorem node_mem (j) : ξ + node n ℓ j ∈ nearBox ξ ℓ := by
  by_cases h : (0 < ℓ ∧ sideOf ℓ ≤ 2⁻¹) ∧ 0 < n
  · have t := tiling_node h.1 h.2
    exact ⟨le_add_of_nonneg_right (t.fst_nonneg j), by grw [add_sub_cancel_left, t.norm_le]; simp [sideOf_nonneg]⟩
  · rw [node, dite_eq_right h]; simp [nearBox, sideOf_nonneg]

theorem avg_mono (h : ∀ σ ∈ nearBox ξ ℓ, f σ ≤ g σ) : avg n ξ ℓ f ≤ avg n ξ ℓ g := by
  unfold avg; gcongr with j; exact h _ (node_mem j)

theorem avg_add : avg n ξ ℓ (fun σ => f σ + g σ) = avg n ξ ℓ f + avg n ξ ℓ g := by simp [avg, Finset.sum_add_distrib, add_div]
theorem avg_sub : avg n ξ ℓ (fun σ => f σ - g σ) = avg n ξ ℓ f - avg n ξ ℓ g := by simp [avg, sub_div]
theorem avg_mul : avg n ξ ℓ (fun σ => c * g σ) = c * avg n ξ ℓ g := by simp only [avg, ← Finset.mul_sum, mul_div_assoc]
theorem avg_const (p : 0 < n) : avg n ξ ℓ (fun _ => c) = c := by simp [avg, p.ne']
theorem avg_shift : avg n (ξ + t) ℓ g = avg n ξ ℓ fun σ => g (σ + t) := by simp only [avg, add_right_comm]

theorem abs_avg_le (h : ∀ σ ∈ nearBox ξ ℓ, |f σ| ≤ g σ) : |avg n ξ ℓ f| ≤ avg n ξ ℓ g := by
  refine le_trans ?_ (avg_mono h)
  rw [avg, abs_div, abs_pow, Nat.abs_cast, avg]; gcongr; exact Finset.abs_sum_le_sum_abs ..

theorem mean_shift : mean (ξ + t) ℓ g = mean ξ ℓ fun σ => g (σ + t) := by simp only [mean, integral_boxAt_add]

theorem mean_add (a : Continuous f) (b : Continuous g) : mean ξ ℓ (fun σ => f σ + g σ) = mean ξ ℓ f + mean ξ ℓ g := by
  simp only [mean, integral_add a.integrableOn_boxAt b.integrableOn_boxAt, add_div]
theorem mean_sub (a : Continuous f) (b : Continuous g) : mean ξ ℓ (fun σ => f σ - g σ) = mean ξ ℓ f - mean ξ ℓ g := by
  simp only [mean, integral_sub a.integrableOn_boxAt b.integrableOn_boxAt, sub_div]
theorem mean_mul : mean ξ ℓ (fun σ => c * g σ) = c * mean ξ ℓ g := by simp [mean, integral_const_mul, mul_div_assoc]
theorem mean_const (l : 0 < ℓ) : mean ξ ℓ (fun _ => c) = c := by simp [mean, l.le, l.ne']
theorem integral_eq_mean (l : 0 < ℓ) : ∫ σ in boxAt ξ ℓ, g σ = ℓ * mean ξ ℓ g := (mul_div_cancel₀ _ l.ne').symm

theorem mean_mono (l : 0 < ℓ) (ξ) (h : ∀ σ ∈ nearBox ξ ℓ, f σ ≤ g σ) (a : Continuous f := by fun_prop) (b : Continuous g := by fun_prop) :
    mean ξ ℓ f ≤ mean ξ ℓ g :=
  div_le_div_of_nonneg_right (setIntegral_mono_on a.integrableOn_boxAt b.integrableOn_boxAt measurableSet_boxAt fun _ m => h _ (boxAt_subset_nearBox m)) l.le

theorem avg_mean (l : 0 < ℓ ∧ sideOf ℓ ≤ 2⁻¹) (p : 0 < n) (k : Continuous g) : avg n ξ ℓ (mean · (piece ℓ n) g) = mean ξ ℓ g := by
  simp only [avg, mean]; rw [← Finset.sum_div, ← (tiling_node l p).integral_eq k.integrableOn_boxAt, div_div, div_mul_cancel₀ _ (by positivity)]

theorem abs_mean_sub (l : 0 < ℓ) (k : Continuous g) (h : ∀ σ ∈ nearBox ξ ℓ, |g σ - c| ≤ ε) : |mean ξ ℓ g - c| ≤ ε := by
  rw [← mean_const (ξ := ξ) (c := c) l, ← mean_sub k continuous_const, abs_le]
  exact ⟨(mean_const l).ge.trans (mean_mono l ξ fun σ m => (abs_le.1 (h σ m)).1), (mean_mono l ξ fun σ m => (abs_le.1 (h σ m)).2).trans (mean_const l).le⟩

theorem tendsto_avg (l : 0 < ℓ ∧ sideOf ℓ ≤ 2⁻¹) (k : Continuous g) (ξ) : Tendsto (avg · ξ ℓ g) atTop (𝓝 (mean ξ ℓ g)) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ?_
  obtain ⟨δ, d, h⟩ := Metric.uniformContinuousOn_iff_le.1 ((isCompact_closedBall ξ (1 + sideOf ℓ)).uniformContinuousOn_of_continuous k.continuousOn) ε e
  filter_upwards [tendsto_sideOf.comp (tendsto_piece l.1) (Ioc_mem_nhdsGT (lt_min d one_pos)), eventually_gt_atTop 0] with n ⟨_, s⟩ p
  have := l.1
  rw [Function.comp_apply, le_min_iff] at s
  rw [Metric.mem_closedBall', Real.dist_eq, ← avg_mean l p k, ← avg_sub]
  refine (abs_avg_le fun σ m => abs_mean_sub (by positivity) k fun τ t => ?_).trans (avg_const p).le
  have m := Metric.mem_closedBall.1 (nearBox_subset m); have t := Metric.mem_closedBall.1 (nearBox_subset t)
  exact h _ ((dist_triangle τ σ ξ).trans (by linarith)) _ (m.trans (by simp)) (t.trans s.1)

end RankTwoForms.Square.Moderate
