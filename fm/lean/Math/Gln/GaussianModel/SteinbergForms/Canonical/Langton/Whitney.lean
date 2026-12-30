import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Rify

noncomputable section
namespace SteinbergForms.Canonical.Langton
open Finset Polynomial Filter Topology

variable {n N : ℕ} {δ : ℝ}

def alt (n : ℕ) (f : ℕ → ℝ) : ℝ := ∑ j ∈ range (n + 1), (-1) ^ j * (n.choose j * f j)

theorem abs_alt_reflect {f g : ℕ → ℝ} (h : ∀ j ≤ n, f j = g (n - j)) : |alt n f| = |alt n g| := by
  have : alt n g = (-1) ^ n * alt n f := by
    rw [alt, ← sum_flip, alt, mul_sum]; refine sum_congr rfl fun j m => ?_
    have l := mem_range_succ_iff.1 m
    simp [h j l, Nat.choose_symm l, pow_sub₀, l, ← inv_pow, mul_assoc]
  simp [this]

theorem alt_sub {P : ℝ[X]} (d : P.natDegree < n) (f : ℕ → ℝ) (y t : ℝ) : alt n (fun j => f j - P.eval (y + j * t)) = alt n f := by
  have := congrFun (fwdDiff_iter_eq_zero_of_degree_lt (P := P.comp (C t * X + C y)) (n := n) (by grw [natDegree_comp, natDegree_linear_le]; simpa)) 0
  rw [fwdDiff_iter_eq_sum_shift] at this
  simp only [alt, mul_sub, sum_sub_distrib, sub_eq_self]
  refine .trans ?_ (mul_eq_zero_of_right ((-1) ^ n) this)
  rw [mul_sum]; refine sum_congr rfl fun j m => ?_
  simp [pow_sub₀, mem_range_succ_iff.1 m, ← inv_pow, ← mul_assoc, ← mul_pow, add_comm, mul_comm t]

theorem abs_le_of_alt {f : ℕ → ℝ} (p : 0 ≤ δ) (a : ∀ k < n, |f k| ≤ δ) (b : ∀ k, k + n ≤ N → |alt n fun j => f (k + j)| ≤ δ) :
    ∀ k ≤ N, |f k| ≤ (2 ^ n + 1) ^ (N + 1) * δ := by
  suffices ∀ M ≤ N + 1, ∀ k < M, |f k| ≤ (2 ^ n + 1) ^ M * δ from fun k l => this _ le_rfl k (by omega)
  have o M : δ ≤ (2 ^ n + 1) ^ M * δ := le_mul_of_one_le_left p (one_le_pow₀ (by simp))
  intro M; induction M with
  | zero => simp
  | succ M r =>
    intro l k u
    obtain h | h := lt_or_ge k n; exact (a k h).trans (o _)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    have x := b k (by omega)
    have y : |∑ j ∈ range n, (-1) ^ j * (n.choose j * f (k + j))| ≤ (∑ j ∈ range (n + 1), n.choose j : ℕ) * ((2 ^ n + 1) ^ M * δ) := by
      grw [abs_sum_le_sum_abs, sum_range_succ, ← Nat.le_add_right _ (n.choose n), Nat.cast_sum, sum_mul]
      gcongr with j m; simp at m ⊢; grw [r (by omega) _ (by omega)]
    rw [alt, sum_range_succ_comm] at x
    replace x := (abs_sub_abs_le_abs_add ..).trans x
    rw [Nat.sum_range_choose] at y; simp at x y; rw [pow_succ]; linarith [o M]

def lag (n j : ℕ) : ℝ[X] := Lagrange.basis (range n) Nat.cast j
theorem natDegree_lagrangeBasis_lt {j} (m : j ∈ range n) : (lag n j).natDegree < n := by rw [lag, Lagrange.natDegree_basis Nat.cast_injective.injOn m]; grind

def interp (n : ℕ) (f : ℕ → ℝ) : ℝ[X] := Lagrange.interpolate (range n) Nat.cast f
theorem eval_interp (f x) : (interp n f).eval x = ∑ j ∈ range n, f j * (lag n j).eval x := by simp [interp, eval_finsetSum, lag]
theorem interp_node (f) {j : ℕ} (l : j < n) : (interp n f).eval ↑j = f j := Lagrange.eval_interpolate_at_node _ Nat.cast_injective.injOn (mem_range.2 l)

variable [NeZero n]

theorem natDegree_interp (f) : (interp n f).natDegree < n := by
  by_cases h : interp n f = 0; simp [h, NeZero.pos]
  exact (natDegree_lt_iff_degree_lt h).2 ((Lagrange.degree_interpolate_lt _ Nat.cast_injective.injOn).trans_eq (by simp))

variable (n) in
theorem exists_interp (N : ℕ) {K : ℕ} (z : 0 < K) (u : n * K ≤ N) : ∃ C : ℝ, ∀ (f : ℕ → ℝ) δ, 0 ≤ δ → (∀ k, k + n ≤ N → |alt n fun j => f (k + j)| ≤ δ) →
    ∀ k ≤ N, |f k - (interp n fun j => f (j * K)).eval (k / K : ℝ)| ≤ C * δ := by
  obtain ⟨M, b⟩ := ((Set.finite_Iic N).image fun k : ℕ => ∑ j ∈ range n, |(lag n j).eval (k / K : ℝ)|).bddAbove
  refine ⟨(2 ^ n + 1) ^ (N + 1) * (1 + M), fun f δ p h k l => ?_⟩
  have a := abs_le_of_alt (n := n) (f := fun k => f k - (interp n f).eval ↑k) p (fun k l => by simpa [interp_node _ l]) fun k l => by
    simpa [← alt_sub (natDegree_interp f) (fun j => f (k + j)) k 1] using h k l
  have e : (interp n f).comp (C (K : ℝ) * X + C 0) = interp n _ := Lagrange.eq_interpolate Nat.cast_injective.injOn
    (degree_le_natDegree.trans_lt (Nat.cast_lt.2 (by grw [natDegree_comp, natDegree_linear_le]; simp [natDegree_interp])))
  have : (interp n f).eval ↑k = (interp n fun j => (interp n f).eval ↑(j * K)).eval (k / K : ℝ) := by
    simpa [mul_div_cancel₀, z.ne', mul_comm] using congrArg (eval (k / K : ℝ)) e
  grw [abs_sub_le _ ((interp n f).eval ↑k), a k l, this, eval_interp _ (_ / _), eval_interp _ (_ / _), ← sum_sub_distrib, abs_sum_le_sum_abs, ← b ⟨k, l, rfl⟩,
    mul_right_comm _ _ δ, mul_one_add, mul_sum]
  gcongr with j m; grw [← sub_mul, abs_mul, abs_sub_comm, a _ (by grw [(mem_range.1 m).le, u])]

structure Smooth (n : ℕ) (a b δ : ℝ) (g : ℝ → ℝ) : Prop where
  bounded : ∃ M, ∀ x ∈ Set.Icc a b, |g x| ≤ M
  le (y t) : a ≤ y → 0 < t → y + n * t ≤ b → |alt n fun j => g (y + j * t)| ≤ δ

theorem Smooth.progression {a b g} (h : Smooth n a b δ g) (p : 0 ≤ δ) {y t} (u : y ∈ Set.Icc a b) (v : y + N * t ∈ Set.Icc a b) (k) (l : k + n ≤ N) :
    |alt n fun j => g (y + (k + j : ℕ) * t)| ≤ δ := by
  rify at l; have := k.cast_nonneg (α := ℝ)
  obtain z | rfl | z := lt_trichotomy t 0
  · refine (abs_alt_reflect fun j l => ?_).trans_le (h.le (y + (k + n) * t) (-t) (by nlinarith [v.1]) (by simpa) (by nlinarith [u.2]))
    push_cast [l]; ring_nf
  · rw [← alt_sub (P := C (g y)) (by simpa using NeZero.pos n) _ 0 0]; simpa [alt]
  · simpa [add_mul, add_assoc] using h.le (y + k * t) t (by nlinarith [u.1]) z (by nlinarith [v.2])

variable (n) in
theorem whitney {a b : ℝ} (l : a < b) : ∃ C : ℝ, ∀ g δ, 0 ≤ δ → Smooth n a b δ g → ∀ x ∈ Set.Icc a b,
    |g x - (interp n fun j => g (a + j * ((b - a) / n))).eval ((x - a) / ((b - a) / n))| ≤ C * δ := by
  have o : (0 : ℝ) < n := by simp [NeZero.pos]
  obtain ⟨w, z, rfl⟩ : ∃ w > 0, b = a + n * w := ⟨(b - a) / n, div_pos (sub_pos.2 l) o, by field_simp; ring⟩
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ o.ne']
  have : Continuous fun x => ∑ j ∈ range n, |(lag n j).eval x - (lag n j).eval 0| := by fun_prop
  obtain ⟨K, half, k⟩ := ((((this.tendsto 0).comp tendsto_one_div_atTop_nhds_zero_nat).eventually_le_const (u := 1 / 2) (by simp)).and (eventually_gt_atTop 0)).exists
  obtain ⟨C₁, h₁⟩ := exists_interp n _ k le_rfl
  obtain ⟨C₂, h₂⟩ := exists_interp n _ (K := 2 * K) (by omega) le_rfl
  refine ⟨2 * (C₁ + C₂), fun g δ p s => ?_⟩
  let P := interp n fun j => g (a + j * w)
  let e x := g x - P.eval ((x - a) / w)
  change ∀ x ∈ _, |e x| ≤ _
  replace s : Smooth n a (a + n * w) δ e := by
    obtain ⟨M, u⟩ := s.1
    obtain ⟨M', v⟩ := (isCompact_Icc (a := a) (b := a + n * w)).exists_bound_of_continuousOn (f := fun x => P.eval ((x - a) / w)) (by fun_prop)
    refine ⟨⟨M + M', fun x m => (abs_sub ..).trans (add_le_add (u x m) (v x m))⟩, fun y t a₁ a₂ a₃ => ?_⟩
    grw [← s.le y t a₁ a₂ a₃, ← alt_sub (P := P) (natDegree_interp _) (fun j => g _) ((y - a) / w) (t / w)]; apply le_of_eq; dsimp only [e]; congr! 5; ring
  obtain ⟨τ, q, c⟩ : ∃ τ > 0, w = 2 * K * τ := ⟨w / (2 * K), by positivity, by field_simp⟩
  have grid (i : ℕ) (u : i ≤ n * (2 * K)) : |e (a + i * τ)| ≤ C₂ * δ := by
    have := h₂ (fun i => e (a + i * τ)) δ p (s.progression p ⟨le_rfl, l.le⟩ (by simpa [c, mul_assoc] using l.le)) i u
    rwa [eval_interp, sum_eq_zero, sub_zero] at this
    intro j m; simp [mul_assoc (j : ℝ), ← c, e, z.ne', P, interp_node _ (mem_range.1 m)]
  obtain ⟨E, ub, least⟩ := Real.exists_isLUB (s := (|e ·|) '' Set.Icc a (a + n * w)) (by simp [l.le]) (s.1.imp fun _ h => Set.forall_mem_image.2 h)
  suffices E ≤ E / 2 + (C₁ + C₂) * δ from fun x m => by linarith [ub ⟨x, m, rfl⟩]
  refine least (Set.forall_mem_image.2 fun x ⟨x₁, x₂⟩ => ?_)
  have B : (0 : ℝ) < n * K := by positivity
  obtain ⟨i, u, v⟩ : ∃ i : ℕ, i ≤ n * (2 * K) ∧ a + i * τ + (n * K : ℕ) * (x - (a + i * τ)) ∈ Set.Icc a (a + n * w) := by
    obtain ⟨y, rfl⟩ : ∃ y, x = a + y * τ := ⟨(x - a) / τ, by field_simp; ring⟩
    have y₁ : 0 ≤ y := by nlinarith
    have y₂ : y ≤ n * (2 * K) := by nlinarith
    suffices h : ∃ i : ℕ, (i : ℝ) ≤ n * (2 * K) ∧ 0 ≤ i + n * K * (y - i) ∧ i + n * K * (y - i) ≤ n * (2 * K) by
      exact h.imp fun i h => ⟨by exact_mod_cast h.1, by push_cast; constructor <;> nlinarith [h.2.1, h.2.2]⟩
    obtain h | h := le_total y (n * K)
    · have := Nat.floor_le y₁; have := Nat.lt_floor_add_one y; refine ⟨⌊y⌋₊, ?_, ?_, ?_⟩ <;> nlinarith [⌊y⌋₊.cast_nonneg (α := ℝ)]
    · have := Nat.le_ceil y; have := Nat.ceil_lt_add_one y₁
      have : (⌈y⌉₊ : ℝ) ≤ n * (2 * K) := mod_cast Nat.ceil_le.2 (mod_cast y₂)
      refine ⟨⌈y⌉₊, this, ?_, ?_⟩ <;> nlinarith
  have m : a + i * τ ∈ Set.Icc a (a + n * w) := ⟨le_add_of_nonneg_right (by positivity), by grw [u, c]; simp [mul_assoc]⟩
  replace grid := grid i u
  generalize a + i * τ = y at *
  have r := h₁ (fun i => e (y + i * (x - y))) δ p (s.progression p m v) 1 (Nat.mul_pos (NeZero.pos n) k)
  generalize d : (fun j : ℕ => e (y + (j * K : ℕ) * (x - y))) = f at r
  have t : |(interp n f).eval (1 / K : ℝ) - (interp n f).eval (0 : ℕ).cast| ≤ E / 2 := by
    have := (abs_nonneg _).trans (ub ⟨y, m, rfl⟩)
    grw [eval_interp, eval_interp, ← sum_sub_distrib, abs_sum_le_sum_abs, div_eq_mul_one_div E, ← half, Function.comp, mul_sum]
    gcongr with j h; rw [← mul_sub, abs_mul, Nat.cast_zero, ← d]; gcongr
    refine ub ⟨_, ?_, rfl⟩
    convert (convex_Icc ..).add_smul_mem m v (t := (j / n : ℝ)) ⟨by positivity, (div_le_one o).2 (mod_cast (mem_range.1 h).le)⟩ using 2
    simp; field_simp
  rw [interp_node _ (NeZero.pos n), show f 0 = e y by simp [← d]] at t
  simp only [Nat.cast_one, one_mul, add_sub_cancel, abs_le] at r t grid ⊢; constructor <;> linarith

variable (n) in
def polys : Submodule ℝ ((Fin 2 → ℝ) → ℝ) := .span ℝ {f | ∃ i < n, ∃ j < n, (fun x => x 0 ^ i * x 1 ^ j) = f}

omit [NeZero n] in
theorem mul_mem_polys {P Q : ℝ[X]} (p : P.natDegree < n) (q : Q.natDegree < n) : (fun x => P.eval (x 0) * Q.eval (x 1)) ∈ polys n := by
  convert (polys n).sum_mem fun i a => (polys n).sum_mem fun j b =>
    (polys n).smul_mem (P.coeff i * Q.coeff j) (Submodule.subset_span ⟨i, mem_range.1 a, j, mem_range.1 b, rfl⟩)
  simp [eval_eq_sum_range' p, eval_eq_sum_range' q, sum_mul_sum, mul_mul_mul_comm]

variable (n) in
theorem whitney₂ {a b : ℝ} (l : a < b) : ∃ C : ℝ, ∀ (g : (Fin 2 → ℝ) → ℝ) δ, 0 ≤ δ → (∀ x ∈ Set.Icc a b, Smooth n a b δ (g ![·, x]) ∧ Smooth n a b δ (g ![x, ·])) →
    ∃ G ∈ polys n, ∀ x : Fin 2 → ℝ, (∀ s, x s ∈ Set.Icc a b) → |g x - G x| ≤ C * δ := by
  obtain ⟨C₁, h⟩ := whitney n l
  have node {j} (m : j ∈ range n) : a + j * ((b - a) / n) ∈ Set.Icc a b :=
    have := sub_pos.2 l; ⟨le_add_of_nonneg_right (by positivity), by grw [(mem_range.1 m).le, mul_div_cancel₀ _ (NeZero.ne _), add_sub_cancel]⟩
  generalize (b - a) / n = w at *
  let P j := (lag n j).comp (C w⁻¹ * X + C (-a / w))
  have d {j} (m : j ∈ range n) : (P j).natDegree < n := by grw [natDegree_comp, natDegree_linear_le]; simpa using natDegree_lagrangeBasis_lt m
  have e j x : (lag n j).eval ((x - a) / w) = (P j).eval x := by simp [P]; ring_nf
  simp only [eval_interp, e] at h
  obtain ⟨M, u⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image (f := fun x => ∑ j ∈ range n, |(P j).eval x|) (by fun_prop)
  refine ⟨C₁ + |C₁| * M, fun g δ p s => ⟨_, sum_mem fun i (x : i ∈ range n) => sum_mem fun j (y : j ∈ range n) =>
    (polys n).smul_mem (g ![a + i * w, a + j * w]) (mul_mem_polys (d x) (d y)), fun x m => ?_⟩⟩
  have c := h _ δ p (s _ (m 1)).1 _ (m 0)
  rw [show ![x 0, x 1] = x from List.ofFn_inj.1 rfl] at c
  grw [abs_sub_le, c, add_mul, mul_right_comm, ← u ⟨_, m 0, rfl⟩, Finset.sum_apply, ← sum_sub_distrib, abs_sum_le_sum_abs, mul_sum]
  gcongr with i k; grw [← le_abs_self C₁, ← h _ δ p (s _ (node k)).2 _ (m 1), ← abs_mul]
  simp [sub_mul, sum_mul, mul_assoc, mul_comm (eval (x 1) _), -abs_mul]

end SteinbergForms.Canonical.Langton
