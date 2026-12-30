import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Product.RunningMeans

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

open CatZeroCone EuclideanCone CompleteMetricLattice RealFiltration
open scoped NNReal

namespace Grid

variable {L : Type*} [CompleteMetricLattice L] {s : ℝ≥0} {c R d : ℝ} {N : ℕ} {A B : ℕ → L} {x y : RealFiltration L}

theorem step_eq (pos : s ≠ 0) (a : ℝ) : (gridFilt s c N A).step a = atLeast A N ⌈(a - c) / s⌉₊ := by
  rw [gridFilt, step_translate, step_smul pos, step_runningSum_indicator]

theorem dist_le (h : ∀ k < N, dist (A k) (B k) ≤ d) : dist (gridFilt s c N A) (gridFilt s c N B) ≤ s * (N * √d) := by
  rw [gridFilt, gridFilt, dist_translate_translate, dist_smul_smul]
  gcongr
  refine (dist_runningSum_le ..).trans ((Finset.sum_le_card_nsmul _ _ (√d) fun k hk => ?_).trans_eq (by simp))
  rw [dist_indicator_indicator]
  exact sqrt_le_sqrt (h k (Finset.mem_range.1 hk))

theorem isBounded (pos : 0 < s) : (gridFilt s (-R) N A).IsBounded (|R| + N * s) := by
  have hs : (0 : ℝ) < s := pos
  have : (0 : ℝ) ≤ N * s := by positivity
  refine ⟨const_le_iff.2 fun a ha => ?_, le_const_iff.2 fun a ha => ?_⟩ <;> rw [step_eq pos.ne']
  · rw [Nat.ceil_eq_zero.2 (div_nonpos_of_nonpos_of_nonneg (by linarith [le_abs_self R]) hs.le)]
    simp
  · exact atLeast_of_lt _ (Nat.lt_ceil.2 ((lt_div_iff₀ hs).2 (by linarith [neg_abs_le R])))

def steps (s R : ℝ) (x : RealFiltration L) (k : ℕ) : L := x.step (-R + (k + 1) * s)

theorem atLeast_steps (h : x.IsBounded R) (n j : ℕ) :
    atLeast (steps s R x) n j = if j ≤ n then x.step (-R + j * s) else ⊥ := by
  have anti {i j : ℕ} (le : i ≤ j) : x.step (-R + j * s) ≤ x.step (-R + i * s) := x.antitone_step (by gcongr)
  induction n generalizing j with
  | zero =>
    rcases j with _ | j
    · simp [h.top _ le_rfl]
    · simp [atLeast_of_lt]
  | succ n ih =>
    rw [atLeast_succ, ih, ih, steps, ← Nat.cast_succ]
    rcases lt_trichotomy j (n + 1) with lt | rfl | lt
    · rw [if_pos (by omega), if_pos lt.le, sup_eq_left]
      exact inf_le_of_right_le (anti lt.le)
    · rw [if_neg (by omega), if_pos (by omega), if_pos le_rfl, bot_sup_eq, inf_eq_right]
      exact anti (by omega)
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp

theorem dist_steps_le (one : mass L = 1) (h : x.IsBounded R) (pos : 0 < s) (long : 2 * R ≤ N * s) :
    dist (gridFilt s (-R) N (steps s R x)) x ≤ s := by
  have hs : (0 : ℝ) < s := pos
  have eq (a : ℝ) : (gridFilt s (-R) N (steps s R x)).step a = x.step (-R + ⌈(a - -R) / s⌉₊ * s) := by
    rw [step_eq pos.ne', atLeast_steps h, ite_eq_left_iff, not_le, ← Nat.cast_lt (α := ℝ)]
    exact fun lt => (h.bot _ (by nlinarith)).symm
  refine (IsInterleaved.dist_le (R := s) ⟨fun a => ?_, fun a => ?_⟩ hs.le).trans_eq (by simp [one])
  · rw [eq, step_translate]
    rcases le_total ((a - -R) / s) 0 with le | le
    · rw [Nat.ceil_eq_zero.2 le]; simp [h.top _ le_rfl]
    · have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one le).le hs.le
      rw [add_mul, div_mul_cancel₀ _ hs.ne'] at this
      exact x.antitone_step (by linarith)
  · rw [eq, step_translate]
    exact x.antitone_step (by linarith [(div_le_iff₀ hs).1 (Nat.le_ceil ((a - -R) / s))])

theorem dist_sq_le (one : mass L = 1) (hx : x.IsBounded R) (hy : y.IsBounded R) (pos : 0 < s) (long : 2 * R ≤ N * s)
    (nonneg : 0 ≤ d) (h : ∀ k < N, dist (steps s R x k) (steps s R y k) ≤ d) :
    dist x y ^ 2 ≤ 8 * s ^ 2 + 2 * (s * N) ^ 2 * d := by
  have : dist x y ≤ 2 * s + s * (N * √d) := by
    linarith [dist_triangle4 x (gridFilt s (-R) N (steps s R x)) (gridFilt s (-R) N (steps s R y)) y,
      dist_comm x (gridFilt s (-R) N (steps s R x)), dist_steps_le one hx pos long, dist_steps_le one hy pos long,
      dist_le (s := s) (c := -R) h]
  refine (pow_le_pow_left₀ dist_nonneg this 2).trans (add_sq_le.trans_eq ?_)
  simp only [mul_pow, sq_sqrt nonneg]
  ring

end Grid

end FontaineMazurTheory.Monodromy
