import Gln.GaussianModel.TensorProducts.Windows.PatchLattice

noncomputable section
namespace GaussianTensorProducts.Window
open Grand Grand.𝔸 MeasureTheory FormsAsCovers.Boundary
open FormsAsCovers.Boundary.Bars (bumpMass)
open scoped RealInnerProductSpace

variable {n j : ℕ} {c : Chain n} {δ ε x s d top D : ℝ} {v l : Fin n → Euc (Fin n)} {t : Fin n → Fin n → 𝔸} {K : Data n} {B : Bumps n δ}

variable (n) in
def depthRate : ℝ := (exists_le_cell n).choose

theorem pace_pos_of_rank : 0 < depthRate n := (exists_le_cell n).choose_spec.1

theorem Data.monotone_depth (p : 0 ≤ top) (h : ∀ k < n, 0 ≤ after c x (K.unborn k)) : Monotone (K.depth c x top) := monotone_nat_of_le_succ fun j => by
  obtain l | l := le_or_gt n j
  · rw [K.depth_of_le l, K.depth_of_le (by omega)]
  have := h j l
  have : 0 ≤ K.depth c x top (j + 1) := K.depth_nonneg p
  rw [K.depth_of_lt l]; grind only [max_def, min_def]

theorem Data.top_pos (h : ∀ k < n, 0 ≤ after c x (K.unborn k)) (p : 0 < K.depth c x top j) : 0 < top := by
  fun_induction K.depth c x top j with
  | case1 j l ih => exact ih (by have := h j l; grind only [max_def, min_def])
  | case2 => exact p

def Data.From (K : Data n) (B : Bumps n δ) : Prop :=
  ∀ k : Fin n, K.alive k = (depthRate n / 40) • Test.mirror (B.ψ k) ∧ K.unborn k = (depthRate n / 40) • Test.mirror (B.χ k)

theorem IsRadius.after_mirror (R : IsRadius c x s) {φ : Test (Fin n) ℝ} (z : φ 0 = 0) (a : ℝ) : Window.after c x (a • Test.mirror φ) = a * beyond c s φ := by
  rw [← map_smul, R.after (by rw [Test.integral_mirror]; simp [z]), ← beyond_eq, map_smul, smul_eq_mul]

variable (c x δ ε j t v l s d D) in
structure Framed : Prop extends f : Frame δ ε j v l where
  radius : IsRadius c x s
  isFlagBasis : Flagged c v j s D
  first (i : Fin n) : i < j → v i = real (t i)
  alive (k : Fin n) : j ≤ k → l k ∈ dual (trace c d)
  lt : s < d
  long : depthRate n * (bumpMass c d - bumpMass c s) = 10 * D

theorem Data.Deep.exists_framed (h : K.Deep c x top ε j t) (e : K.From B) (m : Small n δ ε) : ∃ v l s d, Framed j c δ ε x s d (K.depth c x top j) v l t := by
  obtain ⟨s, R⟩ := h.cut.exists_radius h.legs.sharp.1
  obtain ⟨a, lt, born⟩ := h.patch.born h.cut R
  have κ := div_pos (pace_pos_of_rank (n := n)) (show (0 : ℝ) < 40 by simp)
  have nonneg (k) (l : k < n) : 0 ≤ after c x (K.unborn k) := by
    rw [(e ⟨k, l⟩).2, R.after_mirror (B.χ_zero _)]; exact mul_nonneg κ.le (B.χ_nonneg ..)
  have mono := K.monotone_depth (K.top_pos nonneg h.pos).le nonneg
  obtain ⟨D, p, depth⟩ : ∃ D > 0, depthRate n / 40 * D = K.depth c x top j := ⟨_, div_pos h.pos κ, mul_div_cancel₀ _ κ.ne'⟩
  have gap {k i : Fin n} (le : j ≤ k) (l : k ≤ i) : D + beyond c s (B.χ k) ≤ beyond c s (B.ψ i) := by
    refine le_of_mul_le_mul_left ?_ κ
    rw [mul_add, depth, ← R.after_mirror (B.χ_zero _), ← R.after_mirror (B.ψ_zero (by linarith [m.δ_lt, Bars.slack_le' n]) _), ← (e k).2, ← (e i).1]
    have key {k : Fin n} (le : j ≤ k) : K.depth c x top k + after c x (K.unborn k) ≤ min (K.depth c x top (k + 1)) (after c x (K.alive k)) := by
      have := h.pos.trans_le (mono le)
      rw [K.depth_of_lt k.2] at this ⊢; clear * - this; grind only [max_def, min_def]
    obtain rfl | l := l.eq_or_lt
    · linarith [le_min_iff.1 (key le), mono le]
    linarith [le_min_iff.1 (key le), mono le, mono (show k.1 + 1 ≤ i from l), le_min_iff.1 (key (le.trans l.le)), nonneg i i.2]
  choose ρ val using fun u => Bars.surjective_reparam c (bumpMass c s + u)
  have less {u w} (l : u < w) : ρ u < ρ w := (Bars.strictMono_reparam c).lt_iff_lt.1 (by simpa [val])
  have later {u} (l : 0 < u) : s < ρ u := (Bars.strictMono_reparam c).lt_iff_lt.1 (by simpa [val])
  obtain ⟨ex, clean⟩ := B.exists_covectors (j := j) (s := s) (e := fun k => ρ (beyond c s (B.ψ k) - D / 4)) m.δ_lt h.legs.whole h.legs.sharp.2 fun k le => by
    rw [val]; constructor <;> linarith [gap le le_rfl]
  choose! ξ stab co using ex
  have A := (R.lt_iff.1 lt).1
  have sharp (r) : Sharp c r := (le_or_gt r a).elim (fun l => sharp_of_atomic h.legs.sharp.1 (A.mono l)) fun l => clean r <| by
    obtain _ | j := j
    · exact Set.disjoint_right.2 fun _ ⟨_, _, i, l, _⟩ => (i.2.not_ge l).elim
    exact B.clean ⟨j, h.rank⟩ c a r (by rw [h.patch.beyond_χ B m h.legs A born (by simp) le_rfl]; exact sub_pos.2 (Bars.strictMono_reparam c l))
  have row (k : Fin n) (le : j ≤ k) := (co k le).row (by linarith [m.δ_lt, Bars.slack_le' n]) (by norm_num)
  obtain ⟨y, rise, lo, hi⟩ : ∃ y : Fin n → ℝ, Monotone y ∧ (∀ k : Fin n, j ≤ k → D + beyond c s (B.χ k) ≤ y k) ∧ ∀ k, ∀ i ≥ k, y k ≤ beyond c s (B.ψ i) :=
    ⟨fun k => (Finset.Ici k).inf' Finset.nonempty_Ici fun i => beyond c s (B.ψ i), fun _ _ l => Finset.inf'_mono _ (Finset.Ici_subset_Ici.2 l) _,
      fun k le => Finset.le_inf' _ _ fun i l => gap le (Finset.mem_Ici.1 l), fun k i l => Finset.inf'_le _ (Finset.mem_Ici.2 l)⟩
  have big (k : Fin n) (le : j ≤ k) : D ≤ y k := by linarith [lo k le, B.χ_nonneg c s k]
  have alive {k i : Fin n} {u} (le : j ≤ k) (l : k ≤ i) (b : u ≤ y k - D / 2) : real (ξ i) ∈ dual (trace c (ρ u)) :=
    real_mem_dual (co i (le.trans l)).int fun _ mem => FormsAsCovers.Tube.orthogonal (neg_lt_neg (less (by linarith [hi k i l]))) mem (stab i (le.trans l))
  have alive' (k : Fin n) (le : j ≤ k) := alive (u := D / 4) le le_rfl (by linarith [big k le])
  choose! w mem pair using fun (k : Fin n) (le : j ≤ k) => (B.clean k c s (ρ (y k - 3 * D / 4)) (by linarith [val (y k - 3 * D / 4), lo k le])).exists_vector
    (l := (real <| ξ ·)) (sharp _) m.δ_lt.le (fun i l => row i (le.trans l)) fun i l => alive le l (by linarith)
  obtain ⟨v, first, last⟩ : ∃ v : Fin n → _, (∀ i : Fin n, i < j → v i = real (t i)) ∧ ∀ i : Fin n, j ≤ i → v i = w i :=
    ⟨fun i => if i < j then real (t i) else w i, fun _ l => ite_eq_left l, fun _ l => ite_eq_right l.not_gt⟩
  have old (i : Fin n) (l : i < j) : v i ∈ trace c a := mem_trace.2 ⟨_, born i l, (h.patch i l).1.int, (first i l).symm⟩
  have rows : Rows ε j v := fun i l => first i l ▸ h.patch.rows m i l
  have f : Frame δ ε j v (real <| ξ ·) := ⟨m, rows, row, fun k le i l => (le_or_gt j i).elim (fun b => last i b ▸ pair i b k l) fun b => by
    rw [ite_eq_right (by omega), real_inner_comm, inner_eq_dot]
    refine (solve_int (A := fun i => v i) (w := real (ξ k)) (r := i) (B := 2 * n + 2) (fun e _ => rows e (by omega))
      (fun e => ((row k le).le (OrderDual.toDual e)).trans (by simp)) (by linarith [m.solve, m.δ_lt, Bars.slack_le' n]) fun e z => ⟨?_, ?_⟩).1
    · exact ((row k le).high (k := OrderDual.toDual e) (show e < k by omega)).trans (by linarith [m.δ_lt, Bars.slack_le' n])
    rw [← inner_eq_dot, real_inner_comm]
    exact alive' k le _ (trace_monotone c (lt.trans (later (by positivity))).le (old e (by omega)))⟩
  refine ⟨v, _, s, _, f, R, ⟨sharp, f.det, fun l => (R.lt_iff.1 l).1, ⟨a, lt, old⟩, fun _ => f.before h.cut R ⟨a, lt, old⟩, fun k le => ?_⟩, first, alive',
    later (by positivity), by rw [val, ← depth]; ring⟩
  have start := later (u := y k - 3 * D / 4) (by linarith [big k le])
  have stop := less (u := y k - 3 * D / 4) (w := y k - D / 2) (by linarith)
  have entered (i) (l : i ≤ k) : v i ∈ trace c (ρ (y k - 3 * D / 4)) := (le_or_gt j i).elim
    (fun b => last i b ▸ trace_monotone c (StrictMono.monotone @less (by linarith [rise l])) (mem i b)) fun b => trace_monotone c (lt.trans start).le (old i b)
  refine ⟨_, _, start, stop, entered, fun i l b z mem => f.top (le.trans l) z ▸ alive le l le_rfl _ mem, le_of_eq_of_le ?_
    ((exists_le_cell n).choose_spec.2 f (by omega) stop.le (sharp _) (fun i l => entered i (by omega)) fun i l => alive le (by omega) le_rfl)⟩
  rw [val, val, ← depth, depthRate]; ring

end GaussianTensorProducts.Window
