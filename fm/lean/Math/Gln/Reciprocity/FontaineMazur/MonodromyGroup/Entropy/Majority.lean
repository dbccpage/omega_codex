import Gln.Reciprocity.FontaineMazur.Ground.Product.DisjointFactors
import Gln.Reciprocity.FontaineMazur.Ground.Product.RunningMeans

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

open CompleteMetricLattice

namespace Majority

theorem sum_dist_le {L : Type*} [CompleteMetricLattice L] (V W : ℕ → L) (n m : ℕ) :
    ∑ j ∈ Finset.range m, dist (atLeast V n (j + 1)) (atLeast W n (j + 1)) ≤ ∑ k ∈ Finset.range n, dist (V k) (W k) := by
  induction n with
  | zero => simp [atLeast_zero_succ]
  | succ n ih =>
    have key (m : ℕ) : ∑ j ∈ Finset.range m, dist (atLeast V (n + 1) (j + 1)) (atLeast W (n + 1) (j + 1)) +
        dist (atLeast V n m ⊓ V n) (atLeast W n m ⊓ W n) ≤
        ∑ j ∈ Finset.range m, dist (atLeast V n (j + 1)) (atLeast W n (j + 1)) + dist (V n) (W n) := by
      induction m with
      | zero => simp [atLeast_zero]
      | succ m ih =>
        have := dist_sup_add_dist_inf_le (atLeast V n (m + 1)) (atLeast W n (m + 1)) (atLeast V n m ⊓ V n) (atLeast W n m ⊓ W n)
        rw [← inf_assoc, ← inf_assoc, inf_eq_left.2 (antitone_atLeast V n m.le_succ),
          inf_eq_left.2 (antitone_atLeast W n m.le_succ)] at this
        rw [Finset.sum_range_succ, Finset.sum_range_succ, atLeast_succ V n (m + 1), atLeast_succ W n (m + 1), Nat.add_sub_cancel]
        linarith
    rw [Finset.sum_range_succ]
    linarith [key m, dist_nonneg (x := atLeast V n m ⊓ V n) (y := atLeast W n m ⊓ W n)]

variable {Λ : DepthSpace} {G : Ground Λ} (S : G.Sub) (n j : ℕ) {s : ℝ} {A : G.Sub} {W : ℕ → G.Sub}

def count : G.Sub := atLeast (fun k => (G.copy (k + 1)).sub S) n j

theorem count_succ : count S (n + 1) j = count S n j ⊔ count S n (j - 1) ⊓ (G.copy (n + 1)).sub S := atLeast_succ ..

theorem on_count {u : Set ℕ} (h : ∀ k < n, k + 1 ∈ u) : G.IsSupportedOnFactors u (count S n j) :=
  atLeast_induction (p := G.IsSupportedOnFactors u) Ground.on_bot Ground.on_top (fun _ _ => .sup) (fun _ _ => .inf)
    (fun k lt => G.on_copy (h k lt) S) j

@[simp] theorem val_count_zero : val (count S n 0) = 1 := by rw [count, atLeast_zero]; exact G.dim_eq

@[simp] theorem val_count_zero_succ : val (count S 0 (j + 1)) = 0 := by rw [count, atLeast_zero_succ, val_bot]

theorem val_count_succ : val (count S (n + 1) (j + 1)) = (1 - val S) * val (count S n (j + 1)) + val S * val (count S n j) := by
  have mul (j) := (on_count S n j (u := Iic n) fun _ h => h).val_inf (G.on_copy (i := n + 1) (by simp) S)
  have := val_sup_add_val_inf (count S n (j + 1)) (count S n j ⊓ (G.copy (n + 1)).sub S)
  rw [← inf_assoc, inf_eq_left.2 (show count S n (j + 1) ≤ count S n j from antitone_atLeast _ n j.le_succ), mul, mul,
    Embedding.val_sub] at this
  rw [count_succ, Nat.add_sub_cancel]
  linarith

theorem val_count_le (hs : 0 ≤ s) : s ^ 2 * val (count S n j) ≤ (n * val S - j + s) ^ 2 + n ∧
    s ^ 2 * (1 - val (count S n j)) ≤ (j - n * val S + s) ^ 2 + n := by
  have h0 := val_nonneg S
  have h1 : 0 ≤ 1 - val S := sub_nonneg.2 ((val_le_mass S).trans_eq G.dim_eq)
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp [sq_nonneg]
    | succ j => simp [sq_nonneg]; nlinarith [j.cast_nonneg (α := ℝ)]
  | succ n ih =>
    cases j with
    | zero =>
      have : 0 ≤ (n + 1) * val S := by positivity
      simp only [val_count_zero, sub_self, mul_zero]
      exact ⟨by push_cast; nlinarith [n.cast_nonneg (α := ℝ)], by positivity⟩
    | succ j =>
      have a := ih j
      have b := ih (j + 1)
      rw [val_count_succ]
      push_cast at *
      exact ⟨by linarith [mul_le_mul_of_nonneg_left a.1 h0, mul_le_mul_of_nonneg_left b.1 h1, sq_nonneg (val S)],
        by linarith [mul_le_mul_of_nonneg_left a.2 h0, mul_le_mul_of_nonneg_left b.2 h1, sq_nonneg (val S)]⟩

theorem inf_count_le (hA : G.IsSupportedOnFactors {0} A) (h : ∀ k : ℕ, (G.copy (k + 1)).sub S ⊓ A ≤ W k) : A ⊓ count S n j ≤ atLeast W n j := by
  induction n generalizing j with
  | zero => cases j <;> simp [count, atLeast_zero, atLeast_zero_succ]
  | succ n ih =>
    rw [count_succ, atLeast_succ, (hA.distributes (on_count S n j (by simp))
      ((on_count S n (j - 1) (by simp)).inf (G.on_copy (i := n + 1) (by simp) S))).inf_sup]
    exact sup_le_sup (ih j) (le_trans (by order) (inf_le_inf (ih (j - 1)) (h n)))

theorem le_sup_count (hA : G.IsSupportedOnFactors {0} A) (h : ∀ k : ℕ, W k ≤ A ⊔ (G.copy (k + 1)).sub S) : atLeast W n j ≤ A ⊔ count S n j := by
  induction n generalizing j with
  | zero => cases j <;> simp [count, atLeast_zero, atLeast_zero_succ]
  | succ n ih =>
    rw [count_succ, atLeast_succ, sup_sup_distrib_left,
      (hA.distributes (on_count S n (j - 1) (by simp)) (G.on_copy (i := n + 1) (by simp) S)).sup_inf]
    exact sup_le_sup (ih j) (inf_le_inf (ih (j - 1)) (h n))

def majorityVoteSubspace (V : G.Sub) (n j : ℕ) : G.Sub := atLeast (fun k : ℕ => (G.copy₂ k.add_one_ne_zero).sub V) n j

theorem dist_majorityVoteSubspace_le (T A : G.Sub) :
    dist (majorityVoteSubspace (G.tensor.left T ⊔ G.tensor.left S ⊓ G.tensor.right A) n j) ((G.copy 0).sub A) ≤
      val (count T n j) + (1 - val (count (T ⊔ S) n j)) := by
  have hA := G.on_copy (mem_singleton 0) A
  rw [dist_eq_relVal_add_relVal]
  refine add_le_add ((relVal_mono (le_sup_count T n j hA fun k => ?_) le_rfl).trans ?_)
    ((relVal_mono le_rfl (inf_count_le (T ⊔ S) n j hA fun k => ?_)).trans ?_)
  · simp only [SupHomClass.map_sup, InfHomClass.map_inf, G.copy₂_left, G.copy₂_right]; order
  · rw [relVal_of_ge le_sup_left]; linarith [val_sup_le ((G.copy 0).sub A) (count T n j)]
  · rw [← G.copy₂_left k.add_one_ne_zero, ← G.copy₂_right k.add_one_ne_zero, ← InfHomClass.map_inf, Embedding.sub_le_sub,
      Tensor.left_sup_inf_right]
    order
  · rw [relVal_of_ge inf_le_left]
    linarith [val_sup_add_val_inf ((G.copy 0).sub A) (count (T ⊔ S) n j),
      (val_le_mass ((G.copy 0).sub A ⊔ count (T ⊔ S) n j)).trans_eq G.dim_eq]

variable (G) in
theorem exists_dist_majorityVoteSubspace_le {b σ : ℝ} (hb : 0 < b) (hσ : 0 < σ) : ∃ n, ∀ T S A V : G.Sub, b ≤ relVal S T →
    dist V (G.tensor.left T ⊔ G.tensor.left S ⊓ G.tensor.right A) ≤ σ * relVal S T →
      ∃ j, dist (majorityVoteSubspace V n j) ((G.copy 0).sub A) ≤ 6 * σ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (4 / b) (16 / (σ * b ^ 2)))
  have pos : (0 : ℝ) < n := lt_trans (by positivity) hn
  rw [max_lt_iff, div_lt_iff₀ hb, div_lt_iff₀ (by positivity)] at hn
  refine ⟨n, fun T S A V le near => ?_⟩
  set W := G.tensor.left T ⊔ G.tensor.left S ⊓ G.tensor.right A
  obtain ⟨w, hw⟩ : ∃ w, n * relVal S T = 4 * w := ⟨n * relVal S T / 4, by ring⟩
  have wide : n * b ≤ 4 * w := hw ▸ mul_le_mul_of_nonneg_left le pos.le
  have w_pos : 1 < w := by linarith
  have tail {s x : ℝ} (hs : w ≤ s) (h : s ^ 2 * x ≤ n) : x ≤ σ := by
    have : (n * b) ^ 2 ≤ (4 * s) ^ 2 := by gcongr ?_ ^ 2; linarith
    refine le_of_mul_le_mul_left (h.trans ?_) (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left this hσ.le, mul_lt_mul_of_pos_left hn.2 pos]
  let a := ⌊n * val T + w⌋₊
  obtain ⟨j, mem, hj⟩ := Finset.exists_le_of_sum_le (s := .Ico a (a + ⌈w⌉₊)) (by simp; linarith)
    (f := fun j => dist (majorityVoteSubspace V n (j + 1)) (majorityVoteSubspace W n (j + 1))) (g := fun _ => 4 * σ) (by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (t := .range (a + ⌈w⌉₊)) (fun j => by simp)
        fun _ _ _ => dist_nonneg).trans ((sum_dist_le ..).trans ?_)
      simp only [Embedding.dist_sub, Finset.sum_const, Finset.card_range, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left near pos.le, Nat.le_ceil w])
  have ge : (a : ℝ) ≤ j := mod_cast (Finset.mem_Ico.1 mem).1
  have lt : (j + 1 : ℝ) ≤ a + ⌈w⌉₊ := mod_cast (Finset.mem_Ico.1 mem).2
  rw [relVal_eq_val_sup_sub, sup_comm] at hw
  have low : w ≤ (j + 1) - n * val T := by linarith [Nat.lt_floor_add_one (n * val T + w)]
  have high : w ≤ n * val (T ⊔ S) - (j + 1) := by
    linarith [Nat.floor_le (show 0 ≤ n * val T + w by nlinarith [val_nonneg T]), Nat.ceil_lt_add_one (show 0 ≤ w by linarith)]
  have h1 := tail low ((val_count_le T n (j + 1) (by linarith)).1.trans (by simp))
  have h2 := tail high ((val_count_le (T ⊔ S) n (j + 1) (by linarith)).2.trans (by simp))
  exact ⟨j + 1, (dist_triangle _ (majorityVoteSubspace W n (j + 1)) _).trans (by linarith [dist_majorityVoteSubspace_le S n (j + 1) T A])⟩

end Majority

end FontaineMazurTheory.Monodromy
