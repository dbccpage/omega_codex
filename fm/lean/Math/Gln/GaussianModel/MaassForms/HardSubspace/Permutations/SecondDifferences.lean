import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.SortedFlagStacks

noncomputable section
namespace Maass.HardSubspace₂.Permutations
open GaussianFoundations GaussianFoundations.Laurent Finset

section
variable {Λ : Type*} [Lattice Λ] [OrderBot Λ] [RankLattice Λ] (T : ℕ) {F G : ℕ → Λ}

def pairing (F G : ℕ → Λ) : ℝ := ∑ t ∈ range T, ∑ s ∈ range T, rk (F s ⊓ G t)

theorem cross_le (h : ∀ s, F (s + 1) ≤ G s) (k : ∀ s, G (s + 1) ≤ F s) (Y Z : Λ) :
    ∑ s ∈ range T, (rk (F s ⊓ Y) - rk (F s ⊓ Z) - (rk (G s ⊓ Y) - rk (G s ⊓ Z))) ≤ dist Y Z := by
  have {F G : ℕ → Λ} (h : ∀ s, F (s + 1) ≤ G s) {Y Z : Λ} (l : Z ≤ Y) :
      ∑ s ∈ range T, (rk (F s ⊓ Y) - rk (F s ⊓ Z) - (rk (G s ⊓ Y) - rk (G s ⊓ Z))) ≤ rk Y - rk Z := by
    have e X : rk (X ⊓ Y) - rk (X ⊓ Z) = exc (X ⊓ Y) Z := by rw [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 l]
    simp only [e]
    calc _ ≤ ∑ s ∈ range T, (exc (F s ⊓ Y) Z - exc (F (s + 1) ⊓ Y) Z) := by gcongr; exact h _
      _ ≤ _ := by rw [sum_range_sub', ← excess_of_ge₂ l]; exact (sub_le_self _ (exc_nonneg ..)).trans (excess_mono₃ inf_le_right le_rfl)
  have a := this h (inf_le_left : Y ⊓ Z ≤ Y)
  have b := this k (inf_le_right : Y ⊓ Z ≤ Z)
  simp only [sum_sub_distrib, dist_eq_rk] at a b ⊢; linarith [rk_sup_add_inf Y Z]

theorem sum_excess_le_sqrt (anti : ∀ t, F (t + 1) ≤ F t) (r : ∀ t, rk (G t) = rk (F t)) (one : ∀ X : Λ, rk X ≤ 1) {e : ℝ}
    (h : pairing T F F - pairing T G F ≤ e) : ∑ t ∈ range T, exc (G t) (F t) ≤ 2 * √e + 1 := by
  have A := antitone_nat_of_succ_le anti
  let D j := ∑ t ∈ range (T - j), exc (G (t + j)) (F t)
  have step j : D j ≤ D (j + 1) + 1 := by
    simp only [D, ← Nat.sub_sub]; rcases T - j with _ | n; · simp
    have a := sum_le_sum fun t (_ : t ∈ range n) => excess_triangle₄ (G (t + (j + 1))) (F t) (F (t + 1))
    simp only [sum_add_distrib, excess_of_ge₂ (anti _), sum_range_sub' fun t => rk (F t)] at a
    rw [sum_range_succ', exc]; simp only [add_assoc, add_comm 1 j, Nat.add_sub_cancel]
    linarith [one (G (0 + j) ⊔ F 0), rk_nonneg (F n)]
  have far (j : ℕ) : D 0 ≤ D j + j := by
    induction j with
    | zero => simp
    | succ j ih => push_cast; linarith [step j]
  have sum p : ∑ j ∈ range p, D j ≤ e := by
    refine le_trans ?_ h
    simp only [pairing, ← sum_sub_distrib, D]; rw [sum_sigma', ← sum_product']
    refine sum_le_sum_of_injOn (fun x => (x.2, x.2 + x.1)) (by rintro ⟨_, _⟩ _ ⟨_, _⟩ _; simp; omega) ?_ (fun x _ => ?_) fun x _ _ => ?_
    · simp only [image_subset_iff, mem_sigma, mem_product, mem_range]; omega
    · rw [excess_eq_rank_sub_rank_inf₂, r, inf_eq_left.2 (A (Nat.le_add_right ..))]
    · rw [sub_nonneg]; rcases le_total x.1 x.2 with l | l
      · rw [inf_eq_left.2 (A l), ← r]; exact rk_mono inf_le_left
      · rw [inf_eq_right.2 (A l)]; exact rk_mono inf_le_right
  have e0 : 0 ≤ e := by simpa using sum 0
  have := (card_nsmul_le_sum (range (⌊√e⌋₊ + 1)) D (D 0 - √e) fun j m => by
    linarith [far j, (Nat.le_floor_iff e.sqrt_nonneg).1 (mem_range_succ_iff.1 m)]).trans (sum _)
  rw [card_range, nsmul_eq_mul] at this; push_cast at this
  show D 0 ≤ _; nlinarith [Nat.lt_floor_add_one √e, Real.sq_sqrt e0, e.sqrt_nonneg]

end

variable {K : Lin} [Tensor K] {α : Type*} [Fintype α] {Q : Partition K α} {T : ℕ} (s : Stack Q T) {δ : ℝ} {Δ : (Op K)ˣ}

theorem act_mul (f g : (Op K)ˣ) (X) : act (f * g) X = act f (act g X) := img_mul

namespace Stack

theorem total_act_le (low : ∀ t, act Δ (s.F (t + 1)) ≤ s.F t) {J} (j : ∀ v, Δ.1 v - v ∈ el J) :
    total T s.F (fun t => act Δ (s.F t)) ≤ 2 * rk J := by
  let G : ℕ → K.Sub Unit | 0 => ⊤ | t + 1 => s.F t
  have g : ∀ t, s.F t ≤ G t ∧ act Δ (s.F t) ≤ G t | 0 => ⟨le_top, le_top⟩ | t + 1 => ⟨s.anti t, low t⟩
  have l t : exc (act Δ (s.F t)) (s.F t) ≤ rk (G t ⊓ J) - rk (G (t + 1) ⊓ J) := by
    have : act Δ (s.F t) ≤ G t ⊓ J ⊔ s.F t := img_le_iff.2 fun v m => elements_sup ▸ AddSubgroup.mem_sup.2
      ⟨Δ.1 v - v, ⟨sub_mem (H := el (G t)) (img_le_iff.1 (g t).2 v m) (le_iff_elements_le.1 (g t).1 m), j v⟩, v, m, by simp⟩
    have e := rk_sup_add_inf (G t ⊓ J) (s.F t)
    rw [inf_right_comm, inf_eq_right.2 (g t).1] at e
    rw [exc]; linarith [rk_mono (sup_le this le_sup_right)]
  have := sum_le_sum fun t (_ : t ∈ range T) => l t
  rw [sum_range_sub' fun t => rk (G t ⊓ J)] at this
  rw [total_comm]; simp only [total, dist_eq_two_mul_excess, rk_act, add_sub_cancel_right, ← mul_sum]
  linarith [rk_nonneg (G T ⊓ J), rk_mono (inf_le_right : G 0 ⊓ J ≤ J)]

def overlap (σ : (Op K)ˣ) : ℝ := pairing T (fun t => act σ (s.F t)) s.F

theorem overlap_sub_le {σ} (c : Commute Δ σ) (low : ∀ (n : ℤ) t, act (Δ ^ n) (s.F (t + 1)) ≤ s.F t) :
    s.overlap σ - s.overlap (Δ * σ) ≤ 2 * ‖Δ.1 - 1‖ := by
  let a (n : ℕ) := s.overlap σ - s.overlap (Δ ^ n * σ)
  have b : BddAbove (Set.range a) := ⟨s.overlap σ, Set.forall_mem_range.2 fun n =>
    sub_le_self _ (by simp [overlap, pairing, sum_nonneg])⟩
  have k n : 2 * a n ≤ a (n + n) + 2 * ‖Δ.1 - 1‖ := by
    have t := s.total_act_le (Δ := Δ ^ n) (J := (Δ.1 - 1).range) (mod_cast low n) fun v =>
      mem_elements₃.2 (Op.mem_range.2 ⟨(∑ i ∈ range n, Δ.1 ^ i) v, by rw [← Op.mul_apply, mul_geom_sum]; simp⟩)
    have up := low n; have down := low (-n); replace c := (c.pow_left n).eq
    simp only [a, pow_add, zpow_neg, zpow_natCast, Op.rk_range] at up down t ⊢; generalize Δ ^ n = Θ at *
    have := sum_le_sum fun t (_ : t ∈ range T) => cross_le T (F := fun t => act (Θ * σ) (s.F t)) (G := fun t => act (Θ * (Θ * σ)) (s.F t))
      (fun t => by simpa only [← act_mul, c, mul_assoc, mul_inv_cancel, mul_one] using (act (Θ * (Θ * σ))).monotone (down t))
      (fun t => by simpa only [← act_mul, mul_assoc, ← c] using (act (Θ * σ)).monotone (up t)) (act Θ (s.F t)) (s.F t)
    have e f X Y : rk (act (Θ * f) X ⊓ act Θ Y) = rk (act f X ⊓ Y) := by rw [act_mul, ← OrderIso.map_inf, rk_act]
    simp only [e, sum_sub_distrib, dist_comm _ (s.F _)] at this
    simp only [overlap, pairing, mul_assoc, total] at t ⊢; linarith
  have : ⨆ n, a n ≤ ((⨆ n, a n) + 2 * ‖Δ.1 - 1‖) / 2 := ciSup_le fun n => by linarith [k n, le_ciSup b (n + n)]
  have : a 1 ≤ 2 * ‖Δ.1 - 1‖ := by linarith [le_ciSup b 1]
  simpa only [a, pow_one] using this

theorem dist_prod_le {l : List (Op K)ˣ} (c : l.Pairwise Commute) (off : s.P.Off l.prod.1.graph)
    (h : ∀ Δ ∈ l, ‖Δ.1 - 1‖ ≤ δ ∧ ∀ (n : ℤ) t, act (Δ ^ n) (s.F (t + 1)) ≤ s.F t) :
    dist (act l.prod s.U) s.U ≤ (4 * √(2 * l.length * δ) + 2) / T := by
  have : s.overlap 1 - s.overlap l.prod ≤ 2 * l.length * δ := by
    clear off
    induction c with
    | nil => simp
    | cons c _ ih =>
      rw [List.forall_mem_cons] at h; rw [List.prod_cons, List.length_cons, Nat.cast_succ]
      linarith [ih h.2, s.overlap_sub_le (Commute.list_prod_right _ _ c) h.1.2, h.1.1]
  simp only [overlap, map_one, RelIso.one_apply] at this
  rw [act_apply, U, img_mix _ off (s.off ·), s.dist_mix (fun t => img_mem off (s.off t)) s.off]; gcongr
  simp only [total, ← act_apply, dist_eq_two_mul_excess, rk_act, add_sub_cancel_right, ← mul_sum]
  linarith [sum_excess_le_sqrt T s.anti (fun _ => rk_act ..) rk_le_one this]

end Stack

end Maass.HardSubspace₂.Permutations
