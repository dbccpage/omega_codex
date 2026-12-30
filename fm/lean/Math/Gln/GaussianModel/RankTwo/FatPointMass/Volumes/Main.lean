import Gln.GaussianModel.RankTwo.FatPointMass.Volumes.IdealHullGap
import Gln.GaussianModel.RankTwo.FatPointMass.Volumes.HammingBinomialProportion

noncomputable section
namespace RankTwoForms.Mass
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Finset Volumes

theorem Volumes.weight_le {K : ℝ} {s : Multiset Member} (p : 2 ≤ K) (c : s.card ≤ K)
    (h : ∀ m ∈ s, Lattices.size m.g ≤ K ∧ ∀ i, m.scale i ∈ Set.Icc K⁻¹ K) : Member.weight s ≤ K ^ 6 := by
  refine (Multiset.sum_map_le_sum_map _ (fun _ => (K + K) * (K * K) * K) fun m a => ?_).trans ?_
  · have ⟨g, h⟩ := h m a
    have this (i j) : Real.log (m.scale i / m.scale j) ≤ K * K - 1 := by
      grw [Real.log_le_sub_one_of_pos (div_pos (m.pos i) (m.pos j)), div_le_div₀ (by linarith) (h i).2 (by positivity) (h j).1, div_inv_eq_mul]
    have skew : m.skew ≤ K * K - 1 := abs_le'.2 ⟨this 0 1, by rw [← Real.log_inv, inv_div]; exact this 1 0⟩
    have := m.skew_nonneg; have := Lattices.size_pos m.g
    grw [Member.size, (h 0).2, (h 1).2, g, skew, add_sub_cancel]
  · rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
    grw [c]; linear_combination K ^ 5 * p

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} (drop : HasDrop S) (products : S.HasProducts)
include drop products

theorem HasDrop.hasColength : HasColength S := by
  obtain ⟨C, h⟩ := exists_gap drop products
  refine ⟨14 * 0 + C, fun j => ?_⟩
  filter_upwards [h j 0, eventually_gt_atTop 0] with K h _ k _ _ T z c u s I B t i g b using h k T z c u s I B t i g _ (by positivity) (.inr ⟨le_rfl, b⟩)

theorem HasDrop.hasMass : S.HasMass := by
  obtain ⟨C, h⟩ := exists_gap drop products
  obtain ⟨N, h⟩ := eventually_atTop.1 (h 0 6)
  refine ⟨(N + 2) * (84 + C) + 1, Volumes.pair, fun k _ _ T z c K β s A K2 β0 card bound eq gen => ?_⟩
  have K1 : 1 ≤ K := by linarith
  obtain ⟨M, big, lo, hi⟩ : ∃ M ≥ N, K ≤ M ∧ M ≤ K ^ (N + 2) := by
    refine ⟨max N ⌈K⌉₊, le_max_left .., by simp [Nat.le_ceil], ?_⟩
    rw [Nat.cast_max, max_le_iff]; constructor
    · grw [← K2]; exact_mod_cast (N.le_add_right 2).trans Nat.lt_two_pow_self.le
    · grw [← pow_le_pow_right₀ K1 (Nat.le_add_left 2 N), (Nat.ceil_lt_add_one (by linarith)).le]; nlinarith
  have M0 : (0 : ℝ) < M := by linarith
  have price : (M : ℝ) ^ (84 + C) < K ^ ((N + 2) * (84 + C) + 1) := by grw [hi, ← pow_mul]; exact pow_lt_pow_right₀ (by linarith) (by simp)
  generalize K ^ ((N + 2) * (84 + C) + 1) = Λ at price ⊢
  have l : 0 ≤ Λ := le_trans (by positivity) price.le
  have inv {x : ℝ} (l : K⁻¹ ≤ x) : 1 ≤ M * x := by grw [← l, ← lo, mul_inv_cancel₀ (by positivity)]
  have top (A : Ω.Sub Unit) : 1 - rk A = (sys ⊤ A).rank := by simp [exc]
  obtain ⟨g, U, p, -, a, -⟩ := exists_copies_three A A A
  let I (n r) := atLeast (range n) (fun i => perm (g i) A) r
  let B (n) := (range n).sup fun i => perm (g i) A
  have ideal (n : ℕ) : IsIdeal S M n (n • s) (I n ⌈β * n⌉₊) (B n) :=
    ⟨s, 0, A, ⊥, ∅, U, g, ⌈β * n⌉₊, ⟨eq, card.trans lo, fun m a => (bound m a).1.trans lo, fun m a i => inv ((bound m a).2 i).1⟩,
      ⟨rfl, by simp, by simp, by simp⟩, by grw [← Nat.le_ceil, ← mul_assoc, ← inv β0, one_mul], p, a, Class.bot _, by simp [I, B]⟩
  have t : Tendsto (fun n : ℕ => n) (hyperfilter ℕ) atTop := Nat.hyperfilter_le_atTop
  have share : Tendsto (fun n : ℕ => exc (Fun.const k (z (I n ⌈β * n⌉₊))) (S.moving z (B n)) / (1 - rk (B n))) (hyperfilter ℕ) (𝓝 1) := by
    refine ((tendsto_share p ((Fun.const k).on (z.on a)) ((S.moving z).on a) (by simpa [← eq, ← top] using (S.over_prod s).3)
      (le_trans (by positivity) β0) (by simpa using gen)).comp t).congr fun n => ?_
    rw [show rk (B n) = rk (S.moving z (B n)) by simp]; simp [I, B, Function.comp_def]
  have gap := h M big k T z c _ _ _ _ t (.of_forall fun n => ⟨ideal n, by grw [weight_nsmul, weight_le K2 card bound, lo, mul_comm]⟩) share Λ
    (lt_trans (by positivity) price) (.inl (by simpa using price.le))
  obtain ⟨e, E⟩ := exists_change c
  have fills := (fills_ideal c (fun n => n) (.of_forall fun n => sys_ideal (ideal n)) share).mul ((one_le_vol e E).1.over.pows fun n => n)
  simp only [pow_zero, one_mul] at gap
  have gap := (add_lt_add_right (one_div_lt_one_div_of_lt (by positivity) price) _).trans_le gap
  filter_upwards [((tendsto_width fills.left l).add_const _).eventually_lt (tendsto_width fills.right l) gap, self_mem_nhdsWithin] with w h w0
  filter_upwards [((tendsto_term t fills.left w0 l).add_const _).eventually_lt (tendsto_term t fills.right w0 l) h, t.eventually_gt_atTop 0] with n h n0
  have this (r) : hamming ⊤ (Fun.const k (z A)) (S.moving z A) n r = sys (Fun.const k (z (I n r))) (S.moving z (B n)) := by
    simp [hamming_eq p (Class.top _) ((Fun.const k).on (z.on a)) ((S.moving z).on a), I, B, Function.comp_def]
  rw [lt_div_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity), one_div_mul_eq_div] at h
  rw [this, this, show I n 0 = ⊤ from atLeast_zero]
  simpa using h.le

end RankTwoForms.Mass
