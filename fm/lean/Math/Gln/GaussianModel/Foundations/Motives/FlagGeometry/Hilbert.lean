import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Barycentres

namespace GaussianFoundations.Motives.Curved
open Filter Topology Finset
variable {ι I A : Type*}

theorem sum_dist_le {X : Type*} [PseudoMetricSpace X] [Nonpos X] [CompleteSpace X] {s : Finset I} (ne : s.Nonempty) (x u : I → X) (o : X) {T : ℝ}
    (p : 0 < T) : ∑ j ∈ s, ∑ k ∈ s, (T / (1 + T) * dist (u j) (x j) ^ 2 - dist (x k) (u j) ^ 2 - T * dist (x k) o ^ 2) ≤ 0 := by
  have n : (0 : ℝ) < #s := by simpa
  have S : Strong fun z => (∑ k ∈ s, dist (x k) z ^ 2) / #s := fun a b => by
    refine (div_le_div_of_nonneg_right (sum_le_sum fun k _ => Nonpos.dist_mid (x k) a b) n.le).trans_eq ?_
    simp only [sum_sub_distrib, sum_add_distrib, ← sum_div, sum_const, nsmul_eq_mul]; field_simp
  obtain ⟨b, -, h⟩ := S.exists_min (C := .univ) (by fun_prop) (fun _ => by positivity) (fun _ _ _ h => h) isClosed_univ ⟨o, trivial⟩
  replace h z := h z trivial
  simp only [div_add' _ _ _ n.ne', div_le_div_iff_of_pos_right n] at h
  have key j : ∑ k ∈ s, (T / (1 + T) * dist (u j) (x j) ^ 2 - dist (x k) (u j) ^ 2 - T * dist (x k) o ^ 2) ≤
      ∑ k ∈ s, (T * dist (x j) b ^ 2 - T * dist (x k) b ^ 2) := by
    have : T / (1 + T) * dist (u j) (x j) ^ 2 ≤ dist b (u j) ^ 2 + T * dist (x j) b ^ 2 := by
      grw [dist_triangle_right (u j) (x j) b]
      rw [dist_comm b, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith [sq_nonneg (dist (u j) b - T * dist (x j) b)]
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul]; simp only [← mul_sum]
    have := mul_le_mul_of_nonneg_left this n.le
    have : 0 ≤ ∑ k ∈ s, dist (x k) b ^ 2 + T * (dist b o ^ 2 * #s) := by positivity
    linarith [h (u j), mul_le_mul_of_nonneg_left (h o) p.le]
  refine (sum_le_sum fun j _ => key j).trans_eq ?_
  simp only [sum_sub_distrib]; rw [sum_comm, sub_self]

theorem kernel_nonneg {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)] [∀ i, Nonpos (X i)] [∀ i, CompleteSpace (X i)] {l : Filter ι} [l.NeBot]
    {y : ∀ i, A → ℝ → X i} {K : A → A → ℝ}
    (h : ∀ z z' a b, Tendsto (fun i => dist (y i z a) (y i z' b) ^ 2) l (𝓝 (a ^ 2 * K z z - 2 * a * b * K z z' + b ^ 2 * K z' z')))
    (s : Finset I) (c : I → ℝ) (z : I → A) : 0 ≤ ∑ j ∈ s, ∑ k ∈ s, c j * c k * K (z j) (z k) := by
  obtain rfl | ne := s.eq_empty_or_nonempty
  · simp
  let Q j k := c j * c k * K (z j) (z k)
  have key {T : ℝ} (p : 0 < T) : ∑ j ∈ s, ∑ k ∈ s, (T * Q j j - T * Q k k - Q k k - 2 * T * Q k j) ≤ 0 := by
    refine le_of_tendsto' (x := l) (tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ => ?_) fun i =>
      sum_dist_le ne (fun j => y i (z j) (c j)) (fun j => y i (z j) (-T * c j)) (y i (z ne.choose) 0) p
    convert (((h _ _ _ _).const_mul _).sub (h _ _ _ _)).sub ((h _ _ _ _).const_mul _) using 2
    simp only [Q]; field_simp; ring
  refine le_of_tendsto (tendsto_id.const_div_atTop (-(∑ j ∈ s, ∑ k ∈ s, Q k k) / 2)) ((eventually_gt_atTop 0).mono fun T p => ?_)
  have := key p
  simp only [sum_sub_distrib, ← mul_sum] at this
  rw [sum_comm, sum_comm (f := fun j k => Q k j)] at this
  rw [id, div_le_iff₀ p]; linarith

theorem _root_.GaussianFoundations.Flag.kernel_nonneg {α : ι → Type*} [∀ i, Lattice (α i)] [∀ i, BoundedOrder (α i)] [∀ i, RankLattice (α i)] {l : Filter ι} [l.NeBot]
    {y : ∀ i, A → ℝ → Flag (α i)} {K : A → A → ℝ}
    (h : ∀ z z' a b, Tendsto (fun i => Flag.d2 (y i z a) (y i z' b) ^ 2) l (𝓝 (a ^ 2 * K z z - 2 * a * b * K z z' + b ^ 2 * K z' z')))
    (s : Finset I) (c : I → ℝ) (z : I → A) : 0 ≤ ∑ j ∈ s, ∑ k ∈ s, c j * c k * K (z j) (z k) :=
  Curved.kernel_nonneg (l := l) (y := fun i z a => Flag.Sq.mk ((y i z a).map Flag.Compl.emb)) (by simpa only [Flag.Sq.dist_eq, Flag.Compl.isEmb.d2]) s c z

end GaussianFoundations.Motives.Curved
