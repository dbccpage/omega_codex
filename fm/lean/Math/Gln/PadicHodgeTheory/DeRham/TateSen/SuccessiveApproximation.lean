import Mathlib

noncomputable section

open Filter Topology

namespace DeRhamLocal.MatAux

section
variable {W : Type} [NormedAddCommGroup W] [IsUltrametricDist W]

theorem add_le {x y : W} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem sub_le {x y : W} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact add_le hx (by rwa [norm_neg])
end

variable {H W : Type} [Group H] [NormedAddCommGroup W] [IsUltrametricDist W] [DistribMulAction H W]

theorem step (iso : ∀ (h : H) (w : W), ‖h • w‖ ≤ ‖w‖) {c : ℝ} (one : 1 ≤ c)
    (trace : ∀ (w : W) (η : ℝ), 0 < η → ∃ (J : Subgroup H) (_ : J.FiniteIndex) (m : W →+ W),
      (∀ u ∈ J, ‖u • w - w‖ ≤ η) ∧ (∀ x, ‖m x‖ ≤ c * ‖x‖) ∧ (∀ u ∈ J, ∀ x, u • m x = m (u • x)) ∧
      ∀ x, ∑ᶠ h : H ⧸ J, h.out • m (h.out⁻¹ • x) = x)
    (w : W) (δ : ℝ) (pos : 0 < δ) (near : ∀ h : H, ‖h • w - w‖ ≤ δ) :
    ∃ w₁, (∀ h : H, ‖h • w₁ - w₁‖ ≤ δ / 2) ∧ ‖w₁ - w‖ ≤ c * δ := by
  have c0 : 0 < c := by linarith
  obtain ⟨J, hJ, m, h1, h2, h3, h4⟩ := trace w (δ / (2 * c)) (by positivity)
  haveI : Finite (H ⧸ J) := Subgroup.finite_quotient_of_finiteIndex
  haveI : Fintype (H ⧸ J) := Fintype.ofFinite _
  refine ⟨∑ q : H ⧸ J, q.out • m w, fun g => ?_, ?_⟩
  · have e : ∑ q : H ⧸ J, q.out • m w = ∑ q : H ⧸ J, (g • q).out • m w :=
      (Equiv.sum_comp (MulAction.toPerm g) (fun q : H ⧸ J => q.out • m w)).symm
    rw [Finset.smul_sum]
    conv_lhs => rw [e]
    rw [← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun q _ => ?_
    have hu : (g • q).out⁻¹ * (g * q.out) ∈ J := by
      rw [← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul, MulAction.Quotient.mk_smul_out]
    have e2 : g • q.out • m w - (g • q).out • m w
        = (g • q).out • m (((g • q).out⁻¹ * (g * q.out)) • w - w) := by
      rw [map_sub, ← h3 _ hu, smul_sub, smul_smul, smul_smul, mul_inv_cancel_left]
    rw [e2]
    refine (iso _ _).trans ((h2 _).trans ?_)
    refine (mul_le_mul_of_nonneg_left (h1 _ hu) c0.le).trans (le_of_eq ?_)
    field_simp
  · have e := h4 w
    rw [finsum_eq_sum_of_fintype] at e
    have e' : ∑ q : H ⧸ J, q.out • m w - w
        = ∑ q : H ⧸ J, q.out • m w - ∑ q : H ⧸ J, q.out • m (q.out⁻¹ • w) := by rw [e]
    rw [e', ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun q _ => ?_
    rw [← smul_sub, ← map_sub]
    refine (iso _ _).trans ((h2 _).trans (mul_le_mul_of_nonneg_left ?_ c0.le))
    rw [norm_sub_rev]
    exact near _

theorem limit [CompleteSpace W] (iso : ∀ (h : H) (w : W), ‖h • w‖ ≤ ‖w‖) {c : ℝ} (one : 1 ≤ c)
    (st : ∀ (w : W) (δ : ℝ), 0 < δ → (∀ h : H, ‖h • w - w‖ ≤ δ) →
      ∃ w₁, (∀ h : H, ‖h • w₁ - w₁‖ ≤ δ / 2) ∧ ‖w₁ - w‖ ≤ c * δ)
    {w : W} {δ : ℝ} (pos : 0 < δ) (near : ∀ h : H, ‖h • w - w‖ ≤ δ) :
    ∃ w', (∀ h : H, h • w' = w') ∧ ‖w' - w‖ ≤ c * δ := by
  have c0 : 0 < c := by linarith
  choose! f f1 f2 using st
  let s : ℕ → W := fun n => Nat.rec w (fun n x => f x (δ / 2 ^ n)) n
  have s0 : s 0 = w := rfl
  have ss : ∀ n, s (n + 1) = f (s n) (δ / 2 ^ n) := fun _ => rfl
  have p : ∀ n : ℕ, 0 < δ / 2 ^ n := fun n => by positivity
  have a : ∀ n, ∀ h : H, ‖h • s n - s n‖ ≤ δ / 2 ^ n := by
    intro n
    induction n with
    | zero => simpa [s0] using near
    | succ n ih =>
      intro h
      rw [ss, pow_succ, ← div_div]
      exact f1 _ _ (p n) ih h
  have b : ∀ n, ‖s (n + 1) - s n‖ ≤ c * (δ / 2 ^ n) := fun n => by
    rw [ss]; exact f2 _ _ (p n) (a n)
  have d : ∀ n, ‖s n - w‖ ≤ c * δ := by
    intro n
    induction n with
    | zero => rw [s0, sub_self, norm_zero]; positivity
    | succ n ih =>
      rw [← sub_add_sub_cancel _ (s n)]
      refine add_le ((b n).trans (mul_le_mul_of_nonneg_left ?_ c0.le)) ih
      exact div_le_self pos.le (one_le_pow₀ one_le_two)
  have cs : CauchySeq s := by
    refine cauchySeq_of_le_geometric_two (C := 2 * (c * δ)) fun n => ?_
    rw [dist_comm, dist_eq_norm]
    refine (b n).trans (le_of_eq ?_)
    field_simp
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete cs
  refine ⟨l, fun h => ?_, le_of_tendsto' (hl.sub_const w).norm d⟩
  have ct : Continuous fun x : W => h • x := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, NNReal.coe_one, one_mul]
    exact iso _ _
  have t1 : Tendsto (fun n => ‖h • s n - s n‖) atTop (𝓝 ‖h • l - l‖) :=
    (((ct.tendsto l).comp hl).sub hl).norm
  have t2 : Tendsto (fun n : ℕ => δ / 2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' t1 t2 fun n => a n h))

end DeRhamLocal.MatAux
