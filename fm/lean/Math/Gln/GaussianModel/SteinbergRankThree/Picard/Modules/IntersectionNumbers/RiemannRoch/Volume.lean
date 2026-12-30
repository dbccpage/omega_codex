import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.InvertibleBundles.Main
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.SingleScale.Main
import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.Tame

namespace SteinbergRankThree.Picard.Modules.Flat

open GaussianFoundations Maass Hodge Hodge.Variety Hodge.Family Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  {𝓕 : Family v.variety} {X : ℕ → Sys Ω} {ξ : v.variety.Cl}

theorem eventually_tendsto_cls (L : Approx ξ) : ∀ᶠ u : ℕ → ℝ in atTop, Tendsto (fun n => (u n)⁻¹ • v.variety.cls (L.bundle u n)) atTop (𝓝 ξ) := by
  choose N h using fun n => eventually_atTop.1 <| Metric.tendsto_nhds.1 ((tendsto_nat_ceil_mul_div_atTop (L.pos n).le).smul_const (v.variety.cls (L.X n))) _
    (Nat.one_div_pos_of_nat (n := n))
  refine (eventually_ge_atTop N).mono fun u l => L.tendsto.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
  rw [dist_comm, Approx.bundle, cls_pow (L.finite n), smul_smul, inv_mul_eq_div]
  exact (h n _ (l n)).le

variable (x : ∀ n, v.variety.Finite (X n)) (t : Tendsto (fun n => (𝓕.unit n)⁻¹ • v.variety.cls (X n)) 𝓕.𝒰 (𝓝 ξ))

include x t

theorem bogomolov {u K : ℝ} (z : 0 < u) (k : 1 ≤ K) : K * 𝓕.hull X u + 𝓕.hull X (u * K ^ 2) ≤ (K + 1) * √(u * (ξ ⬝ ξ)) := by
  have o : 𝓕.Over X := .of_forall fun n => (x n).over
  have f : Continuous fun a : v.variety.Cl => √(u * (a ⬝ a)) := (continuous_const.mul (continuous_id.hodgeDot continuous_id)).sqrt
  rw [← div_le_iff₀' (by positivity)]
  refine le_of_forall_pos_le_add fun ε e => le_of_tendsto ((((tendsto_term o.sourced z.le).const_mul K).add
    (tendsto_term o.sourced (by positivity))).div_const _) (𝓕.eventually_iff_eventually_pads.2 ?_)
  have near : Tendsto (fun η : ℝ => η • v.H + ξ) (𝓝[>] 0) (𝓝 ξ) := (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [((f.tendsto _).comp near).eventually_lt_const (lt_add_of_pos_right _ (half_pos e)), self_mem_nhdsWithin] with η h (w : 0 < η)
  filter_upwards [((f.tendsto _).comp (t.const_add _)).eventually_lt_const h] with n h
  have s := 𝓕.unit_pos n
  have c := ((v.tower.tendsto_pads (mul_pos w s)).const_smul (𝓕.unit n)⁻¹).add_const ((𝓕.unit n)⁻¹ • v.variety.cls (X n))
  rw [smul_smul, inv_mul_eq_div, mul_div_cancel_right₀ _ s.ne'] at c
  filter_upwards [((f.tendsto _).comp c).eventually_lt_const h, 𝓕.pad_over w n,
    (v.tower.eventually_pads (Q := (v.variety.Finite ·.1))).2 fun _ m _ => (v.tower.thin_fits m).mono fun _ => (·.finite),
    v.tower.isSharp.bogomolov v.tower.isTame (x n) (mul_pos w s) (mul_pos (pow_pos s 2) z) k (mul_pos (pow_pos s 2) (half_pos e))] with p h ⟨_, q⟩ y b
  have r (a : v.variety.Cl) : √(𝓕.unit n ^ 2 * u * (a ⬝ a)) = 𝓕.unit n ^ 2 * √(u * (((𝓕.unit n)⁻¹ • a) ⬝ ((𝓕.unit n)⁻¹ • a))) := by
    conv_rhs => rw [← Real.sqrt_sq (sq_nonneg (𝓕.unit n)), ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; simp; field_simp
  simp only [Function.comp_apply] at h
  grw [r, cls_mul y (x n), smul_add, h] at b
  simp only [term, ← mul_div_assoc, ← add_div, div_div]
  rw [div_le_iff₀ (by positivity)]
  simp only [mul_assoc] at b ⊢
  linarith

theorem dim_eq_of_le (z : 0 ≤ ξ ⬝ ξ) (l : ξ ⬝ ξ ≤ 𝓕.hull X (ξ ⬝ ξ)) : 𝓕.dim X = ξ ⬝ ξ := by
  have o : 𝓕.Over X := .of_forall fun n => (x n).over
  suffices h : ∀ Λ ≥ 0, 𝓕.hull X Λ ≤ ξ ⬝ ξ from (dim_le h).antisymm (l.trans (FiniteDim.hull_le ⟨_, h⟩ o.sourced z))
  intro Λ p
  obtain e | z := z.eq_or_lt
  · have := bogomolov x t (u := Λ + 1) (by positivity) le_rfl
    simp only [← e, one_pow, mul_one, mul_zero, Real.sqrt_zero] at this
    linarith [hull_mono o p (le_add_of_nonneg_right zero_le_one)]
  obtain ⟨K, k, big⟩ := ((eventually_ge_atTop 1).and (((tendsto_pow_atTop two_ne_zero).const_mul_atTop z).eventually_ge_atTop Λ)).exists
  have := bogomolov x t z k
  rw [Real.sqrt_mul_self z.le] at this
  nlinarith [hull_mono o p big]

end SteinbergRankThree.Picard.Modules.Flat
