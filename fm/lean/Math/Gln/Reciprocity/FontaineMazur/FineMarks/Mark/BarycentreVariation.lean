import Gln.Reciprocity.FontaineMazur.Traces.Barycentre
import Gln.Reciprocity.FontaineMazur.Traces.PrimesInIntervals

noncomputable section

open Finset Filter Topology Real CatZeroCone EuclideanCone FontaineMazurTheory.Traces
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Fine

variable {Ω : Type} [Finite Ω] [Nonempty Ω] {M : Model} {s t : Finset ℕ} {B c : ℝ}
  {z : ∀ p, M.Place p → M.Point Ω} {η η' : M.Point Ω}

theorem dist_le_weight_sdiff (h : M.IsBarycentre s B z η) (h' : M.IsBarycentre t B z η') (sub : t ⊆ s) (hc : 0 ≤ c)
    (le : ∀ p v, ‖z p v‖ ≤ c) : dist η η' ≤ weight (s \ t) * c := by
  have split (y) : M.gain (s \ t) B z y + M.gain t B z y = M.gain s B z y := sum_sdiff sub
  have : M.gain (s \ t) B z η - M.gain (s \ t) B z η' ≤ weight (s \ t) * (c * dist η η') := by
    rw [Model.gain, Model.gain, ← M.integral_sub]
    exact M.integral_le fun p _ v => (le_abs_self _).trans
      (((M.atDepth v _).abs_pair_sub_le_left ..).trans (by gcongr; exact le p v))
  have sq : dist η η' ^ 2 = ‖η‖ ^ 2 + ‖η'‖ ^ 2 - 2 * ⟪η, η'⟫ := by simpa using M.innerPairing.dis_sq_eq_norm_sq_add_sub_pair η η'
  have a := h.le_inner h'
  have b := h'.le_inner h
  rw [EuclideanCone.inner_comm] at b
  have nonneg := mul_nonneg (Window.weight_nonneg (s \ t)) hc
  by_contra! lt
  nlinarith [split η, split η']

theorem dist_smul_self_le {P : Points} (x : P.Point Ω) {a : ℝ≥0} (one : 1 ≤ (a : ℝ)) (le : ‖x‖ ≤ c) :
    dist x (a • x) ≤ (a - 1) * c := by
  have := P.innerPairing.dis_sq_eq_norm_sq_add_sub_pair (a • x) x
  have n := P.innerPairing.pair_self (a • x)
  rw [Points.Pairing.smul_pair] at this n
  rw [Points.innerPairing_pair, EuclideanCone.inner_comm, ← Points.innerPairing_pair, Points.Pairing.smul_pair] at n
  simp only [Points.innerPairing_dis_eq_dist, Points.Pairing.pair_self] at this n
  refine le_trans (b := (a - 1) * ‖x‖) (abs_le_of_sq_le_sq' ?_ (mul_nonneg (by linarith) (EuclideanCone.norm_nonneg x))).2
    (by gcongr)
  rw [dist_comm]; linarith

theorem eventually_weight_window_le {θ : ℝ} (pos : 0 < θ) : ∀ᶠ X in atTop, weight (window θ X) ≤ 2 * θ := by
  obtain ⟨C, h⟩ := Window.abs_weight_sub_le
  filter_upwards [eventually_ge_atTop (max 2 θ⁻¹ ^ C)] with X hX
  linarith [(abs_le.1 (h (le_max_left ..) hX pos.le)).2, inv_le_of_inv_le₀ pos (le_max_right 2 θ⁻¹)]

theorem exists_dist_barycentre_le (hc : 0 ≤ c) {ε : ℝ} (hε : 0 < ε) : ∃ θ > 0, ∀ᶠ X in atTop,
    ∀ {M : Model} {Ω : Type} [Finite Ω] [Nonempty Ω] {z z' : ∀ p, M.Place p → M.Point Ω} {η η' u}, 0 ≤ u → u ≤ θ →
      M.IsBarycentre (window 1 X) X z η → M.IsBarycentre (window 1 (exp u * X)) (exp u * X) z' η' →
      (∀ p v, ‖z p v‖ ≤ c) → (∀ p v, ‖z' p v‖ ≤ c) → (∀ p ∈ window 1 X, ∀ v, dist (z p v) (z' p v) ≤ θ) →
      dist η η' ≤ ε := by
  have cont : Continuous fun θ : ℝ => 2 * θ * c + 4 * (θ + (exp θ - 1) * c) + (exp θ - 1) * (4 * c) + 2 * θ * c := by
    fun_prop
  obtain ⟨θ, hθ, small⟩ := ((cont.tendsto' 0 0 (by simp)).eventually_le_const hε).exists_gt
  refine ⟨θ, hθ, ?_⟩
  filter_upwards [eventually_weight_window_le hθ, eventually_gt_atTop 0,
    (tendsto_id.const_mul_atTop (exp_pos 1)).eventually (eventually_weight_window_le hθ)]
    with X w₁ hX w₂ M Ω _ _ z z' η η' u hu le h h' hz hz' near
  set t := window 1 X ∩ window 1 (exp u * X) with ht
  have prime : ∀ p ∈ t, p.Prime := fun p hp => h.prime p (mem_inter.1 hp).1
  have four : weight t ≤ 4 := (Window.weight_mono inter_subset_left).trans (Window.weight_le_four le_rfl hX)
  have one := one_le_exp hu
  have big : exp u ≤ exp θ := by gcongr
  obtain ⟨ζ, k⟩ := M.exists_isBarycentre prime h.pos z
  obtain ⟨ζ', k'⟩ := M.exists_isBarycentre prime h'.pos z'
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ) = exp u := ⟨⟨_, (exp_pos u).le⟩, rfl⟩
  have k'' := k'.smul (a := a) (NNReal.coe_pos.1 (ha ▸ exp_pos u))
  rw [ha, mul_div_cancel_left₀ _ (exp_ne_zero u)] at k''
  have d₁ : dist η ζ ≤ 2 * θ * c := by
    refine (dist_le_weight_sdiff h k inter_subset_left hc hz).trans ?_
    gcongr
    refine (Window.weight_mono fun p hp => ?_).trans w₁
    simp only [ht, Finset.mem_sdiff, mem_inter, mem_window] at hp ⊢
    refine ⟨hp.1.1, hp.1.2.1, not_le.1 fun ge => hp.2 ⟨hp.1, hp.1.1, by nlinarith, hp.1.2.2.trans_le ?_⟩⟩
    gcongr; nlinarith
  have d₂ : dist ζ (a • ζ') ≤ 4 * (θ + (exp θ - 1) * c) := by
    refine (k.dist_le k'').trans ((M.integral_le (c := θ + (exp θ - 1) * c) fun p hp v => ?_).trans
      (mul_le_mul_of_nonneg_right four (by nlinarith)))
    refine (dist_triangle _ (z' p v) _).trans (add_le_add (near p (mem_inter.1 hp).1 v) ?_)
    exact (dist_smul_self_le _ (ha ▸ one) (hz' p v)).trans (by rw [ha]; gcongr)
  have d₃ : dist ζ' (a • ζ') ≤ (exp θ - 1) * (4 * c) :=
    (dist_smul_self_le (c := 4 * c) _ (ha ▸ one) ((k'.norm_le fun p _ => hz' p).trans (by gcongr))).trans
      (by rw [ha]; gcongr)
  have d₄ : dist η' ζ' ≤ 2 * θ * c := by
    refine (dist_le_weight_sdiff h' k' inter_subset_right hc hz').trans ?_
    gcongr
    refine (Window.weight_mono fun p hp => ?_).trans w₂
    simp only [ht, Finset.mem_sdiff, mem_inter, mem_window, id] at hp ⊢
    refine ⟨hp.1.1, not_lt.1 fun lt => hp.2 ⟨⟨hp.1.1, by nlinarith [hp.1.2.1], lt⟩, hp.1⟩, hp.1.2.2.trans_le ?_⟩
    rw [mul_left_comm]; gcongr
  linarith [dist_triangle η ζ (a • ζ'), dist_triangle η' ζ' (a • ζ'), dist_triangle_right η η' (a • ζ')]

end FontaineMazurTheory.Fine
