import Gln.Reciprocity.FontaineMazur.BaseCurve.TailFamily.Defs
import Gln.Reciprocity.FontaineMazur.BaseCurve.Tail.Basic

noncomputable section

open Filter Topology Real MeasureTheory MetricLattice CatZeroCone EuclideanCone FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.FirstCurve

variable {L : ℕ} {F F' : Finset ℕ}

@[simp] theorem coe_weight (L : ℕ) : (weight L : ℝ) = (L : ℝ) ^ 49 := by simp [weight]

theorem width_pos (hL : 2 ≤ L) : 0 < width L := by unfold width; positivity

theorem width_le (hL : 2 ≤ L) : width L ≤ 1 / 1000 := by
  have : (2 : ℝ) ≤ L := mod_cast hL
  calc width L ≤ ((2 : ℝ) ^ 24)⁻¹ := by unfold width; gcongr
    _ ≤ _ := by norm_num

theorem tendsto_width : Tendsto width atTop (𝓝 0) :=
  ((tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop

theorem kappa_eq (L : ℕ) (F : Finset ℕ) : kappa L F = F.card / (2 * (L : ℝ) ^ 23) := by
  obtain rfl | pos := L.eq_zero_or_pos
  · simp [kappa]
  · rw [kappa, coe_weight, width]; field_simp

theorem kappa_nonneg (L : ℕ) (F : Finset ℕ) : 0 ≤ kappa L F := by rw [kappa_eq]; positivity

theorem IsLong.card_pos (h : IsLong L F) : 0 < F.card := (Nat.two_pow_pos L).trans_le h.le_card

theorem IsLong.kappa_pos (h : IsLong L F) (hL : 2 ≤ L) : 0 < kappa L F := by
  have := h.card_pos
  rw [kappa_eq]; positivity

theorem eventually_pow_le_card (C : ℝ) (A : ℕ) : ∀ᶠ L : ℕ in atTop, ∀ F, IsLong L F → C * (L : ℝ) ^ A ≤ F.card := by
  have := (tendsto_pow_const_div_const_pow_of_one_lt A one_lt_two).const_mul C
  filter_upwards [this.eventually_le_const (u := 1) (by simp)] with L h F hF
  rw [← mul_div_assoc, div_le_one (by positivity)] at h
  exact h.trans (mod_cast hF.le_card)

theorem eventually_exp_neg_sq_le {c : ℝ} (pos : 0 < c) (A : ℕ) :
    ∀ᶠ L : ℕ in atTop, exp (-(c * (L : ℝ) ^ 2)) ≤ 1 / (L : ℝ) ^ A := by
  have := tendsto_pow_const_div_const_pow_of_one_lt A (one_lt_exp_iff.2 pos)
  filter_upwards [this.eventually_le_const one_pos, eventually_gt_atTop 0] with L h hL
  rw [div_le_one (by positivity), ← exp_nat_mul, mul_comm] at h
  rw [exp_neg, one_div]
  refine inv_anti₀ (by positivity) (h.trans ?_)
  gcongr
  exact le_self_pow₀ (mod_cast hL) two_ne_zero

namespace Stairs

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} (S : Stairs G.toBundle P)

theorem long_mem (L : ℕ) (u : ℝ) : S.long L u ∈ S.cone := S.isSubcone.smul_mem _ _ (S.thin_mem ..)

theorem short_mem (L : ℕ) (u : ℝ) : S.short L u ∈ S.cone := S.isSubcone.smul_mem _ _ (S.stairs_mem ..)

theorem profile_mem (L : ℕ) (u : ℝ) (i : ℕ) : S.profile L u i ∈ S.cone := by
  unfold profile; split_ifs
  exacts [S.short_mem .., S.long_mem ..]

@[simp] theorem profile_zero (L : ℕ) (u : ℝ) : S.profile L u 0 = S.short L u := rfl

theorem profile_of_ne (L : ℕ) (u : ℝ) {i : ℕ} (h : i ≠ 0) : S.profile L u i = S.long L u := if_neg h

theorem inner_translates {n h : ℝ} (hn : 0 < n) (n_le : n ≤ 1 / 2) (pos : 0 < h) (le : h ≤ 1 / 2) (u v : ℝ) :
    ⟪S.stairs n u (u + h), S.stairs n v (v + h)⟫ = h * n ^ 3 / 3 * max (1 - h⁻¹ * |u - v|) 0 := by
  rw [S.inner_of_fits (fits_small (by linarith) le) hn le_rfl (by linarith) (by linarith) (by simp) (by simp)]
  have : max (min (u + h) (v + h) - max u v) 0 = h * max (1 - h⁻¹ * |u - v|) 0 := by
    rw [mul_max_of_nonneg _ _ pos.le, mul_zero, mul_sub, mul_inv_cancel_left₀ pos.ne', min_add_add_right,
      ← max_sub_min_eq_abs']
    ring_nf
  rw [this]; ring

theorem short_width_le (hL : 2 ≤ L) : width L / 4 ^ L ≤ 1 / 2 :=
  (div_le_self (width_pos hL).le (one_le_pow₀ (by norm_num))).trans (by linarith [width_le hL])

theorem inner_long (hL : 2 ≤ L) (u v : ℝ) :
    ⟪S.long L u, S.long L v⟫ = (L : ℝ) ^ 2 / 3 * max (1 - (L : ℝ) ^ 24 * |u - v|) 0 := by
  have le : width L ≤ 1 / 2 := by linarith [width_le hL]
  simp only [long, thin, inner_smul_smul, S.inner_translates (width_pos hL) le (width_pos hL) le]
  rw [← mul_assoc, coe_weight, width, inv_inv]
  congr 1; field_simp

theorem inner_short (hL : 2 ≤ L) (u v : ℝ) :
    ⟪S.short L u, S.short L v⟫ = (L : ℝ) ^ 2 / 3 * max (1 - 4 ^ L * (L : ℝ) ^ 24 * |u - v|) 0 := by
  have le : width L ≤ 1 / 2 := by linarith [width_le hL]
  have pos := width_pos hL
  simp only [short, inner_smul_smul, S.inner_translates pos le (by positivity) (short_width_le hL)]
  rw [← mul_assoc, width, inv_div, div_inv_eq_mul, add_sub_add_right_eq_sub]
  congr 1
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  push_cast [coe_weight]; field_simp

theorem norm_profile_sq (hL : 2 ≤ L) (u : ℝ) (i : ℕ) : ‖S.profile L u i‖ ^ 2 = (L : ℝ) ^ 2 / 3 := by
  rw [← inner_self, profile]
  split_ifs <;> simp [S.inner_long hL, S.inner_short hL]

theorem profileSum_eq_copySum (h : 0 ∉ F) (L : ℕ) (u : ℝ) : S.profileSum L F u = G.copySum F fun _ => weight L • S.thin (width L) u :=
  G.copySum_congr fun _ hi => S.profile_of_ne L u (ne_of_mem_of_not_mem hi h)

theorem isGaussian_profileSum (L : ℕ) (F : Finset ℕ) (u : ℝ) : (S.profileSum L F u).IsGaussian :=
  S.isGaussian_copySum fun _ _ => S.profile_mem ..

theorem jointlyGaussian_profileSum (L : ℕ) (F F' : Finset ℕ) (u v : ℝ) : (S.profileSum L F u).JointlyGaussian (S.profileSum L F' v) :=
  S.jointlyGaussian_copySum (fun _ _ => S.profile_mem ..) fun _ _ => S.profile_mem ..

theorem norm_profileSum_sq (hL : 2 ≤ L) (F : Finset ℕ) (u : ℝ) : ‖S.profileSum L F u‖ ^ 2 = F.card * ((L : ℝ) ^ 2 / 3) := by
  simp [profileSum, S.norm_copySum_sq fun i _ => S.profile_mem L u i, S.norm_profile_sq hL]

theorem norm_profileSum_sq_le (hL : 2 ≤ L) (h : F.card ≤ 4 ^ L + 1) (u : ℝ) :
    ‖S.profileSum L F u‖ ^ 2 ≤ cutoff L - (L : ℝ) ^ 2 := by
  have sq : L ^ 2 ≤ 2 * 2 ^ L := by
    clear h
    induction L, hL using Nat.le_induction with
    | base => norm_num
    | succ n _ ih => have := n.lt_two_pow_self; rw [pow_succ 2]; linarith
  have sq : (L : ℝ) ^ 2 ≤ 2 * 2 ^ L := mod_cast sq
  have card : (F.card : ℝ) ≤ 4 ^ L + 1 := mod_cast h
  have big : (4 : ℝ) ^ 2 ≤ 4 ^ L := pow_le_pow_right₀ (by norm_num) hL
  rw [S.norm_profileSum_sq hL, cutoff, show (8 : ℝ) = 2 * 4 by norm_num, mul_pow]
  have : (L : ℝ) ^ 2 * (F.card / 3 + 1) ≤ 2 * 2 ^ L * (4 ^ L / 2) := by gcongr; linarith
  linarith

theorem le_val_tail_profileSum (hL : 2 ≤ L) (h : F.card ≤ 4 ^ L + 1) (u : ℝ) :
    exp (-cutoff L) * (1 - exp (-(L : ℝ) ^ 2)) ≤ val (tail G (cutoff L) (S.profileSum L F u)) := by
  refine le_trans ?_ (le_val_tail (S.isGaussian_profileSum ..) _)
  gcongr
  linarith [S.norm_profileSum_sq_le hL h u]

theorem val_tails_le (L : ℕ) (F : Finset ℕ) (u : ℝ) : val (S.tails L F u) ≤ exp (-cutoff L) :=
  val_tail_le (S.isGaussian_profileSum ..) _

theorem le_val_tails (hL : 2 ≤ L) (h : IsLong L F) (u : ℝ) :
    exp (-cutoff L) * (1 - exp (-(L : ℝ) ^ 2)) ≤ val (S.tails L F u) :=
  S.le_val_tail_profileSum hL ((Finset.card_insert_le ..).trans (Nat.succ_le_succ h.card_le)) u

theorem inner_copySum_profileSum {x : ℕ → RealFiltration G.Sub} (zero : 0 ∉ F) (le : F' ⊆ F)
    (hx : ∀ i ∈ F', x i ∈ S.cone) (u : ℝ) :
    ⟪G.copySum F' x, S.profileSum L (insert 0 F) u⟫ = ∑ i ∈ F', ⟪x i, S.long L u⟫ := by
  rw [profileSum, S.inner_copySum hx, Finset.inter_eq_left.2 (le.trans (Finset.subset_insert ..))]
  exact Finset.sum_congr rfl fun i hi => by rw [S.profile_of_ne L u (ne_of_mem_of_not_mem (le hi) zero)]

theorem norm_copySum_sq_le_card {x : ℕ → RealFiltration G.Sub} (le : F' ⊆ F)
    (hx : ∀ i ∈ F', x i ∈ S.cone ∧ ‖x i‖ ≤ 1) : ‖G.copySum F' x‖ ^ 2 ≤ F.card := by
  rw [S.norm_copySum_sq fun i hi => (hx i hi).1]
  refine (Finset.sum_le_sum fun i hi => pow_le_one₀ (EuclideanCone.norm_nonneg _) (hx i hi).2).trans ?_
  simpa using Finset.card_le_card le

theorem eventually_deviation_le : ∀ᶠ L : ℕ in atTop, ∀ F, IsLong L F →
    exp (-(kappa L F / (L : ℝ) ^ 12) ^ 2 / (2 * F.card)) ≤ 1 / (L : ℝ) ^ 12 := by
  filter_upwards [eventually_pow_le_card 8 72, eventually_exp_neg_sq_le one_pos 12, eventually_gt_atTop 0]
    with L card small pos F hF
  refine le_trans ?_ small
  have := hF.card_pos
  rw [exp_le_exp, neg_div, neg_le_neg_iff, kappa_eq]
  field_simp
  linarith [card F hF]

theorem eventually_val_tails_inf_step_le : ∀ᶠ L : ℕ in atTop, ∀ F, IsLong L F → ∀ F' ⊆ F,
    ∀ (x : ℕ → RealFiltration G.Sub) (t u : ℝ), (∀ i ∈ F', x i ∈ S.cone ∧ ‖x i‖ ≤ 1) →
    ∑ i ∈ F', ⟪x i, S.long L u⟫ + kappa L F / (L : ℝ) ^ 12 ≤ t →
    val (S.tails L F u ⊓ G.tensor.left ((G.copySum F' x).step t)) ≤ exp (-cutoff L) / (L : ℝ) ^ 12 := by
  filter_upwards [eventually_deviation_le] with L small F hF F' le x t u hx ht
  have mem i hi := (hx i hi).1
  have := kappa_nonneg L F
  rw [← S.inner_copySum_profileSum hF.zero le mem] at ht
  refine (val_tail_inf_le (S.isGaussian_profileSum ..) _ _).trans ?_
  rw [div_eq_mul_one_div]
  gcongr
  exact (tailShare_step_le (S.jointlyGaussian_copySum mem fun _ _ => S.profile_mem ..)
    (S.norm_copySum_sq_le_card le hx) (by positivity) ht).trans (small F hF)

theorem eventually_relVal_tails_step_le : ∀ᶠ L : ℕ in atTop, ∀ F, IsLong L F → ∀ F' ⊆ F,
    ∀ (x : ℕ → RealFiltration G.Sub) (t u : ℝ), (∀ i ∈ F', x i ∈ S.cone ∧ ‖x i‖ ≤ 1) →
    t + kappa L F / (L : ℝ) ^ 12 ≤ ∑ i ∈ F', ⟪x i, S.long L u⟫ →
    relVal (S.tails L F u) (G.tensor.left ((G.copySum F' x).step t)) ≤ exp (-cutoff L) / (L : ℝ) ^ 12 := by
  filter_upwards [eventually_deviation_le] with L small F hF F' le x t u hx ht
  have mem i hi := (hx i hi).1
  have := kappa_nonneg L F
  rw [← S.inner_copySum_profileSum hF.zero le mem] at ht
  refine (relVal_tail_step_le (S.jointlyGaussian_copySum mem fun _ _ => S.profile_mem ..)
    (S.norm_copySum_sq_le_card le hx) (by positivity) ht _).trans ?_
  grw [small F hF, mul_one_div]

end Stairs

end FontaineMazurTheory.FirstCurve
