import Gln.Reciprocity.FontaineMazur.BaseCurve.TailFamily.ContinuityCongruencesHeights
import Gln.Reciprocity.FontaineMazur.Ground.Product.LatticesInProducts

noncomputable section

open Filter Topology Real MeasureTheory MetricLattice CatZeroCone EuclideanCone FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.FirstCurve

namespace Stairs

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} (S : Stairs G.toBundle P)

theorem eventually_vanishes_step : ∀ᶠ L : ℕ in atTop, ∀ F, IsLong L F → ∀ F' ⊆ F, ∀ m a b u s t : ℝ,
    Fits (m + width L) (b - a) → width L ≤ m → a < u → u + width L < b → 0 ≤ s →
    t + s + 3 * (kappa L F / (L : ℝ) ^ 12) ≤ kappa L F' * (m - width L / 3) →
    Vanishes P (S.tails L F) (G.tensor.left ((G.copySum F' fun _ => S.stairs m a b).step t)) u s
      (3 * (exp (-cutoff L) / (L : ℝ) ^ 12)) := by
  filter_upwards [eventually_ge_atTop 2, S.eventually_relVal_tails_step_le]
    with L hL inside F hF F' sub m a b u s t fits le au ub hs level
  have ι_pos := width_pos hL
  have ι_le : width L ≤ 1 / 2 := by linarith [width_le hL]
  have hm := ι_pos.trans_le le
  have inside {a' b'} (lt : a' < b') (le : b' - a' ≤ b - a) (t y) := inside F hF F' sub (fun _ => S.stairs m a' b') t y
    fun _ _ => ⟨S.stairs_mem .., S.norm_le_one (fits.mono (by linarith) le) hm lt⟩
  set d := kappa L F / (L : ℝ) ^ 12
  set e := exp (-cutoff L) / (L : ℝ) ^ 12
  set X := fun a b => G.copySum F' fun _ => S.stairs m a b with hX
  have side {a' b'} (lt : a' < b') (le : b' - a' ≤ b - a) :
      Vanishes P (S.tails L F) (G.tensor.left ((X a' b').step (-d))) u s e := by
    refine .of_relVal_le hs fun y => inside lt le _ y ?_
    have := S.inner_thin_nonneg (fits.mono le_rfl le) ι_pos ι_le hm lt y
    rw [neg_add_cancel, long, EuclideanCone.inner_smul_right]
    positivity
  have middle : Vanishes P (S.tails L F) (G.tensor.left ((X u (u + width L)).step (t + 2 * d))) u s e := by
    refine .of_red_le hs fun p hp => ⟨_, inside (a' := u + log p) (b' := u + width L + log p) (by linarith)
      (by linarith) (t + 2 * d + s) _ ?_, G.tensor.red_left_le ?_⟩
    · rw [long, EuclideanCone.inner_smul_right, S.inner_thin (fits.mono le_rfl (by linarith)) ι_pos ι_le le (by linarith),
        add_right_comm u (width L), min_self, max_self, add_sub_cancel_left, max_eq_left ι_pos.le, Finset.sum_const,
        nsmul_eq_mul]
      rw [kappa] at level
      linarith
    · have nonneg : 0 ≤ exp u • P p := smul_nonneg (exp_pos u).le (P.nonneg p)
      have := (G.congruentMod_copySum (s := F') nonneg fun _ _ => S.congruentMod_stairs (b := u + width L) hp hm
        (by linarith [fits.le]) (by linarith) (by linarith)).symm.red_le nonneg (t + 2 * d + s) hs
      rwa [add_sub_cancel_right, smul_smul] at this
  refine (((side au (by linarith)).inf middle hs).inf (side ub (by linarith)) hs).mono ?_ (by linarith)
  rw [← InfHomClass.map_inf, ← InfHomClass.map_inf]
  refine OrderHomClass.mono G.tensor.left ?_
  grw [RealFiltration.step_inf_step_le_step_coneAdd, RealFiltration.step_inf_step_le_step_coneAdd]
  simp only [hX, G.copySum_coneAdd]
  rw [S.stairs_add (fits.mono (by linarith) (by linarith)) hm au (by linarith),
    S.stairs_add (fits.mono (by linarith) le_rfl) hm (by linarith) ub]
  exact RealFiltration.antitone_step _ (by linarith)

theorem eventually_exists_section : ∀ᶠ L : ℕ in atTop, ∀ F, IsLong L F → ∃ (N : G.Sub) (D : ℝ → ℝ),
    Regular D ∧ 0 ≤ D ∧ kappa L F * (1 - 8 / (L : ℝ) ^ 12) < deg D ∧
    (∀ u, Vanishes P (S.tails L F) N u (D u) (3 * (exp (-cutoff L) / (L : ℝ) ^ 12))) ∧
    ∀ᶠ y in atTop, exp (-cutoff L) * (1 - 2 / (L : ℝ) ^ 12) ≤ relVal (S.tails L F y) N := by
  filter_upwards [eventually_ge_atTop 2, S.eventually_vanishes_step, S.eventually_val_tails_inf_step_le,
    eventually_exp_neg_sq_le one_pos 12] with L hL vanishes misses small F hF
  have two : (2 : ℝ) ≤ L := mod_cast hL
  have ι_pos := width_pos hL
  have κ_pos := hF.kappa_pos hL
  simp only [div_eq_mul_inv _ ((L : ℝ) ^ 12), one_mul] at *
  have ι_lt : width L < ((L : ℝ) ^ 12)⁻¹ := inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (by linarith) (by norm_num))
  have ε_le : ((L : ℝ) ^ 12)⁻¹ ≤ ((2 : ℝ) ^ 12)⁻¹ := by gcongr
  generalize ((L : ℝ) ^ 12)⁻¹ = ε at *
  have ε_pos := ι_pos.trans ι_lt
  have l₁ := log_two_gt_d9
  have l₂ := log_two_lt_d9
  have n₁ : 1 ≤ 1 / log 2 := (fits_small le_rfl le_rfl).le
  have n₂ : 1 / log 2 ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have fits : Fits (1 / log 2 - width L + width L) (log 2 - 0) := fits_two (by simp) (by simp)
  have hs : 0 ≤ kappa L F * (1 / log 2 - 6 * ε) := mul_nonneg κ_pos.le (by linarith)
  refine ⟨G.tensor.left ((G.copySum F fun _ => S.stairs (1 / log 2 - width L) 0 (log 2)).step (kappa L F * ε)),
    (kappa L F * (1 / log 2 - 6 * ε)) • block 0 (log 2 - ε), ((IsStep.block ..).smul _).regular,
    smul_nonneg hs (block_nonneg _ _), ?_, fun u => .block fun ge le => ?_, ?_⟩
  · rw [deg_smul, deg_block (by linarith), mul_assoc]
    gcongr
    have : 1 / log 2 * log 2 = 1 := by field_simp
    nlinarith
  · exact vanishes F hF F subset_rfl _ _ _ _ _ _ fits (by linarith) ge (by linarith) hs (by nlinarith)
  · filter_upwards [eventually_ge_atTop (log 2)] with y hy
    have := misses F hF F subset_rfl (fun _ => S.stairs (1 / log 2 - width L) 0 (log 2)) (kappa L F * ε) y
      (fun _ _ => ⟨S.stairs_mem .., S.norm_le_one (fits.mono (by linarith) le_rfl) (by linarith) (by linarith)⟩) (by
        rw [long, EuclideanCone.inner_smul_right, S.inner_thin fits ι_pos (by linarith) (by linarith) (by linarith),
          max_eq_right (by linarith [min_le_right (y + width L) (log 2), le_max_left y 0])]
        simp)
    unfold relVal
    linarith [S.le_val_tails hL hF y, mul_le_mul_of_nonneg_left small (exp_pos (-cutoff L)).le]

theorem exists_bezout : ∃ C, ∀ᶠ L : ℕ in atTop, ∀ F, IsLong L F → ∀ (M : G.Sub) (D : ℝ → ℝ) (η e : ℝ),
    Regular D → 0 ≤ D → 0 ≤ η → kappa L F * (1 + η) < deg D → (∀ u, Vanishes P (S.tails L F) M u (D u) e) →
    ∀ u, η * relVal (S.tails L F u) M ≤ C * (exp (-cutoff L) / (L : ℝ) ^ 12) + (1 + η) * e := by
  obtain ⟨C, height⟩ := S.exists_degGE_tails
  refine ⟨C + 13, ?_⟩
  filter_upwards [eventually_ge_atTop 2, height, S.eventually_exists_section]
    with L hL height section' F hF M D η e hD nonneg hη lt hM u
  obtain ⟨N, D₀, hD₀, nonneg₀, lt₀, hN, misses⟩ := section' F hF
  have two : (2 : ℝ) ≤ L := mod_cast hL
  have κ_pos := hF.kappa_pos hL
  have ε_pos : 0 < ((L : ℝ) ^ 12)⁻¹ := by positivity
  have ε_le : ((L : ℝ) ^ 12)⁻¹ ≤ ((2 : ℝ) ^ 12)⁻¹ := by gcongr
  simp only [div_eq_mul_inv _ ((L : ℝ) ^ 12)] at *
  generalize ((L : ℝ) ^ 12)⁻¹ = ε at *
  have main := bezout_of_vanishes (A := S.tails L F) (x := relVal (S.tails L F u) M)
    (S.uniformContinuous_tail_profileSum hL _ _) (height F hF) hD₀ nonneg₀ hN lt₀ misses hD nonneg hM lt
    (mul_nonneg κ_pos.le (by linarith)) (by gcongr; linarith) fun _ => S.eventually_relVal_tail_profileSum_le hL _ _ M u
  have := relVal_nonneg (S.tails L F u) M
  have : 0 ≤ kappa L F * (8 * ε * relVal (S.tails L F u) M + 40 * ε ^ 2 * exp (-cutoff L)) := by positivity
  exact le_of_mul_le_mul_left (by linarith) κ_pos

theorem vanishes_tail {L : ℕ} {F : Finset ℕ} (hL : 2 ≤ L) (hF : IsLong L F) {u v : ℝ} (le : u ≤ v)
    (near : v - u ≤ 1 / (4 ^ L * (L : ℝ) ^ 30)) :
    Vanishes P (S.tails L F) (tail G (cutoff L - 2 / L) (S.profileSum L (insert 0 F) v)) u (1 / (L : ℝ) ^ 50)
      (exp (-cutoff L) * exp (-(1 / 16 * (L : ℝ) ^ 2))) := by
  have two : (2 : ℝ) ≤ L := mod_cast hL
  refine .of_red_le (by positivity) fun p hp => ⟨tail G (cutoff L - 1 / L) (S.profileSum L (insert 0 F) (v + log p)), ?_, ?_⟩
  · refine (relVal_tail_tail_le (V := 2 / (L : ℝ) ^ 4) (t := 1 / (2 * L)) (S.jointlyGaussian_profileSum _ _ _ _ _) ?_
      (by positivity) ?_ _).trans_eq ?_
    · have card : (F.card : ℝ) ≤ 4 ^ L := mod_cast hF.card_le
      refine (S.dist_profileSum_sq_le hL ..).trans ?_
      rw [sum_insert_zero hF.zero, add_sub_add_right_eq_sub, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 le)]
      grw [near, card]
      field_simp; norm_num
    · have : (2 : ℝ) ^ 3 ≤ (L : ℝ) ^ 3 := by gcongr
      field_simp; linarith
    · congr 2; field_simp; norm_num
  · have := red_tail_le (b := 1 / L) (S.congruentMod_profileSum_add_log hL hp (insert 0 F) v).symm
      (depth_pos hL hp _) (by positivity) (cutoff L - 1 / L)
    rw [sub_sub, ← add_div, one_add_one_eq_two, smul_smul] at this
    refine Bundle.Sub.red_le_of_depth_le this (smul_le_smul_of_nonneg_right ?_ (P.nonneg p))
    grw [le]
    apply le_of_eq; ring

theorem eventually_exists_net : ∀ᶠ L : ℕ in atTop, ∀ F, IsLong L F → ∃ s : Finset ℝ,
    s.card ≤ 2 * F.card * 4 ^ L * L ^ 57 ∧ ∀ a u,
      relVal (S.tails L F u) (s.sup fun b => tail G (cutoff L - 2 / L) (S.profileSum L (insert 0 F) (a + b))) ≤
        exp (-cutoff L) / (L : ℝ) ^ 11 := by
  obtain ⟨C, bezout⟩ := S.exists_bezout
  filter_upwards [eventually_ge_atTop 2, bezout, eventually_exp_neg_sq_le (c := 1 / 16) (by norm_num) 12,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (C + 2)] with L hL bezout small large F hF
  have := hF.card_pos
  set N := 2 * F.card * 4 ^ L * L ^ 57 with hN
  set ω : ℝ := 1 / (4 ^ L * (L : ℝ) ^ 30) with hω
  have ω_pos : 0 < ω := by positivity
  refine ⟨(Finset.Ioc 0 N).image fun j : ℕ => j * ω, Finset.card_image_le.trans (by simp), fun a u => ?_⟩
  rw [← one_mul (relVal _ _)]
  refine (bezout F hF _ ((1 / (L : ℝ) ^ 50) • block a (a + N * ω)) 1 (exp (-cutoff L) / (L : ℝ) ^ 12)
    ((IsStep.block ..).smul _).regular (smul_nonneg (by positivity) (block_nonneg _ _)) zero_le_one ?_
    (fun u => .block fun ge le => ?_) u).trans ?_
  · rw [deg_smul, deg_block (le_add_of_nonneg_right (by positivity)), add_sub_cancel_left, kappa_eq, hN, hω]
    push_cast; field_simp; norm_num
  · have pos : 0 < (u - a) / ω := div_pos (sub_pos.2 ge) ω_pos
    have above := (div_le_iff₀ ω_pos).1 (Nat.le_ceil ((u - a) / ω))
    have below := (lt_div_iff₀ ω_pos).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one pos.le))
    refine (S.vanishes_tail hL hF (v := a + ⌈(u - a) / ω⌉₊ * ω) (by linarith) (by linarith)).mono ?_
      (by grw [small, mul_one_div])
    refine Finset.le_sup_of_le (Finset.mem_image_of_mem _ (Finset.mem_Ioc.2 ⟨Nat.ceil_pos.2 pos, ?_⟩)) le_rfl
    exact Nat.ceil_le.2 ((div_le_iff₀ ω_pos).2 (by linarith))
  · field_simp; linarith

end Stairs

end FontaineMazurTheory.FirstCurve
