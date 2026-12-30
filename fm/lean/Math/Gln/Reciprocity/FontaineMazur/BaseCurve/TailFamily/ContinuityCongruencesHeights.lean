import Gln.Reciprocity.FontaineMazur.BaseCurve.TailFamily.Profile
import Gln.Reciprocity.FontaineMazur.BaseCurve.TailFamily.MovingSubspaceBezout
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Basic
import Gln.Reciprocity.FontaineMazur.WeilPairing.ExplicitFormula

noncomputable section

open Filter Topology Real MeasureTheory MetricLattice CatZeroCone EuclideanCone FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.FirstCurve

namespace Stairs

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} (S : Stairs G.toBundle P) {L p : ℕ} {F : Finset ℕ}

theorem dist_profile_sq_le (hL : 2 ≤ L) (u v : ℝ) (i : ℕ) :
    dist (S.profile L u i) (S.profile L v i) ^ 2 ≤ (if i = 0 then 4 ^ L else 1) * (2 / 3 * (L : ℝ) ^ 26 * |u - v|) := by
  have key (x : ℝ) := mul_le_mul_of_nonneg_left (le_max_left (1 - x * |u - v|) 0) (sq_nonneg (L : ℝ))
  rw [EuclideanCone.dist_sq_eq, S.norm_profile_sq hL, S.norm_profile_sq hL, profile, profile]
  split_ifs
  · rw [S.inner_short hL]; linarith [key (4 ^ L * (L : ℝ) ^ 24)]
  · rw [S.inner_long hL]; linarith [key ((L : ℝ) ^ 24)]

theorem dist_profileSum_sq_le (hL : 2 ≤ L) (F : Finset ℕ) (u v : ℝ) : dist (S.profileSum L F u) (S.profileSum L F v) ^ 2 ≤
    (∑ i ∈ F, if i = 0 then 4 ^ L else 1) * (2 / 3 * (L : ℝ) ^ 26 * |u - v|) := by
  rw [profileSum, profileSum, G.dist_copySum_sq fun i _ => by simp only [(S.isGaussian _ (S.profile_mem ..)).mean_eq], Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => S.dist_profile_sq_le hL u v i

theorem sum_insert_zero (h : 0 ∉ F) (a b : ℝ) : ∑ i ∈ insert 0 F, (if i = 0 then a else b) = a + F.card * b := by
  rw [Finset.sum_insert h, Finset.sum_ite_of_false fun i hi => ne_of_mem_of_not_mem hi h]
  simp

theorem uniformContinuous_tail_profileSum (hL : 2 ≤ L) (F : Finset ℕ) (R : ℝ) :
    UniformContinuous fun u => tail G R (S.profileSum L F u) := by
  refine uniformContinuous_tail (S.jointlyGaussian_profileSum L F F) (Metric.uniformContinuous_iff.2 fun ε pos => ?_) R
  obtain ⟨θ, hθ, small⟩ := exists_pos_mul_lt (pow_pos pos 2) ((∑ i ∈ F, if i = 0 then 4 ^ L else 1) * (2 / 3 * (L : ℝ) ^ 26))
  refine ⟨θ, hθ, fun {u v} near => lt_of_pow_lt_pow_left₀ 2 pos.le ((S.dist_profileSum_sq_le hL F u v).trans_lt ?_)⟩
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left near.le (by positivity)).trans_lt small

theorem depth_pos (hL : 2 ≤ L) (hp : p.Prime) (u : ℝ) : 0 < (exp u / (L : ℝ) ^ 49) • P p :=
  (smul_nonneg (by positivity) (P.nonneg p)).lt_of_ne' (smul_ne_zero (by positivity) (P.pos hp).ne')

theorem congruentMod_profile (hL : 2 ≤ L) (hp : p.Prime) (u : ℝ) (i : ℕ) :
    CongruentMod ((exp u / (L : ℝ) ^ 49) • P p) (S.profile L u i) (S.profile L (u + log p) i) := by
  have pos := width_pos hL
  have le := width_le hL
  have lt : width L < 1 / log 2 := by linarith [(fits_small le_rfl le_rfl).le]
  have nonneg : 0 ≤ (exp u / (L : ℝ) ^ 49) • P p := smul_nonneg (by positivity) (P.nonneg p)
  unfold profile
  split_ifs
  · rw [short, short, CongruentMod.smul_iff nonneg, smul_smul]
    convert S.congruentMod_stairs (a := u + L * log 2) (b := u + L * log 2 + width L / 4 ^ L) hp pos lt
      (lt_add_of_pos_right _ (by positivity)) (by linarith [short_width_le hL]) using 2
    · rw [exp_add, exp_nat_mul, exp_log two_pos]; push_cast [coe_weight]; field_simp
    · ring
    · ring
  · rw [long, long, thin, thin, CongruentMod.smul_iff nonneg, smul_smul, coe_weight,
      mul_div_cancel₀ _ (by positivity), add_right_comm]
    exact S.congruentMod_stairs hp pos lt (by linarith) (by linarith)

theorem congruentMod_profileSum_add_log (hL : 2 ≤ L) (hp : p.Prime) (F : Finset ℕ) (u : ℝ) :
    CongruentMod ((exp u / (L : ℝ) ^ 49) • P p) (S.profileSum L F u) (S.profileSum L F (u + log p)) :=
  G.congruentMod_copySum (smul_nonneg (by positivity) (P.nonneg p)) fun i _ => S.congruentMod_profile hL hp u i

theorem eventually_relVal_tail_profileSum_le {L : ℕ} (hL : 2 ≤ L) (F : Finset ℕ) (R : ℝ) (M : G.Sub) (u : ℝ) {η : ℝ}
    (pos : 0 < η) : ∀ᶠ y in atTop, relVal (tail G R (S.profileSum L F u)) M ≤ relVal (tail G R (S.profileSum L F y)) M + η := by
  refine eventually_relVal_le_of_congruent (P := P) (S.uniformContinuous_tail_profileSum hL F R) (fun ε hε => ?_) M pos
  have hb : 0 < log (1 + ε / exp (-R)) := log_pos (lt_add_of_pos_right _ (by positivity))
  refine ⟨log (1 + ε / exp (-R)) * (exp u / (L : ℝ) ^ 49), by positivity, fun p hp => ?_⟩
  rw [mul_smul]
  refine ⟨_, red_tail_le (S.congruentMod_profileSum_add_log hL hp F u) (depth_pos hL hp _) hb.le R,
    (relVal_tail_sub_le (S.isGaussian_profileSum ..) hb.le R).trans_eq ?_⟩
  rw [exp_log (by positivity)]
  field_simp; ring

theorem exists_stepHeightLE_stairs : ∃ K > (0 : ℝ), ∀ n a r : ℝ, 0 < n → n ≤ 1 / 2 → 0 < r → r ^ 2 ≤ 1 / 2 →
    StepHtLE (S.stairs n a (a + r ^ 2)) (exp a * (n ^ 2 / 2 * (r ^ 2 * (1 + r ^ 2) + K * n * r))) := by
  obtain ⟨K, pos, hK⟩ := exists_Q_block_le
  refine ⟨40 * K, by positivity, fun n a r hn n_le hr r_le => ?_⟩
  have sq := pow_pos hr 2
  refine (S.stepHeightLE_stairs hn n_le (by linarith) (by linarith)).mono ?_
  have weight : wt (block a (a + r ^ 2)) ≤ exp a * (r ^ 2 * (1 + r ^ 2)) := by
    rw [wt_block (by linarith), exp_add, ← mul_sub_one]
    gcongr
    linarith [(abs_le.1 (abs_exp_sub_one_sub_id_le (x := r ^ 2) (abs_le.2 ⟨by linarith, by linarith⟩))).2]
  have log_le : 1 - log (r ^ 2) ≤ 2 * r⁻¹ := by
    rw [log_pow]; push_cast; linarith [one_sub_inv_le_log_of_pos hr]
  grw [weight, hK a (r ^ 2) ⟨sq, by linarith⟩, log_le]
  apply le_of_eq; field_simp; ring

theorem exists_stepHtLE_profile : ∃ K > (0 : ℝ), ∀ L, 2 ≤ L → ∀ u i, StepHtLE (S.profile L u i)
    ((if i = 0 then 2 + K * 2 ^ L / (L : ℝ) ^ 12 else 1 + (1 + K) / (L : ℝ) ^ 12) * (exp u / (2 * (L : ℝ) ^ 23))) := by
  obtain ⟨K, pos, hK⟩ := S.exists_stepHeightLE_stairs
  refine ⟨K, pos, fun L hL u i => ?_⟩
  have ι_pos := width_pos hL
  have ι_le : width L ≤ 1 / 2 := by linarith [width_le hL]
  unfold profile
  split_ifs
  · have sq : ((2 ^ L * (L : ℝ) ^ 12)⁻¹) ^ 2 = width L / 4 ^ L := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, width]; field_simp
    have le := sq.trans_le (short_width_le hL)
    rw [short, ← sq]
    refine ((hK _ _ _ ι_pos ι_le (by positivity) le).smul _).mono ?_
    grw [show 1 + ((2 ^ L * (L : ℝ) ^ 12)⁻¹) ^ 2 ≤ 2 by linarith]
    rw [exp_add, exp_nat_mul, exp_log two_pos, width]
    apply le_of_eq; push_cast [coe_weight]; field_simp
  · have sq : (((L : ℝ) ^ 12)⁻¹) ^ 2 = width L := by rw [width]; ring
    have := hK _ u _ ι_pos ι_le (by positivity) (sq.trans_le ι_le)
    rw [sq] at this
    refine (this.smul _).mono ?_
    have one : (1 : ℝ) ≤ L := mod_cast one_le_two.trans hL
    grw [show 1 + width L ≤ 1 + ((L : ℝ) ^ 12)⁻¹ by unfold width; gcongr; norm_num]
    rw [coe_weight, width]
    apply le_of_eq; field_simp; ring

theorem exists_degGE_tail_profileSum {L : ℕ} (hL : 2 ≤ L) (F : Finset ℕ) (R : ℝ) :
    ∃ C, ∀ u, (tail G R (S.profileSum L F u)).DegGE (-(C * exp u)) := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, ∀ u i, StepHtLE (S.profile L u i) (f i * (exp u / (2 * (L : ℝ) ^ 23))) :=
    ⟨_, S.exists_stepHtLE_profile.choose_spec.2 L hL⟩
  refine ⟨exp (-R) * (∑ i ∈ F, f i) / (2 * (L : ℝ) ^ 23), fun u => ?_⟩
  convert degGE_tail (S.isGaussian_profileSum L F u) (G.stepHtLE_copySum fun i _ => hf u i) R using 2
  rw [← Finset.sum_mul]; ring

theorem exists_degGE_tails : ∃ C, ∀ᶠ L : ℕ in atTop, ∀ F, IsLong L F → ∀ u,
    (S.tails L F u).DegGE (-(exp (-cutoff L) * kappa L F * (1 + C / (L : ℝ) ^ 12) * exp u)) := by
  obtain ⟨K, pos, hK⟩ := S.exists_stepHtLE_profile
  refine ⟨2 + 2 * K, ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_pow_le_card 2 12] with L hL card F hF u
  refine (degGE_tail (S.isGaussian_profileSum ..) (G.stepHtLE_copySum fun i _ => hK L hL u i) _).mono (neg_le_neg ?_)
  have many : (2 : ℝ) ^ L ≤ F.card := mod_cast hF.le_card
  have : 2 + K * 2 ^ L / (L : ℝ) ^ 12 ≤ F.card / (L : ℝ) ^ 12 + K * F.card / (L : ℝ) ^ 12 := by
    gcongr
    exact (le_div_iff₀ (by positivity)).2 (card F hF)
  grw [← Finset.sum_mul, sum_insert_zero hF.zero, kappa_eq, this]
  apply le_of_eq; ring

end Stairs

end FontaineMazurTheory.FirstCurve
