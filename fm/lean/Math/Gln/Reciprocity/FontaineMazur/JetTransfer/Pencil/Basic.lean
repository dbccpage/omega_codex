import Gln.Reciprocity.FontaineMazur.JetTransfer.Pencil.Cone
import Gln.Reciprocity.FontaineMazur.JetTransfer.Pencil.GaussianFiltrations
import Gln.Reciprocity.FontaineMazur.Windows.Laws
import Gln.Reciprocity.FontaineMazur.Windows.Gaussian

open Finset Filter Topology MetricLattice CompleteMetricLattice NumberField IsDedekindDomain Discrete CatZeroCone
open EuclideanCone ModP FontaineMazurTheory.Window
open Real (exp log)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Transfer

variable {F T : Type} [Field F] [NumberField F] {X : FiltrationCone F} {Λ : DepthSpace} {G : Ground Λ}
  {P : PrimeDepths Λ} {V : FieldDepths P F}

namespace Plane

open FiltrationCone (profileInner profileMass)

variable [Registers G] (W : ReceivesPaths X G V) {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℝ} {c c' : OnePoint (𝓞 F)}

section Windows

variable {a b : DigitProfile} (ha : a.IsSupportedIn 1 1 ℓ) (hb : b.IsSupportedIn 1 1 ℓ) (u : ℝ)
include ha hb

theorem inner_form (c) : ⟪W.window (fun _ => dilate u a) (form ℓ c), W.window (fun _ => dilate u b) (form ℓ c)⟫ = logInner a b := by
  rw [W.inner_window ((alwaysFull_form X (ha.add hb) c).dilate u) (fun _ => by simp) fun _ => by simp]
  simp [profileInner, (oneDigit ha).logInner_dilate]

theorem inner_form_of_ne (ne : c ≠ c') :
    ⟪W.window (fun _ => dilate u a) (form ℓ c), W.window (fun _ => dilate u b) (form ℓ c')⟫ = 0 := by
  have full := (alwaysFull_pair X ha hb ne).dilate u
  rw [dilate_sumElim] at full
  have := W.norm_window_sq full
  rw [W.window_sumElim full, norm_coneAdd_sq, W.norm_window_sq ((alwaysFull_form X ha c).dilate u),
    W.norm_window_sq ((alwaysFull_form X hb c').dilate u)] at this
  simpa [profileInner] using this

theorem jointlyGaussian_form (c c') :
    (W.window (fun _ => dilate u a) (form ℓ c)).JointlyGaussian (W.window (fun _ => dilate u b) (form ℓ c')) := fun s t => by
  rw [← W.window_smul ((alwaysFull_form X ha c).dilate u), ← W.window_smul ((alwaysFull_form X hb c').dilate u)]
  obtain rfl | ne := eq_or_ne c c'
  · have full : AlwaysFull X ((s • fun _ => dilate u a) + t • fun _ => dilate u b) (form ℓ c) :=
      (alwaysFull_form X ((ha.smul s).add (hb.smul t)) c).dilate u
    exact W.window_add full ▸ W.isGaussian_window full
  · have full := (alwaysFull_pair X (ha.smul s) (hb.smul t) ne).dilate u
    rw [dilate_sumElim] at full
    have := W.isGaussian_window full
    rwa [W.window_sumElim full] at this

omit hb in
theorem norm_form (pos : 0 < κ) (c) : ‖κ.toNNReal • W.window (fun _ => dilate u a) (form ℓ c)‖ = κ * √(logInner a a) := by
  rw [← inner_form W ha ha u c, EuclideanCone.inner_self, Real.sqrt_sq (EuclideanCone.norm_nonneg _), EuclideanCone.norm_smul,
    Real.coe_toNNReal _ pos.le]

omit hb in
theorem dependsOnVar_form (t : ℝ≥0) (c) : DependsOnVar (t • W.window (fun _ => dilate u a) (form ℓ c)) (seed ℓ) :=
  ((W.dependsOnVar_window ((alwaysFull_form X ha c).dilate u)).mono (factorsThrough_form c)).nnreal_smul t

end Windows

instance isCentered_w : IsCentered (w W ℓ κ c) := by
  have := W.isCentered_window ((alwaysFull_form (ℓ := ℓ) X isSupportedIn_flat c).dilate (log κ))
  unfold w; infer_instance

instance isCentered_m : IsCentered (m W ℓ κ c) := by
  have := W.isCentered_window ((alwaysFull_form (ℓ := ℓ) X isSupportedIn_steep c).dilate (log κ))
  unfold m; infer_instance

variable (ℓ) in
theorem isOppositeInfo_point : IsOppositeInfo (seed ℓ) (W.point fun _ => opposite X ℓ) := by
  obtain ⟨g, I, ker, eq⟩ := isOppositeInfo_opposite X ℓ
  exact ⟨g, I, ker, by rw [eq, W.point_perm (isTame_point _), W.point_const]; rfl⟩

theorem w_coneAdd_w (κ) (ne : c ≠ c') : w W ℓ κ c ∔ w W ℓ κ c' = κ.toNNReal • info _ (seed ℓ) := by
  have tame (c) := ((alwaysFull_form (ℓ := ℓ) X isSupportedIn_flat c).dilate (log κ)).isTame
  rw [w, w, ← smul_coneAdd, ReceivesPaths.window, ReceivesPaths.window, ← W.point_coneAdd (tame c) (tame c')]
  simp only [path_dilate, path_coneAdd_path ne, W.point_info (uniform_seed ℓ).isLocal]

theorem isOpposite_w' (κ) (ne : c ≠ c') : IsOpposite (w' W ℓ κ c) (w W ℓ κ c') :=
  ((isOppositeInfo_point W ℓ).isOpposite_of_coneAdd_eq (x := w W ℓ κ c') (x' := w W ℓ κ c)
    (dependsOnVar_form W isSupportedIn_flat _ _ _) (dependsOnVar_form W isSupportedIn_flat _ _ _) (w_coneAdd_w W κ ne.symm)).symm

theorem jointlyGaussian_w_m (κ c c') : (w W ℓ κ c).JointlyGaussian (m W ℓ κ c') := fun s t => by
  simp only [w, m, smul_smul]
  exact jointlyGaussian_form W isSupportedIn_flat isSupportedIn_steep _ _ _ _ _

theorem inner_w_m_of_ne (κ) (ne : c ≠ c') : ⟪w W ℓ κ c, m W ℓ κ c'⟫ = 0 := by
  rw [w, m, inner_smul_smul, inner_form_of_ne W isSupportedIn_flat isSupportedIn_steep _ ne, mul_zero]

theorem splits_m (κ) (ne : c ≠ c') : Splits (w W ℓ κ c') (w' W ℓ κ c) (m W ℓ κ c) := by
  refine (((isOppositeInfo_point W ℓ).splits (y := m W ℓ κ c) (dependsOnVar_form W isSupportedIn_steep _ _ _)).smul_pair _).of_inner_le
    (isOpposite_w' W κ ne).symm ?_
  simp only [w, m, inner_smul_smul]
  rw [inner_form_of_ne W isSupportedIn_steep isSupportedIn_flat _ ne, inner_form W isSupportedIn_steep isSupportedIn_flat,
    W.inner_window_info ((alwaysFull_form X isSupportedIn_steep c).dilate _) (uniform_seed ℓ) (factorsThrough_form c),
    DigitProfile.logInner_eq_logMass_of_eq_one_on_support fun j μ ne => by
      rw [flat, DigitProfile.window_apply, if_pos (isSupportedIn_steep ne)]]
  simp [profileMass, (oneDigit isSupportedIn_steep).logMass_dilate]

theorem jointlyGaussian_w'_m (κ c) : (w' W ℓ κ c).JointlyGaussian (m W ℓ κ c) :=
  let ⟨c', ne⟩ := exists_other c
  jointlyGaussian_of_splits (jointlyGaussian_w_m W κ c' c) (isOpposite_w' W κ ne).symm (splits_m W κ ne)

theorem inner_w'_m (κ c) : ⟪w' W ℓ κ c, m W ℓ κ c⟫ = 0 := by
  obtain ⟨c', ne⟩ := exists_other c
  rw [EuclideanCone.inner_comm, (splits_m W κ ne).inner_eq_neg, EuclideanCone.inner_comm, inner_w_m_of_ne W κ ne.symm, neg_zero]

theorem inner_w_m (pos : 0 < κ) (c) : ⟪w W ℓ κ c, m W ℓ κ c⟫ = κ ^ 2 * (ℓ - 1) := by
  rw [w, m, inner_smul_smul, inner_form W isSupportedIn_flat isSupportedIn_steep, logInner_flat_steep,
    Real.coe_toNNReal _ pos.le, sq]

theorem norm_w (pos : 0 < κ) (c) : ‖w W ℓ κ c‖ = κ * √(log ℓ) := by rw [w, norm_form W isSupportedIn_flat _ pos, logInner_flat]

theorem norm_w' (pos : 0 < κ) (c) : ‖w' W ℓ κ c‖ = κ * √(log ℓ) :=
  (isOpposite_w' W κ (exists_other c).choose_spec).symm.norm_eq.trans (norm_w W pos _)

theorem norm_m (pos : 0 < κ) (c) : ‖m W ℓ κ c‖ = κ * √((ℓ ^ 2 - 1) / 2) := by
  rw [m, norm_form W isSupportedIn_steep _ pos, logInner_steep]

omit [Registers G] in
theorem abs_val_step_le_of_norm {x : RealFiltration G.Sub} (h : x.IsGaussian) (pos : 0 < κ) (eq : ‖x‖ = κ * √(log ℓ)) (s) :
    |val (x.step s) - 1 / 2| ≤ |s| / κ := by
  have hℓ := one_half_pos.trans_le (half_le_log ℓ)
  refine (abs_val_step_le h (by rw [eq]; positivity) s).trans
    (div_le_div_of_nonneg_left (abs_nonneg s) pos (Real.le_sqrt_of_sq_le ?_))
  grw [eq, mul_pow, Real.sq_sqrt hℓ.le, ← half_le_log, ← Real.two_le_pi]
  linarith [sq_nonneg κ]

theorem abs_val_step_w_le (pos : 0 < κ) (c s) : |val ((w W ℓ κ c).step s) - 1 / 2| ≤ |s| / κ :=
  abs_val_step_le_of_norm (jointlyGaussian_w_m W κ c c).left pos (norm_w W pos c) s

theorem abs_val_step_w'_le (pos : 0 < κ) (c s) : |val ((w' W ℓ κ c).step s) - 1 / 2| ≤ |s| / κ :=
  abs_val_step_le_of_norm (jointlyGaussian_w'_m W κ c).left pos (norm_w' W pos c) s

theorem val_A (pos : 0 < κ) (c) : val (A W ℓ κ c) = 1 / 2 := by
  simpa [A, sub_eq_zero] using abs_val_step_w'_le (ℓ := ℓ) W pos c 0

theorem val_B (pos : 0 < κ) (c) : val (B W ℓ κ c) = 1 / 2 := by
  simpa [B, sub_eq_zero] using abs_val_step_w_le (ℓ := ℓ) W pos c 0

theorem weight_m_A (_pos : 0 < κ) (c) : weight (m W ℓ κ c) (A W ℓ κ c) = 0 := by
  rw [A, weight_step (jointlyGaussian_w'_m W κ c), inner_w'_m, zero_mul]

theorem weight_truncate_m_A (κ c) (r : ℝ≥0) : weight ((m W ℓ κ c).truncate r) (A W ℓ κ c) = 0 :=
  weight_truncate_step (jointlyGaussian_w'_m W κ c) (inner_w'_m W κ c) r 0

theorem weight_m_step (pos : 0 < κ) (c s) :
    weight (m W ℓ κ c) ((w W ℓ κ c).step s) = κ * degree ℓ * exp (-(s / κ) ^ 2 / (2 * log ℓ)) := by
  have hℓ := one_half_pos.trans_le (half_le_log ℓ)
  rw [weight_step (jointlyGaussian_w_m W κ c c), inner_w_m W pos, ProbabilityTheory.gaussianPDFReal,
    Real.coe_toNNReal _ (sq_nonneg _), norm_w W pos, mul_pow, Real.sq_sqrt hℓ.le, mul_left_comm _ (κ ^ 2),
    Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq pos.le, degree, sub_zero]
  field_simp

theorem weight_m_B (pos : 0 < κ) (c) : weight (m W ℓ κ c) (B W ℓ κ c) = κ * degree ℓ :=
  (weight_m_step W pos c 0).trans (by simp)

theorem weight_m_step_of_ne (κ) (ne : c ≠ c') (s) : weight (m W ℓ κ c') ((w W ℓ κ c).step s) = 0 := by
  rw [weight_step (jointlyGaussian_w_m W κ c c'), inner_w_m_of_ne W κ ne, zero_mul]

theorem B_zero (pos : 0 < κ) : B W ℓ κ (.some 0) = B W ℓ 1 (.some 0) := by
  simp only [B, w, ReceivesPaths.window, path_dilate, path_zero, Real.toNNReal_one, one_smul,
    RealFiltration.step_smul (Real.toNNReal_pos.2 pos).ne', zero_div]

variable (ℓ) in
@[simps] def pencil : Pencil G (𝓞 F) where
  A κ c := A W ℓ κ (.some c)
  B κ c := B W ℓ κ (.some c)
  m κ c := m W ℓ κ (.some c)
  degree := degree ℓ
  degree_pos := degree_pos
  val_A _ h _ := val_A W h _
  val_B _ h _ := val_B W h _
  norm_le := ⟨_, fun _ h _ => (norm_m W h _).trans_le (mul_comm ..).le⟩
  weight_eq _ h _ := by rw [weight_m_A W h, weight_m_B W h, (jointlyGaussian_w_m W _ (.infty) _).right.mean_eq]; ring

end Plane

end FontaineMazurTheory.Transfer
