import Gln.GaussianModel.QuaternionForms.Position.Nahm.HarmonicsTotal
import Gln.GaussianModel.QuaternionForms.Position.Nahm.QuaternionAction
import Gln.GaussianModel.QuaternionForms.Position.Nahm.Flux
import Gln.GaussianModel.QuaternionForms.Position.Nahm.CompactSpaces
import Gln.GaussianModel.QuaternionForms.Position.Density
import Gln.GaussianModel.QuaternionForms.Position.UnitQuaternions.UnitQuaternionTheorems

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory Module Quaternion

variable {D C : Type} [TopologicalSpace C] [MeasurableSpace C] [Layered C] [Calculus C] {o a b : C} {p q : S3}

def RotatesRayTo (o a : C) (q : S3) : Prop := ∀ Y, hat o Y q = Y.1 a

theorem RotatesRayTo.hat (h : RotatesRayTo o a q) (Y p) : hat o Y (p * q) = hat a Y p := by rw [hat_apply, act_mul]; exact h _
@[simp] theorem hat_one (Y) : hat a Y 1 = Y.1 a := by simp [hat_apply]

theorem isClosed_at (o : C) : IsClosed {z : C × S3 | RotatesRayTo o z.1 z.2} := by
  simp only [RotatesRayTo, ofPred_forall]; exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)

theorem harm_induction {P : harm C → Prop} (h : ∀ Y : harm C, ∀ κ ≥ (2⁻¹ : ℝ), casimir J Y.1 = κ ^ 2 • Y.1 → P Y)
    (add : ∀ X Y, P X → P Y → P (X + Y)) (Y) : P Y := by
  obtain ⟨W, w, r, m⟩ := Y.2
  have := w.finite
  obtain ⟨n, e, κ, j⟩ := w.skew.exists_spins
  let L : W →ₗ[ℝ] harm C := ⟨⟨fun f => ⟨f, W, w, r, f.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  change P (L ⟨Y, m⟩)
  rw [← e.sum_repr ⟨Y, m⟩, map_sum]
  refine Finset.sum_induction _ P add (h 0 _ le_rfl (by simp)) fun i _ => h _ _ (j i).1 ?_
  rw [map_smul]
  change casimir J (_ • (e i).1) = _ • _ • (e i).1
  rw [map_smul, ← w.coe_casimir, (j i).2, smul_comm]; rfl

variable [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Cylinder D C] [Solves D C] {σ : D} {P : Profile D}

variable (D) in
include D in
theorem integral_hat_eq (o : C) (Y : harm C) (τ) : ∫ q, hat o Y q ∂haarOn ⊤ = meanLinearMap C τ Y := by
  induction Y using harm_induction with
  | add X Y x y => simp [integral_add (integrable_haarOn (hat o X).continuous) (integrable_haarOn (hat o Y).continuous), x, y]
  | h Y κ p c =>
    have := integral_hat Y p c le_rfl one_pos o 1
    simp only [zero_smul, sub_zero, norm_one, one_pow, div_one] at this
    rw [this]
    rcases eq_or_lt_of_le p with rfl | p
    · simpa using spin_zero D (R_harm Y.2) c (m := meanLinearMap C τ Y) (fun x => meanLinearMap_eq (R_harm Y.2) x τ) o
    have := congr(meanLinearMap C τ $c)
    simp [casimir_apply, show 4⁻¹ ≠ κ ^ 2 by nlinarith] at this
    simp [this, Real.zero_rpow (show 2 * κ - 1 ≠ 0 by linarith)]

variable (D) in
include D in
theorem exists_at (o a : C) : ∃ q, RotatesRayTo o a q :=
  exists_same_values (hat o) (Calculus.ev.comp (harm C).val) (fun _ => El.continuous _) (fun _ => integrable_law (El.continuous _))
    (integral_hat_eq D o · _) (Layered.mem_support a)

theorem RotatesRayTo.smul (h : RotatesRayTo o a q) (k : RotatesRayTo o (σ • o) p) : RotatesRayTo o (σ • a) (q * p) := fun Y => by
  obtain ⟨Z, e⟩ := exists_hat_smul Y σ
  rw [k.hat, e, h Z, ← hat_one, ← e, hat_one]

variable (D) in
def shape (o : C) : Shape D where
  graph :=
    { carrier := {z | RotatesRayTo o (z.1 • o) z.2⁻¹}
      one_mem' := by simp [RotatesRayTo]
      mul_mem' h k := by simpa [mul_smul] using RotatesRayTo.smul k h
      inv_mem' {z} h Y := by
        obtain ⟨Z, e⟩ := exists_hat_smul Y z.1⁻¹
        simpa [← e] using (RotatesRayTo.hat h Z z.2).symm }
  closed := (isClosed_at o).preimage (f := fun z : D × S3 => (z.1 • o, z.2⁻¹)) (by fun_prop)
  onto σ := let ⟨q, h⟩ := exists_at D o (σ • o); ⟨q⁻¹, show RotatesRayTo o (σ • o) q⁻¹⁻¹ by simpa⟩

theorem mem_shape : (σ, q) ∈ (shape D o).graph ↔ RotatesRayTo o (σ • o) q⁻¹ := .rfl

theorem mem_H_of_hat (h : ∀ Y, hat o Y p = hat o Y q) : p⁻¹ * q ∈ (shape D o).H := fun Y => by
  have := h (act q⁻¹ Y)
  simpa [hat_apply, ← act_mul] using this

variable {F : S3 → ℝ} {ray : C → S3}

theorem eq_of_hat (i : ∀ q, ∀ h ∈ (shape D o).H, F (q * h) = F q) (h : ∀ Y, hat o Y p = hat o Y q) : F p = F q := by
  simpa using (i p _ (mem_H_of_hat h)).symm

theorem continuousAt_ray (r : ∀ a, RotatesRayTo o a (ray a)) {F : C → S3 → ℝ} (i : ∀ q, ∀ h ∈ (shape D o).H, F a (q * h) = F a q)
    (c : ∀ q, ContinuousAt (uncurry F) (a, q)) : ContinuousAt (fun a => F a (ray a)) a :=
  continuousAt_of_closed (isClosed_at o) r fun q h => ⟨c q, eq_of_hat i fun Y => (h Y).trans (r a Y).symm⟩

theorem continuous_ray (r : ∀ a, RotatesRayTo o a (ray a)) (i : ∀ q, ∀ h ∈ (shape D o).H, F (q * h) = F q) (c : Continuous F) : Continuous fun a => F (ray a) :=
  continuous_iff_continuousAt.2 fun _ => continuousAt_ray (F := fun _ => F) r i fun _ => (c.comp continuous_snd).continuousAt

theorem mean_ray (r : ∀ a, RotatesRayTo o a (ray a)) (i : ∀ q, ∀ h ∈ (shape D o).H, F (q * h) = F q) (c : Continuous F) (τ) :
    mean (fun a => F (ray a)) τ = ∫ q, F q ∂haarOn ⊤ := by
  refine eq_of_forall_dist_le fun ε p => ?_
  obtain ⟨Y, n⟩ := exists_near (hat o) c (fun _ _ => eq_of_hat i) (half_pos p)
  have u := dist_integral_le (integrable_law (τ := τ) (El.continuous Y.1)) (integrable_law (continuous_ray r i c)) fun a => r a Y ▸ (n (ray a)).le
  have v := dist_integral_le (integrable_haarOn (H := ⊤) (hat o Y).continuous) (integrable_haarOn c) fun q => (n q).le
  rw [integral_hat_eq D o Y τ] at v
  exact (dist_triangle_left ..).trans ((add_le_add u v).trans (add_halves ε).le)

def place (τ : ℝ) (q : S3) : ℍ := Real.exp (-τ / 2) • q.1

theorem integral_newton_hat (Y : harm C) {κ x y : ℝ} (k : 2⁻¹ ≤ κ) (c : casimir J Y.1 = κ ^ 2 • Y.1) (l : y < x) (p : S3) :
    ∫ q, (newton (shape D o).H (place x q) (place y p)).toReal * hat o Y q ∂haarOn ⊤ = Real.exp ((x + y) / 2 + κ * (y - x)) * hat o Y p / (2 * κ) := by
  set r := Real.exp ((y - x) / 2)
  have lt : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have e (q) : (newton (shape D o).H (place x q) (place y p)).toReal * hat o Y q =
      Real.exp y * ∫ h, hat o Y q / ‖1 - r • ((p * h)⁻¹ * q).1‖ ^ 2 ∂haarOn (shape D o).H := by
    rw [toReal_newton (newton_ne_top (by simpa [place, norm_smul] using l.ne')), ← integral_mul_const, ← integral_const_mul]
    congr with h
    have : Real.exp (-x / 2) = r * Real.exp (-y / 2) := by rw [← Real.exp_add]; ring_nf
    have z : Real.exp y = (Real.exp (-y / 2) ^ 2)⁻¹ := by rw [sq, ← Real.exp_add, ← Real.exp_neg]; ring_nf
    rw [norm_sub_rev, place, place, smul_mul_assoc, ← Metric.unitSphere.coe_mul, Spin.norm_sub_sq, Spin.norm_one_sub_sq, this, z, div_eq_inv_mul (hat o Y q),
      ← mul_assoc _ _ (hat o Y q), ← mul_inv]
    congr 2; ring
  simp only [e, integral_const_mul]
  rw [integral_integral_swap_of_hasCompactSupport ?_ (.of_compactSpace _), integral_congr_ae (g := fun _ => r ^ (2 * κ - 1) * hat o Y p / (2 * κ))]
  · simp only [integral_const, probReal_univ, one_smul, r, ← Real.exp_mul, ← mul_div_assoc, ← mul_assoc, ← Real.exp_add]; ring_nf
  · filter_upwards [ae_haarOn (shape D o).H] with h m
    have : RotatesRayTo o o h := by simpa [mem_shape, -inv_mem_iff] using inv_mem m
    rw [integral_hat Y k c (Real.exp_pos _).le lt, this.hat]
  · have : Continuous fun z : S3 × S3 => (p * z.2)⁻¹ * z.1 := by fun_prop
    refine Continuous.div (by fun_prop) ((continuous_const.sub (this.subtype_val.const_smul r)).norm.pow 2) fun z e => lt.ne' ?_
    simpa [norm_smul, r] using congrArg norm (sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 e)))

def model (S : Shape D) (P : Profile D) (y : ℝ) (p : S3) (x : ℝ) (q : S3) : ℝ :=
  Real.exp (-((x + y) / 2)) * ∫ σ, P σ * (S.density (place x q) (place y p) σ).toReal ∂haar D

theorem density_place (S : Shape D) (a y p σ) : S.density a (place y p) σ = newton S.H a (place (pos σ + y) (p * (S.rot σ)⁻¹)) := by
  simp [S.density_eq, place, smul_smul, ← Real.exp_add, add_div, add_comm]

theorem continuousOn_density (S : Shape D) (P : Profile D) (y p) :
    ContinuousOn (fun z : (ℝ × S3) × D => P z.2 * (S.density (place z.1.1 z.1.2) (place y p) z.2).toReal) ({z | Off P (z.1 - y)} ×ˢ univ) := by
  refine fun z m => ContinuousAt.continuousWithinAt ?_
  by_cases t : z.2 ∈ tsupport P
  · refine .mul (by fun_prop) (.comp (g := ENNReal.toReal) (ENNReal.continuousAt_toReal ?_) ?_)
    · rw [density_place]; exact newton_ne_top fun e => m.1 _ t (by simp [place, norm_smul] at e; linarith)
    · simp only [S.density_eq, place]; exact (S.continuous_newton (by fun_prop) (by fun_prop) (by fun_prop)).continuousAt
  · exact (continuousAt_const (y := (0 : ℝ))).congr ((continuousAt_snd.eventually (notMem_tsupport_iff_eventuallyEq.1 t)).mono (by simp +contextual))

theorem continuousAt_model (S : Shape D) {x y} (o : Off P (x - y)) (p q) : ContinuousAt (uncurry (model S P y p)) (x, q) :=
  .mul (by fun_prop) <| (continuousOn_integral_of_compact_support (μ := haar D) P.compact
    (f := fun (z : ℝ × S3) σ => P σ * (S.density (place z.1 z.2) (place y p) σ).toReal) (continuousOn_density S P y p)
    fun _ _ _ n => by simp [image_eq_zero_of_notMem_tsupport n]).continuousAt (((isOpen_off P).preimage (f := fun z : ℝ × S3 => z.1 - y) (by fun_prop)).mem_nhds o)

theorem model_mul (S : Shape D) (y p x q h) (m : h ∈ S.H) : model S P y p x (q * h) = model S P y p x q := by
  simp only [model, Shape.density, place, Metric.unitSphere.coe_mul, ← smul_mul_assoc, newton_mul_mem_left m]

theorem mean_model (r : ∀ a, RotatesRayTo o a (ray a)) (Y : harm C) {κ τ : ℝ} (k : 2⁻¹ ≤ κ) (c : casimir J Y.1 = κ ^ 2 • Y.1) (m : τ ∈ far (-1) P.adj {level b}) :
    mean (fun a => model (shape D o) P (level b) (ray b) τ (ray a) * Y.1 a) τ = mean (fun a => ker P a b * Y.1 a) τ := by
  have f := far_of_adj (singleton_subset_iff.2 m)
  have off := far_off f rfl
  have := mean_ray (D := D) (F := fun q => model (shape D o) P (level b) (ray b) τ q * hat o Y q) r
    (fun q h m => by rw [model_mul _ _ _ _ _ _ m, RotatesRayTo.hat (a := o) (by simpa [mem_shape, -inv_mem_iff] using inv_mem m)])
    (.mul (continuous_iff_continuousAt.2 fun q => (continuousAt_model _ off _ q).comp (f := (τ, ·)) (by fun_prop)) (by fun_prop)) τ
  simp only [r _ Y] at this
  rw [this, mean_ker (R_harm Y.2) (by linarith) c m, P.integral_measure]
  simp only [model, mul_assoc, integral_const_mul]
  simp only [← integral_mul_const]
  rw [integral_integral_swap_of_hasCompactSupport, ← integral_const_mul]
  · congr with σ
    by_cases z : P σ = 0; · simp [z]
    simp only [mul_assoc, integral_const_mul, density_place]
    rw [integral_newton_hat Y k c (by linarith [f _ rfl σ (subset_closure z)]), (r b).smul (mem_shape.1 ((shape D o).rot_mem σ)) Y, mul_left_comm,
      ← mul_div_assoc, ← mul_assoc, ← Real.exp_add, smul_eq_mul]
    ring_nf
  · exact .mul ((continuousOn_density _ P _ _).comp_continuous (f := fun z : S3 × D => ((τ, z.1), z.2)) (by fun_prop) fun _ => ⟨off, trivial⟩) (by fun_prop)
  · exact .intro (isCompact_univ.prod P.compact) fun z n => by simp [uncurry, image_eq_zero_of_notMem_tsupport fun t => n ⟨trivial, t⟩]

theorem ker_eq_model (r : ∀ a, RotatesRayTo o a (ray a)) (m : level a ∈ far (-1) P.adj {level b}) :
    ker P a b = model (shape D o) P (level b) (ray b) (level a) (ray a) := by
  obtain ⟨β, cb, tb, -, pb, -⟩ := exists_cutoff ((isOpen_far isCompact_singleton).mem_nhds m)
  have off {x} := far_off (x := x) (far_of_adj tb)
  set M := model (shape D o) P (level b) (ray b)
  have ck := continuous_level_mul (f := (ker P · b)) cb.continuous fun a m => continuousAt_ker_left (off m)
  have cm := continuous_level_mul (f := fun a => M (level a) (ray a)) cb.continuous fun a m =>
    continuousAt_ray (F := fun a => M (level a)) r (model_mul _ _ _ _) fun q => 
      (continuousAt_model (shape D o) (off m) (ray b) q).comp (f := fun z : C × S3 => (level z.1, z.2)) (x := (a, q)) (by fun_prop)
  let g (a) := β (level a) * ker P a b - β (level a) * M (level a) (ray a)
  have cg : Continuous g := ck.sub cm
  have sg : HasCompactSupport g := (hasCompactSupport_level cb.compact).mul_right.sub (hasCompactSupport_level cb.compact).mul_right
  have z (Y : harm C) (τ) : mean (fun a => g a * Y.1 a) τ = 0 := by
    induction Y using harm_induction with
    | add X Y x y => simp only [Subalgebra.coe_add, El.add_apply, mul_add]; rw [mean_add (by fun_prop) (by fun_prop), x, y, add_zero]
    | h Y κ k c =>
      simp only [g, sub_mul]
      refine (integral_sub (integrable_law (ck.mul (El.continuous _))) (integrable_law (cm.mul (El.continuous _)))).trans (sub_eq_zero.2 ?_)
      change mean (fun a => _ * _ * _) τ = mean (fun a => _ * _ * _) τ
      simp only [mul_assoc, mean_level_mul]
      by_cases z : β τ = 0; · simp [z]
      rw [← mean_model r Y k c (tb (subset_closure z))]; exact congrArg _ (mean_congr fun a e => by rw [e])
  have one := total (by simp) cb (far_of_adj tb) cg sg fun Y m => z ⟨Y, m⟩
  have two (τ) : mean (fun a => β (level a) * M (level a) (ray a) * g a) τ = 0 := by
    simp only [mul_assoc, mean_level_mul]
    by_cases n : β τ = 0; · simp [n]
    rw [mean_congr (g := fun a => g a * M τ (ray a)) fun a e => by rw [e, mul_comm]]
    have c : Continuous (M τ) := continuous_iff_continuousAt.2 fun q => (continuousAt_model _ (off (subset_closure n)) _ q).comp (f := (τ, ·)) (by fun_prop)
    obtain ⟨B, pos, bd⟩ := (sg.isCompact_range cg).isBounded.exists_pos_norm_le
    refine mul_eq_zero_of_right _ (eq_of_forall_dist_le fun ε p => ?_).symm
    obtain ⟨Y, l⟩ := exists_near (hat o) c (fun _ _ => eq_of_hat (model_mul _ _ _ _)) (div_pos p pos)
    rw [← z Y τ]
    refine dist_integral_le (integrable_law (by fun_prop)) (integrable_law (cg.mul (continuous_ray r (model_mul _ _ _ _) c))) fun a => ?_
    rw [Pi.mul_apply, ← r a Y, ← mul_sub, abs_mul, ← mul_div_cancel₀ ε pos.ne']
    exact mul_le_mul (bd _ ⟨a, rfl⟩) (l _).le (abs_nonneg _) pos.le
  have := eq_zero_of_integral cg sg (le_of_eq ?_) a
  · simpa [g, sub_eq_zero, pb.ne'] using this
  have e := integral_sub (μ := vol C) ((ck.mul cg).integrable_of_hasCompactSupport sg.mul_left) ((cm.mul cg).integrable_of_hasCompactSupport sg.mul_left)
  rw [integral_vol (cm.mul cg) sg.mul_left] at e
  simp only [Pi.mul_def, ← sub_mul, two, integral_zero, sub_zero] at e
  exact e.trans (.trans (integral_congr_ae (.of_forall fun _ => by ring)) one)

end QuaternionForms.Position
