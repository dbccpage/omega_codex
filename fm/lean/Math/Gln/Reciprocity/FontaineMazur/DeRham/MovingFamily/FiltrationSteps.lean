import Gln.Reciprocity.FontaineMazur.Ground.Pairing.CanonicalApproximants
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Reduction
import Gln.Reciprocity.FontaineMazur.Marks.FiltrationSubspaces

noncomputable section

open Set MeasureTheory MetricLattice RealFiltration
open scoped NNReal CatZeroCone RealInnerProductSpace

namespace FontaineMazurTheory.DeRham.Moving

section

variable {L : Type*} [CompleteMetricLattice L] {x y : RealFiltration L} {a b s : ℝ}

theorem integrable_of_monotone {χ : L → ℝ} (h : Monotone χ) (x : RealFiltration L) (a b : ℝ) :
    IntervalIntegrable (fun c => χ (x.step c)) volume a b := (h.comp_antitone x.antitone_step).intervalIntegrable

theorem integrable_val_inf (Y : L) (x : RealFiltration L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (Y ⊓ x.step c)) volume a b :=
  integrable_of_monotone (χ := fun T => val (Y ⊓ T)) (fun _ _ h => val_mono (inf_le_inf_left _ h)) x a b

def jump (x : RealFiltration L) (s c : ℝ) : ℝ := val (x.step c) - val (x.step (c + s))

theorem jump_nonneg (x : RealFiltration L) (hs : 0 ≤ s) (c : ℝ) : 0 ≤ jump x s c :=
  sub_nonneg.2 (val_mono (x.antitone_step (by linarith)))

theorem integrable_val_add (x : RealFiltration L) (s a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step (c + s))) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => val_mono (x.antitone_step (by linarith))

theorem integrable_jump (x : RealFiltration L) (s a b : ℝ) : IntervalIntegrable (jump x s) volume a b :=
  (integrable_of_monotone val_mono x a b).sub (integrable_val_add x s a b)

theorem integral_jump_le (x : RealFiltration L) (hs : 0 ≤ s) (a b : ℝ) :
    ∫ c in a..b, jump x s c ≤ s * val (⊤ : L) := by
  have i := integrable_of_monotone val_mono x
  have h₁ : ∫ c in a..a + s, val (x.step c) ≤ ∫ _ in a..a + s, val (⊤ : L) :=
    intervalIntegral.integral_mono_on (by linarith) (i _ _) (by simp) fun _ _ => val_mono le_top
  have h₂ : 0 ≤ ∫ c in b..b + s, val (x.step c) :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => CompleteMetricLattice.val_nonneg _
  simp only [jump]
  rw [intervalIntegral.integral_sub (i _ _) (integrable_val_add ..),
    intervalIntegral.integral_comp_add_right fun c => val (x.step c),
    intervalIntegral.integral_interval_sub_interval_comm (i _ _) (i _ _) (i _ _)]
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h₁
  linarith

def total (x : RealFiltration L) (Y : L) : ℝ := ∫ c in (-1)..1, val (Y ⊓ x.step c)

theorem total_mono (x : RealFiltration L) : Monotone (total x) := fun _ _ h =>
  intervalIntegral.integral_mono_on (by norm_num) (integrable_val_inf ..) (integrable_val_inf ..) fun _ _ =>
    val_mono (inf_le_inf_right _ h)

theorem total_le (x : RealFiltration L) (Y Z : L) : total x Y ≤ total x Z + 2 * dist Y Z := by
  have : total x Y ≤ ∫ c in (-1)..1, val (Z ⊓ x.step c) + dist Y Z :=
    intervalIntegral.integral_mono_on (by norm_num) (integrable_val_inf ..) ((integrable_val_inf ..).add (by simp))
      fun c _ => by simpa [inf_comm] using (lipschitzWith_val_inf (x.step c)).le_add_mul Y Z
  rw [intervalIntegral.integral_add (integrable_val_inf ..) (by simp)] at this
  norm_num at this
  exact this

theorem inner_indicator_eq_total (hx : x.IsBounded 1) (Y : L) : ⟪indicator Y, x⟫ = total x Y - val Y := by
  rw [EuclideanCone.inner_comm, inner_eq_lovasz]
  simp only [inner_indicator_indicator, inf_comm _ Y]
  rw [Pairing.lovasz_eq_intervalIntegral (lipschitzWith_val_inf Y) (b := -1) (a := 1) (by norm_num) hx.1 hx.2]
  simp [total, CompleteMetricLattice.val_bot]; ring

theorem mean_eq_integral (hx : x.IsBounded 1) : x.mean = (∫ c in (-1)..1, val (x.step c)) - val (⊤ : L) := by
  rw [mean, Pairing.lovasz_eq_intervalIntegral lipschitzWith_val (b := -1) (a := 1) (by norm_num) hx.1 hx.2]
  simp [CompleteMetricLattice.val_bot]; ring

theorem total_top (hx : x.IsBounded 1) : total x ⊤ = x.mean + val (⊤ : L) := by simp [mean_eq_integral hx, total]

theorem inner_eq_integral (hx : x.IsBounded 1) (hy : y.IsBounded 1) :
    ⟪y, x⟫ = (∫ c in (-1)..1, total x (y.step c)) - x.mean - y.mean - val (⊤ : L) := by
  have lip := (LipschitzWith.of_le_add_mul 2 (total_le x)).sub lipschitzWith_val
  have bot : total x ⊥ = 0 := by simp [total, CompleteMetricLattice.val_bot]
  rw [inner_eq_lovasz]
  simp only [inner_indicator_eq_total hx]
  rw [Pairing.lovasz_eq_intervalIntegral lip (b := -1) (a := 1) (by norm_num) hy.1 hy.2]
  simp only [bot, CompleteMetricLattice.val_bot, sub_zero, total_top hx]
  rw [intervalIntegral.integral_sub (integrable_of_monotone (total_mono x) ..) (integrable_of_monotone val_mono ..),
    mean_eq_integral hy]
  ring

theorem dist_sq_le_integral (hx : x.IsBounded 1) (hy : y.IsBounded 1) :
    dist x y ^ 2 ≤ 2 * ∫ c in (-1)..1, dist (x.step c) (y.step c) := by
  refine (Windows.dist_sq_le_mul_mean_sub hx hy).trans_eq ?_
  rw [mean_eq_integral (x := x ⊔ y) ⟨le_sup_of_le_left hx.1, sup_le hx.2 hy.2⟩,
    mean_eq_integral (x := x ⊓ y) ⟨le_inf hx.1 hy.1, inf_le_of_left_le hx.2⟩, sub_sub_sub_cancel_right,
    ← intervalIntegral.integral_sub (integrable_of_monotone val_mono ..) (integrable_of_monotone val_mono ..)]
  simp [MetricLattice.dist_eq, step_sup, step_inf]

end

variable {Λ : DepthSpace} {E W B : Bundle Λ} {δ : Λ} {x y : RealFiltration W.Sub}

theorem integrable_dist_red (δ : Λ) (x y : RealFiltration W.Sub) (a b : ℝ) :
    IntervalIntegrable (fun c => dist ((x.step c).red δ) ((y.step c).red δ)) volume a b := by
  simp only [MetricLattice.dist_eq]
  refine .sub (Antitone.intervalIntegrable fun _ _ h => val_mono ?_) (Antitone.intervalIntegrable fun _ _ h => val_mono ?_) <;>
    gcongr <;> exact antitone_step _ h

theorem defect_le_integral (hδ : 0 ≤ δ) (hx : x.IsBounded 1) (hy : y.IsBounded 1) :
    2 * defect δ x y ≤ ∫ c in (-1)..1, dist ((x.step c).red ((2 : ℝ) • δ)) ((y.step c).red ((2 : ℝ) • δ)) := by
  obtain rfl | pos := hδ.eq_or_lt
  · simp [defect]
  have two : 0 < (2 : ℝ) • δ := by rw [two_smul]; exact add_pos pos pos
  have s := size_pos pos
  refine (defect_le_dist_reduce_sq (b := -1) hδ two hy.1 (by norm_num; exact hy.2) x).trans ?_
  grw [dist_sq_le_integral (hx.map _) (hy.map _)]
  simp [Bundle.Red.dist_eq, step_map]
  apply le_of_eq; field_simp

def fall (δ : Λ) (x : RealFiltration W.Sub) (Y : W.Sub) : ℝ := total x Y - total (approximant δ x) Y

variable [W.IsNeutral]

theorem fall_le (hδ : 0 < δ) (hx : x.IsBounded 1) {Y : W.Sub} (fin : Y.FinDeg) : size δ * fall δ x Y ≤ -Y.deg := by
  have h₁ := pairing_le_inner_approximant hδ x (htLE_indicator (h := -Y.deg).2 ⟨fin, by simp⟩)
  have h₂ := inner_le_pairing hδ.le (indicator Y) x
  rw [inner_indicator_eq_total hx] at h₂
  rw [inner_indicator_eq_total (isBounded_approximant hδ hx)] at h₁
  rw [fall]; linarith

theorem fall_sub [B.IsNeutral] (hδ : 0 < δ) (e : Embedding W B) (Y : W.Sub) :
    fall δ (e.filt x) (e.sub Y) = fall δ x Y := by
  simp [fall, approximant_filt hδ, total, ← map_inf]

theorem dist_approximant_sq_le (dim : W.dim = 1) (hδ : 0 < δ) (hx : x.IsBounded 1) {ε s M : ℝ} (hs : 0 ≤ s)
    (hM : 0 ≤ M) (h : ∀ c ∈ Icc (-1) 1, fall δ x (x.step c) ≤ ε + M * jump x s c) :
    dist x (approximant δ x) ^ 2 ≤ 4 * ε + 2 * M * s := by
  have i z := integrable_of_monotone (total_mono z) x (-1) 1
  have j := (integrable_jump x s (-1) 1).const_mul M
  have h₁ := intervalIntegral.integral_mono_on (by norm_num) ((i _).sub (i _)) (intervalIntegrable_const.add j) h
  rw [intervalIntegral.integral_sub (i _) (i _), intervalIntegral.integral_add (by simp) j] at h₁
  have h₂ := inner_eq_integral hx hx
  have h₃ := inner_eq_integral (isBounded_approximant hδ hx) hx
  have h₄ := mul_le_mul_of_nonneg_left (integral_jump_le x hs (-1) 1) hM
  have h₅ : ‖approximant δ x‖ ^ 2 ≤ ‖x‖ ^ 2 := by gcongr; exacts [EuclideanCone.norm_nonneg _, norm_approximant_le hδ x]
  rw [mean_approximant hδ] at h₃
  rw [EuclideanCone.inner_self] at h₂
  rw [EuclideanCone.dist_sq_eq]
  norm_num [dim] at h₁ h₄
  linarith

omit [W.IsNeutral] in
theorem total_slab_eq (t : Tensor E W B) (C A : E.Sub) (Y : W.Sub) (x : RealFiltration W.Sub) :
    total (t.inr x) (t.left C ⊔ t.left A ⊓ t.right Y) = val C * total x ⊤ + relVal A C * total x Y := by
  simp only [total, ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_add ((integrable_val_inf ..).const_mul _) ((integrable_val_inf ..).const_mul _)]
  congr 1 with c
  have := t.relVal_inf_sup (C ⊔ A) C (x.step c) Y
  rw [relVal_of_ge (le_sup_left : C ≤ C ⊔ A), relVal, relVal, t.val_inf] at this
  rw [t.step_inr, t.left_sup_inf, inf_right_comm, relVal_eq_val_sup_sub, sup_comm A, top_inf_eq, inf_comm Y]
  linarith

theorem relVal_mul_fall_le_of_finDeg [E.IsNeutral] [B.IsNeutral] (t : Tensor E W B) (hδ : 0 < δ) (hx : x.IsBounded 1)
    (C A : E.Sub) (Y : W.Sub) {U : B.Sub} (fin : U.FinDeg) :
    relVal A C * fall δ x Y ≤ -U.deg / size δ + 4 * dist U (t.left C ⊔ t.left A ⊓ t.right Y) := by
  have e : approximant δ (t.inr x) = t.inr (approximant δ x) := by
    simpa [approximant_eq_self hδ (htLE_zero (E := E))] using approximant_sum hδ 0 t x
  have h₁ := (le_div_iff₀' (size_pos hδ)).2 (fall_le hδ (x := t.inr x) (IsDimensionScalingReading.isBounded_filt _ hx) fin)
  have h₂ := total_le (t.inr x) (t.left C ⊔ t.left A ⊓ t.right Y) U
  have h₃ := total_le (t.inr (approximant δ x)) U (t.left C ⊔ t.left A ⊓ t.right Y)
  rw [total_slab_eq, total_top hx, dist_comm] at h₂
  rw [total_slab_eq, total_top (isBounded_approximant hδ hx), mean_approximant hδ] at h₃
  rw [fall, e] at h₁
  rw [fall]; linarith

end FontaineMazurTheory.DeRham.Moving
