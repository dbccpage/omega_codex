import Gln.Reciprocity.FontaineMazur.Ground.Product.Subspaces
import Gln.ForMathlib.CatZeroCone.Embedding

noncomputable section

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone EuclideanCone
open RealFiltration (lovasz const)
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory

namespace IsDimensionScalingReading

variable {L M : Type*} [CompleteMetricLattice L] [CompleteMetricLattice M]
  (f : BoundedLatticeHom L M) {c : ℝ} [IsDimensionScalingReading f c] (x y : RealFiltration L)

theorem lovasz_filt (χ : M → ℝ) : lovasz χ (filt f x) = lovasz (fun S => χ (f S)) x :=
  congrArg (integral volume) (layerCakeIntegrand_map χ x.step f)

theorem mean_filt : (filt f x).mean = c * x.mean := by
  simp only [RealFiltration.mean, lovasz_filt, val_map (f := f), RealFiltration.lovasz_const_mul]

theorem inner_filt : ⟪filt f x, filt f y⟫ = c * ⟪x, y⟫ := by
  simp only [RealFiltration.inner_eq_lovasz_lovasz, lovasz_filt, ← map_inf f, val_map (f := f),
    RealFiltration.lovasz_const_mul]

theorem dist_filt_sq : dist (filt f x) (filt f y) ^ 2 = c * dist x y ^ 2 := by
  simp only [RealFiltration.dist_sq_eq_inner, inner_filt]; ring

theorem dist_filt : dist (filt f x) (filt f y) = √c * dist x y := by
  rw [← Real.sqrt_sq dist_nonneg, dist_filt_sq, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq dist_nonneg]

theorem continuous_filt : Continuous (filt f (c := c)) :=
  (LipschitzWith.of_dist_le' fun x y => (dist_filt f x y).le).continuous

theorem filt_indicator (S : L) : filt f (c := c) (.indicator S) = .indicator (f S) := by
  ext a; simp [RealFiltration.step_indicator, apply_ite f]

theorem filt_const (a : ℝ) : filt f (c := c) (const a) = const a := by
  ext b; simp [RealFiltration.step_const, apply_ite f]

theorem filt_zero : filt f (c := c) 0 = 0 := by simpa [RealFiltration.const_zero] using filt_const f 0

theorem filt_smul (a : ℝ≥0) : filt f (c := c) (a • x) = a • filt f x := by
  obtain rfl | ne := eq_or_ne a 0
  · rw [RealFiltration.zero_smul, RealFiltration.zero_smul, filt_zero]
  · ext b; simp [RealFiltration.step_smul ne]

theorem filt_sup : filt f (c := c) (x ⊔ y) = filt f x ⊔ filt f y := RealFiltration.ext fun _ => map_sup f ..

theorem filt_inf : filt f (c := c) (x ⊓ y) = filt f x ⊓ filt f y := RealFiltration.ext fun _ => map_inf f ..

theorem filt_mono : Monotone (filt f (c := c)) := fun _ _ h a => OrderHomClass.mono f (h a)

theorem filt_truncate (R : ℝ≥0) : filt f (c := c) (x.truncate R) = (filt f x).truncate R := by
  simp only [RealFiltration.truncate, filt_sup, filt_inf, filt_const]

theorem filt_coneAdd : filt f (c := c) (x ∔ y) = filt f x ∔ filt f y :=
  RealFiltration.eq_coneAdd_of_step_mem_uIcc fun a b =>
    ⟨(map_inf f ..).ge.trans (OrderHomClass.mono f (x.step_inf_step_le_step_coneAdd y a b)),
      (OrderHomClass.mono f (x.step_coneAdd_le_sup y a b)).trans (map_sup f ..).le⟩

theorem isBounded_filt {x : RealFiltration L} {R : ℝ} (h : x.IsBounded R) : (filt f (c := c) x).IsBounded R :=
  ⟨(filt_const f _).ge.trans (filt_mono f h.1), (filt_mono f h.2).trans (filt_const f _).le⟩

theorem isFinite_filt {x : RealFiltration L} (h : x.IsFinite) : (filt f (c := c) x).IsFinite :=
  (Set.Finite.image f h).subset (range_comp f x.step).le

end IsDimensionScalingReading

variable {Λ : DepthSpace} {A B E F P Q : Bundle Λ}

namespace Embedding

variable (e : Embedding E F) (x y : RealFiltration E.Sub)

theorem filt_eq : e.filt x = IsDimensionScalingReading.filt e.sub x := rfl

@[simp] theorem refl_filt : (refl E).filt x = x := rfl

@[simp] theorem trans_filt (f : Embedding F P) : (e.trans f).filt x = f.filt (e.filt x) := rfl

theorem lovasz_filt (χ : F.Sub → ℝ) : lovasz χ (e.filt x) = lovasz (fun S => χ (e.sub S)) x :=
  IsDimensionScalingReading.lovasz_filt e.sub x χ

@[simp] theorem mean_filt : (e.filt x).mean = x.mean := x.mean_map _

@[simp] theorem inner_filt : ⟪e.filt x, e.filt y⟫ = ⟪x, y⟫ := (IsDimensionScalingReading.inner_filt e.sub x y).trans (one_mul _)

theorem isConeEmbedding_filt : IsConeEmbedding e.filt := ⟨e.inner_filt⟩

@[simp] theorem norm_filt : ‖e.filt x‖ = ‖x‖ := x.norm_map _

@[simp] theorem dist_filt : dist (e.filt x) (e.filt y) = dist x y := e.isConeEmbedding_filt.isometry.dist_eq x y

@[fun_prop] theorem continuous_filt : Continuous e.filt := e.isConeEmbedding_filt.isometry.continuous

@[simp] theorem filt_zero : e.filt 0 = 0 := IsDimensionScalingReading.filt_zero e.sub

@[simp] theorem filt_const (a : ℝ) : e.filt (const a) = const a := IsDimensionScalingReading.filt_const e.sub a

@[simp] theorem filt_indicator (S : E.Sub) : e.filt (.indicator S) = .indicator (e.sub S) :=
  IsDimensionScalingReading.filt_indicator e.sub S

theorem filt_smul (a : ℝ≥0) : e.filt (a • x) = a • e.filt x := IsDimensionScalingReading.filt_smul e.sub x a

theorem filt_coneAdd : e.filt (x ∔ y) = e.filt x ∔ e.filt y := IsDimensionScalingReading.filt_coneAdd e.sub x y

theorem filt_translate (a : ℝ) : e.filt (x.translate a) = (e.filt x).translate a := rfl

theorem filt_truncate (R : ℝ≥0) : e.filt (x.truncate R) = (e.filt x).truncate R := IsDimensionScalingReading.filt_truncate e.sub x R

theorem filt_sup : e.filt (x ⊔ y) = e.filt x ⊔ e.filt y := IsDimensionScalingReading.filt_sup e.sub x y

theorem filt_inf : e.filt (x ⊓ y) = e.filt x ⊓ e.filt y := IsDimensionScalingReading.filt_inf e.sub x y

@[simp] theorem filt_le_filt {x y : RealFiltration E.Sub} : e.filt x ≤ e.filt y ↔ x ≤ y := by
  simp [RealFiltration.le_def]

@[simp] theorem relVal_filt : relVal (e.filt x) (e.filt y) = relVal x y := by
  simp only [relVal, ← filt_inf, RealFiltration.val_eq_mean, mean_filt]

theorem isBounded_filt {x : RealFiltration E.Sub} {R : ℝ} (h : x.IsBounded R) : (e.filt x).IsBounded R := h.map _

theorem isFinite_filt {x : RealFiltration E.Sub} (h : x.IsFinite) : (e.filt x).IsFinite := h.map _

end Embedding

namespace Tensor

variable (t : Tensor E F P) (x x' : RealFiltration E.Sub) (y y' : RealFiltration F.Sub) (S : E.Sub) (T : F.Sub)

theorem lovasz_inl (χ : P.Sub → ℝ) : lovasz χ (t.inl x) = lovasz (fun S => χ (t.left S)) x :=
  IsDimensionScalingReading.lovasz_filt t.left x χ

theorem lovasz_inr (χ : P.Sub → ℝ) : lovasz χ (t.inr y) = lovasz (fun T => χ (t.right T)) y := t.swap.lovasz_inl y χ

@[simp] theorem mean_inl : (t.inl x).mean = F.dim * x.mean := IsDimensionScalingReading.mean_filt t.left x

@[simp] theorem mean_inr : (t.inr y).mean = E.dim * y.mean := t.swap.mean_inl y

@[simp] theorem inner_inl : ⟪t.inl x, t.inl x'⟫ = F.dim * ⟪x, x'⟫ := IsDimensionScalingReading.inner_filt t.left x x'

@[simp] theorem inner_inr : ⟪t.inr y, t.inr y'⟫ = E.dim * ⟪y, y'⟫ := t.swap.inner_inl y y'

@[simp] theorem dist_inl : dist (t.inl x) (t.inl x') = √F.dim * dist x x' := IsDimensionScalingReading.dist_filt t.left x x'

@[simp] theorem dist_inr : dist (t.inr y) (t.inr y') = √E.dim * dist y y' := t.swap.dist_inl y y'

@[simp] theorem inl_zero : t.inl 0 = 0 := IsDimensionScalingReading.filt_zero t.left

@[simp] theorem inr_zero : t.inr 0 = 0 := t.swap.inl_zero

@[simp] theorem norm_inl : ‖t.inl x‖ = √F.dim * ‖x‖ := by
  rw [norm_def, norm_def, ← t.dist_inl, inl_zero]

@[simp] theorem norm_inr : ‖t.inr y‖ = √E.dim * ‖y‖ := t.swap.norm_inl y

@[simp] theorem inl_const (a : ℝ) : t.inl (const a) = const a := IsDimensionScalingReading.filt_const t.left a

@[simp] theorem inr_const (a : ℝ) : t.inr (const a) = const a := t.swap.inl_const a

theorem inl_indicator : t.inl (.indicator S) = .indicator (t.left S) := IsDimensionScalingReading.filt_indicator t.left S

theorem inr_indicator : t.inr (.indicator T) = .indicator (t.right T) := t.swap.inl_indicator T

theorem inl_smul (a : ℝ≥0) : t.inl (a • x) = a • t.inl x := IsDimensionScalingReading.filt_smul t.left x a

theorem inr_smul (a : ℝ≥0) : t.inr (a • y) = a • t.inr y := t.swap.inl_smul y a

theorem inl_coneAdd : t.inl (x ∔ x') = t.inl x ∔ t.inl x' := IsDimensionScalingReading.filt_coneAdd t.left x x'

theorem inr_coneAdd : t.inr (y ∔ y') = t.inr y ∔ t.inr y' := t.swap.inl_coneAdd y y'

theorem inl_translate (a : ℝ) : t.inl (x.translate a) = (t.inl x).translate a := rfl

theorem inr_translate (a : ℝ) : t.inr (y.translate a) = (t.inr y).translate a := rfl

theorem inl_mono : Monotone t.inl := IsDimensionScalingReading.filt_mono t.left

theorem inr_mono : Monotone t.inr := t.swap.inl_mono

@[fun_prop] theorem continuous_inl : Continuous t.inl := IsDimensionScalingReading.continuous_filt t.left

@[fun_prop] theorem continuous_inr : Continuous t.inr := t.swap.continuous_inl

@[fun_prop] theorem continuous_sum {α : Type*} [TopologicalSpace α] {x : α → RealFiltration E.Sub}
    {y : α → RealFiltration F.Sub} (hx : Continuous x) (hy : Continuous y) :
    Continuous fun a => t.sum (x a) (y a) := (t.continuous_inl.comp hx).coneAdd (t.continuous_inr.comp hy)

@[simp] theorem inner_inl_inr : ⟪t.inl x, t.inr y⟫ = x.mean * y.mean := by
  simp only [RealFiltration.inner_eq_lovasz_lovasz, lovasz_inl, lovasz_inr, val_inf,
    RealFiltration.lovasz_const_mul]
  simp only [mul_comm (val _), RealFiltration.lovasz_const_mul]
  exact mul_comm ..

@[simp] theorem inner_inr_inl : ⟪t.inr y, t.inl x⟫ = x.mean * y.mean := by
  rw [RealFiltration.inner_comm, inner_inl_inr]

@[simp] theorem mean_sum : (t.sum x y).mean = F.dim * x.mean + E.dim * y.mean := by
  simp [sum, RealFiltration.mean_coneAdd]

@[simp] theorem sum_zero : t.sum x 0 = t.inl x := by simp [sum]

@[simp] theorem zero_sum : t.sum 0 y = t.inr y := by simp [sum]

theorem smul_sum (a : ℝ≥0) : a • t.sum x y = t.sum (a • x) (a • y) := by
  rw [sum, sum, inl_smul, inr_smul, smul_coneAdd]

theorem sum_translate (a b : ℝ) : t.sum (x.translate a) (y.translate b) = (t.sum x y).translate (a + b) :=
  RealFiltration.translate_coneAdd_translate (t.inl x) (t.inr y) a b

variable {x x' y y'} in
@[gcongr] theorem sum_mono (hx : x ≤ x') (hy : y ≤ y') : t.sum x y ≤ t.sum x' y' :=
  RealFiltration.coneAdd_mono (t.inl_mono hx) (t.inr_mono hy)

variable {x y} in
theorem isBounded_sum {R R' : ℝ} (hx : x.IsBounded R) (hy : y.IsBounded R') : (t.sum x y).IsBounded (R + R') :=
  ⟨by simpa [sum_translate, add_comm] using t.sum_mono hx.1 hy.1,
    by simpa [sum_translate] using t.sum_mono hx.2 hy.2⟩

theorem inner_inl_sum : ⟪t.inl x', t.sum x y⟫ = F.dim * ⟪x', x⟫ + x'.mean * y.mean := by
  rw [sum, inner_coneAdd_rotate, inner_inl, inner_inl_inr]
  rw [← inl_coneAdd, inner_inr_inl, inner_inr_inl, inner_inr_inl, RealFiltration.mean_coneAdd, add_mul]

theorem inner_inr_sum : ⟪t.inr y', t.sum x y⟫ = E.dim * ⟪y', y⟫ + y'.mean * x.mean := by
  simpa using t.swap.inner_inl_sum y y' x

theorem sum_coneAdd_inr : t.sum x y ∔ t.inr y' = t.sum x (y ∔ y') := by
  rw [sum, sum, inr_coneAdd]
  exact coneAdd_assoc_of_additive ((t.inner_inr_sum ..).trans_le (by simp; linarith))

theorem sum_coneAdd_inl : t.sum x y ∔ t.inl x' = t.sum (x ∔ x') y := by
  simpa using t.swap.sum_coneAdd_inr y x x'

theorem inner_inr_sum_coneAdd_inl :
    ⟪t.inr y', t.sum x y ∔ t.inl x'⟫ = ⟪t.inr y', t.sum x y⟫ + ⟪t.inr y', t.inl x'⟫ := by
  rw [sum_coneAdd_inl, inner_inr_sum, inner_inr_sum, inner_inr_inl, RealFiltration.mean_coneAdd]; ring

theorem sum_coneAdd_sum : t.sum x y ∔ t.sum x' y' = t.sum (x ∔ x') (y ∔ y') := by
  rw [← sum_coneAdd_inr, ← sum_coneAdd_inl, coneAdd_assoc_of_additive (t.inner_inr_sum_coneAdd_inl ..).le]; rfl

theorem inner_sum_eq_add : ⟪t.sum x y, t.sum x' y'⟫ = ⟪t.sum x y, t.inl x'⟫ + ⟪t.sum x y, t.inr y'⟫ :=
  inner_coneAdd_rotate (t.inner_inr_sum_coneAdd_inl ..)

theorem inner_sum_sum : ⟪t.sum x y, t.sum x' y'⟫ =
    F.dim * ⟪x, x'⟫ + E.dim * ⟪y, y'⟫ + x.mean * y'.mean + x'.mean * y.mean := by
  rw [RealFiltration.inner_comm, inner_sum_eq_add, RealFiltration.inner_comm _ (t.inl x),
    RealFiltration.inner_comm _ (t.inr y), inner_inl_sum, inner_inr_sum]
  ring

theorem norm_sum_sq : ‖t.sum x y‖ ^ 2 = F.dim * ‖x‖ ^ 2 + E.dim * ‖y‖ ^ 2 + 2 * (x.mean * y.mean) := by
  simp only [← EuclideanCone.inner_self]; rw [inner_sum_sum]; ring

theorem dist_sum_sq : dist (t.sum x y) (t.sum x' y') ^ 2 =
    F.dim * dist x x' ^ 2 + E.dim * dist y y' ^ 2 + 2 * ((x.mean - x'.mean) * (y.mean - y'.mean)) := by
  simp only [RealFiltration.dist_sq_eq_inner, inner_sum_sum]; ring

theorem dist_sum_le : dist (t.sum x y) (t.sum x' y') ≤ √F.dim * dist x x' + √E.dim * dist y y' :=
  (dist_coneAdd_coneAdd_le ..).trans_eq (congrArg₂ _ (t.dist_inl ..) (t.dist_inr ..))

theorem inner_step_sum (a : ℝ) : ⟪.indicator ((t.sum x y).step a), t.sum x' y'⟫ =
    ⟪.indicator ((t.sum x y).step a), t.inl x'⟫ + ⟪.indicator ((t.sum x y).step a), t.inr y'⟫ :=
  (RealFiltration.inner_coneAdd_iff_forall_step ..).1 (t.inner_sum_eq_add ..) a

theorem inner_inf_inr : ⟪.indicator (t.left S ⊓ t.right T), t.inr y⟫ = val S * ⟪.indicator T, y⟫ := by
  simp only [RealFiltration.inner_indicator_eq_lovasz_val_inf, lovasz_inr, inf_assoc, ← map_inf t.right, val_inf,
    RealFiltration.lovasz_const_mul]

theorem inner_inf_inl : ⟪.indicator (t.left S ⊓ t.right T), t.inl x⟫ = val T * ⟪.indicator S, x⟫ := by
  rw [inf_comm]; exact t.swap.inner_inf_inr x T S

theorem inner_inf_sum : ⟪.indicator (t.left S ⊓ t.right T), t.sum x y⟫ =
    val T * ⟪.indicator S, x⟫ + val S * ⟪.indicator T, y⟫ := by
  have e : (t.sum (.indicator S) (.indicator T)).step 2 = t.left S ⊓ t.right T := by
    rw [sum, inl_indicator, inr_indicator, RealFiltration.indicator_coneAdd_indicator, RealFiltration.step_sup,
      RealFiltration.step_indicator, RealFiltration.step_smul_indicator]
    norm_num
  rw [← t.inner_inf_inl, ← t.inner_inf_inr, ← e, inner_step_sum]

variable {x x' y y'} in
theorem isOpposite_sum (hx : IsOpposite x x') (hy : IsOpposite y y') : IsOpposite (t.sum x y) (t.sum x' y') :=
  (t.sum_coneAdd_sum ..).trans ((congrArg₂ t.sum hx hy).trans (by simp))

@[simp] theorem map_inl (e : Embedding P Q) : (t.map e).inl x = e.filt (t.inl x) := rfl

@[simp] theorem map_inr (e : Embedding P Q) : (t.map e).inr y = e.filt (t.inr y) := rfl

@[simp] protected theorem map_sum (e : Embedding P Q) : (t.map e).sum x y = e.filt (t.sum x y) :=
  (e.filt_coneAdd (t.inl x) (t.inr y)).symm

@[simp] theorem comap_sum (e : Embedding A E) (f : Embedding B F) (x y) :
    (t.comap e f).sum x y = t.sum (e.filt x) (f.filt y) := rfl

end Tensor

end FontaineMazurTheory
