import Gln.GaussianModel.Foundations.Zeros.Energy

noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Filter Topology Set Function
open scoped Pointwise
variable {Z : Flow} {A B C : Z → ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def leftShift₂ (z : Z) (A : Z → ℝ) (σ : Z) : ℝ := A (z⁻¹ * σ)

structure IsBdd (A : Z → ℝ) : Prop where
  measurable : Measurable A
  bdd : ∃ c, ∀ z, |A z| ≤ c
  compact : HasCompactSupport A

section
variable (A B) (z w : Z) (t : ℝ)

theorem conv_apply' : conv A B z = ∫ y, A y * B (y⁻¹ * z) := by
  rw [conv, ← integral_mul_right_eq_self _ z, ← integral_inv_eq_self]; simp

@[simp] theorem zero_conv : conv 0 A = 0 := by ext; simp [conv]
@[simp] theorem conv_zero : conv A 0 = 0 := by ext; simp [conv]
@[simp] theorem smul_conv : conv (t • A) B = t • conv A B := by ext; simp [conv, mul_assoc, integral_const_mul]
@[simp] theorem conv_smul : conv A (t • B) = t • conv A B := by ext; simp [conv, mul_left_comm _ t, integral_const_mul]
@[simp] theorem neg_conv : conv (-A) B = -conv A B := by ext; simp [conv, integral_neg]
@[simp] theorem conv_neg : conv A (-B) = -conv A B := by ext; simp [conv, integral_neg]

@[simp] theorem transpose_transpose : transpose (transpose A) = A := by ext z; simp [transpose, (Z.exp_pos z).ne']
@[simp] theorem transpose_zero : transpose (0 : Z → ℝ) = 0 := by ext; simp [transpose]
@[simp] theorem transpose_add : transpose (A + B) = transpose A + transpose B := by ext; simp [transpose, mul_add]
@[simp] theorem transpose_sub : transpose (A - B) = transpose A - transpose B := by ext; simp [transpose, mul_sub]
@[simp] theorem transpose_neg : transpose (-A) = -transpose A := by ext; simp [transpose]
@[simp] theorem transpose_smul : transpose (t • A) = t • transpose A := by ext; simp [transpose, mul_left_comm]

theorem transpose_conv : transpose (conv A B) = conv (transpose B) (transpose A) := by
  ext z
  rw [conv_apply', transpose, conv, ← integral_const_mul, ← integral_inv_eq_self]
  congr with y
  have := Z.exp_pos y
  simp [transpose]; field_simp

@[simp] theorem shift_one : shift 1 A = A := by ext; simp [shift]
@[simp] theorem leftShift₂_one : leftShift₂ 1 A = A := by ext; simp [leftShift₂]
theorem shift_shift : shift w (shift z A) = shift (z * w) A := by ext; simp [shift, mul_assoc]
theorem leftShift₂_leftShift₂ : leftShift₂ z (leftShift₂ w A) = leftShift₂ (z * w) A := by ext; simp [leftShift₂, mul_assoc]
theorem leftShift₂_real : leftShift₂ (Z.real t) A = shift (Z.real t) A := by ext; simp [leftShift₂, shift, ← Z.real_neg, Z.real_comm]
@[simp] theorem shift_zero : shift z 0 = 0 := rfl
@[simp] theorem shift_add : shift z (A + B) = shift z A + shift z B := rfl
@[simp] theorem shift_sub : shift z (A - B) = shift z A - shift z B := rfl
@[simp] theorem shift_smul : shift z (t • A) = t • shift z A := rfl
theorem conv_shift : conv A (shift z B) = shift z (conv A B) := by ext; simp [conv_apply', shift, mul_assoc]
theorem leftShift₂_conv : conv (leftShift₂ z A) B = leftShift₂ z (conv A B) := by ext; simp [conv, leftShift₂, mul_assoc]

theorem shift_conv : conv (shift z A) B = conv A (leftShift₂ z B) := by
  ext x; rw [eq_comm, conv, ← integral_mul_left_eq_self _ z]; simp [conv, shift, leftShift₂, mul_assoc]

theorem transpose_shift : transpose (shift z A) = Z.exp z • leftShift₂ z⁻¹ (transpose A) := by
  have := Z.exp_pos z
  ext; simp [transpose, shift, leftShift₂]; field_simp

theorem transpose_leftShift₂ : transpose (leftShift₂ z A) = Z.exp z • shift z⁻¹ (transpose A) := by
  have := Z.exp_pos z
  ext; simp [transpose, shift, leftShift₂]; field_simp

@[simp] theorem mass_zero : mass (0 : Z → ℝ) = 0 := by simp [mass]
@[simp] theorem comass_zero : comass (0 : Z → ℝ) = 0 := by simp [comass]
@[simp] theorem mass_smul : mass (t • A) = t * mass A := integral_const_mul ..
@[simp] theorem comass_smul : comass (t • A) = t * comass A := by simp [comass, mul_left_comm _ t, integral_const_mul]
@[simp] theorem mass_shift : mass (shift z A) = mass A := integral_mul_right_eq_self ..
@[simp] theorem mass_leftShift₂ : mass (leftShift₂ z A) = mass A := integral_mul_left_eq_self ..
@[simp] theorem mass_transpose : mass (transpose A) = comass A := by rw [mass, ← integral_inv_eq_self]; simp [transpose, comass]
@[simp] theorem comass_transpose : comass (transpose A) = mass A := by rw [← mass_transpose, transpose_transpose]

@[simp] theorem comass_shift : comass (shift z A) = Z.exp z * comass A := by rw [← mass_transpose, transpose_shift]; simp
@[simp] theorem comass_leftShift₂ : comass (leftShift₂ z A) = Z.exp z * comass A := by rw [← mass_transpose, transpose_leftShift₂]; simp

theorem support_conv : support (conv A B) ⊆ support A * support B := fun z h => by
  obtain ⟨y, h⟩ := exists_ne_zero_of_integral_ne_zero h
  exact ⟨_, left_ne_zero_of_mul h, _, right_ne_zero_of_mul h, by simp⟩

theorem tsupport_transpose : tsupport (transpose A) = (tsupport A)⁻¹ := by
  rw [tsupport, tsupport, inv_closure]; congr 1; ext z; simp [transpose, (Z.exp_pos z).ne']

theorem tsupport_shift : tsupport (shift z A) = (· * z⁻¹) ⁻¹' tsupport A := tsupport_comp_eq_preimage A (.mulRight z⁻¹)
theorem tsupport_leftShift₂ : tsupport (leftShift₂ z A) = (z⁻¹ * ·) ⁻¹' tsupport A := tsupport_comp_eq_preimage A (.mulLeft z⁻¹)

end

theorem conv_comm (h : ∀ x y, A (x * y) = A (y * x)) (B : Z → ℝ) : conv A B = conv B A := by
  ext z; rw [conv, conv_apply']; simp only [h z, mul_comm]

theorem conv_nonneg (a : 0 ≤ A) (b : 0 ≤ B) : 0 ≤ conv A B := fun _ => integral_nonneg fun _ => mul_nonneg (a _) (b _)
theorem transpose_nonneg (a : 0 ≤ A) : 0 ≤ transpose A := fun z => mul_nonneg (inv_pos.2 (Z.exp_pos z)).le (a _)
theorem shift_nonneg (a : 0 ≤ A) (z : Z) : 0 ≤ shift z A := fun σ => a (σ * z⁻¹)
theorem mass_nonneg (a : 0 ≤ A) : 0 ≤ mass A := integral_nonneg a
theorem comass_nonneg (a : 0 ≤ A) : 0 ≤ comass A := mass_transpose A ▸ mass_nonneg (transpose_nonneg a)

@[fun_prop] theorem continuous_transpose (a : Continuous A) : Continuous (transpose A) :=
  (Z.continuous_exp.inv₀ fun z => (Z.exp_pos z).ne').mul (a.comp continuous_inv)

@[fun_prop] theorem continuous_shift (a : Continuous A) (z : Z) : Continuous (shift z A) := a.comp (by fun_prop)
@[fun_prop] theorem continuous_leftShift₂ (a : Continuous A) (z : Z) : Continuous (leftShift₂ z A) := a.comp (by fun_prop)

theorem IsOpenProfile.isBdd (a : IsOpenProfile A) : IsBdd A :=
  ⟨a.lsc.measurable, a.bdd.imp fun _ h z => (abs_of_nonneg (a.nonneg z)).trans_le (h ⟨z, rfl⟩), a.compact⟩

theorem IsOpenProfile.of_continuous (c : Continuous A) (k : HasCompactSupport A) (p : 0 ≤ A) : IsOpenProfile A :=
  ⟨p, c.lowerSemicontinuous, c.bddAbove_range_of_hasCompactSupport k, k⟩

namespace IsBdd

theorem of_continuous (c : Continuous A) (k : HasCompactSupport A) : IsBdd A := ⟨c.measurable, c.bounded_above_of_compact_support k, k⟩
protected theorem zero : IsBdd (0 : Z → ℝ) := of_continuous continuous_const .zero

variable (a : IsBdd A) (b : IsBdd B)
include a

theorem integrable {μ : Measure Z} [IsFiniteMeasureOnCompacts μ] : Integrable A μ :=
  have ⟨_, h⟩ := a.bdd
  (integrableOn_iff_integrable_of_support_subset (subset_tsupport A)).1 <|
    Measure.integrableOn_of_bounded a.compact.measure_lt_top.ne a.measurable.aestronglyMeasurable (.of_forall h)

theorem integrable_smul {μ : Measure Z} [IsFiniteMeasureOnCompacts μ] {f : Z → E} (c : Continuous f) : Integrable (fun z => A z • f z) μ :=
  (integrableOn_iff_integrable_of_support_subset ((support_smul_subset_left A f).trans (subset_tsupport A))).1 <|
    a.integrable.integrableOn.smul_continuousOn c.continuousOn a.compact

theorem continuous_mul {f : Z → ℝ} (c : Continuous f) : IsBdd fun z => f z * A z := by
  obtain ⟨r, h⟩ := a.bdd
  obtain ⟨s, k⟩ := IsCompact.exists_bound_of_continuousOn a.compact c.continuousOn
  refine ⟨c.measurable.mul a.measurable, ⟨|s| * r, fun z => le_trans ?_ (mul_le_mul_of_nonneg_left (h z) (abs_nonneg s))⟩, a.compact.mul_left⟩
  by_cases e : A z = 0
  · simp [e]
  rw [abs_mul]; exact mul_le_mul_of_nonneg_right ((k z (subset_tsupport _ e)).trans (le_abs_self s)) (abs_nonneg _)

theorem comp_homeomorph (e : Z ≃ₜ Z) : IsBdd (A ∘ e) :=
  ⟨a.measurable.comp e.measurable, a.bdd.imp fun _ h _ => h _, a.compact.comp_homeomorph e⟩

theorem integrable_exp : Integrable fun z => Z.exp z * A z := (a.continuous_mul Z.continuous_exp).integrable
protected theorem smul (t : ℝ) : IsBdd (t • A) := a.continuous_mul continuous_const
protected theorem neg : IsBdd (-A) := by simpa using a.smul (-1)
protected theorem abs : IsBdd |A| := ⟨a.measurable.abs, by simpa using a.bdd, a.compact.abs⟩
protected theorem shift (z : Z) : IsBdd (shift z A) := a.comp_homeomorph (.mulRight _)
protected theorem isBdd_leftShift (z : Z) : IsBdd (leftShift₂ z A) := a.comp_homeomorph (.mulLeft _)

protected theorem transpose : IsBdd (transpose A) :=
  (a.comp_homeomorph (.inv Z)).continuous_mul (Z.continuous_exp.inv₀ fun z => (Z.exp_pos z).ne')

theorem mono (m : Measurable B) (h : ∀ z, |B z| ≤ A z) : IsBdd B :=
  ⟨m, a.bdd.imp fun _ k z => (h z).trans ((le_abs_self _).trans (k z)), a.compact.mono fun z n => ((abs_pos.2 n).trans_le (h z)).ne'⟩

protected theorem indicator {s : Set Z} (m : MeasurableSet s) : IsBdd (s.indicator A) :=
  a.abs.mono (a.measurable.indicator m) (norm_indicator_le_norm_self A)

include b

protected theorem add : IsBdd (A + B) :=
  have ⟨_, h⟩ := a.bdd
  have ⟨_, k⟩ := b.bdd
  ⟨a.measurable.add b.measurable, ⟨_, fun z => (abs_add_le _ _).trans (add_le_add (h z) (k z))⟩, a.compact.add b.compact⟩

protected theorem sub : IsBdd (A - B) := a.add b.neg

protected theorem mul : IsBdd (A * B) :=
  have ⟨c, h⟩ := a.bdd
  (b.abs.smul c).mono (a.measurable.mul b.measurable) fun z => (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right (h z) (abs_nonneg _))

protected theorem sup : IsBdd (A ⊔ B) := (a.abs.add b.abs).mono (a.measurable.sup b.measurable) fun z => by simp; grind
protected theorem inf : IsBdd (A ⊓ B) := (a.abs.add b.abs).mono (a.measurable.inf b.measurable) fun z => by simp; grind

theorem integrable_conv (z : Z) : Integrable fun y => A (z * y⁻¹) * B y :=
  ((a.comp_homeomorph ((Homeomorph.inv Z).trans (.mulLeft z))).mul b).integrable

omit a b in
protected theorem sum {ι : Type*} {s : Finset ι} {A : ι → Z → ℝ} (h : ∀ i ∈ s, IsBdd (A i)) : IsBdd (∑ i ∈ s, A i) :=
  Finset.sum_induction _ _ (fun _ _ => .add) .zero h

end IsBdd

theorem abs_conv_le {c : ℝ} (a : Integrable A) (b : ∀ z, |B z| ≤ c) (z : Z) : |conv A B z| ≤ (∫ y, |A y|) * c := by
  rw [conv_apply', ← integral_mul_const, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (a.abs.mul_const c) (.of_forall fun y => norm_mul_le_of_le le_rfl (b _))

theorem abs_conv_le' {c : ℝ} (a : ∀ z, |A z| ≤ c) (b : Integrable B) (z : Z) : |conv A B z| ≤ c * ∫ y, |B y| := by
  rw [conv, ← integral_const_mul, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (b.abs.const_mul c) (.of_forall fun y => norm_mul_le_of_le (a _) le_rfl)

section
variable (a : IsBdd A) (b : IsBdd B) (c : IsBdd C)
include a b

theorem mass_add : mass (A + B) = mass A + mass B := integral_add a.integrable b.integrable
theorem mass_sub : mass (A - B) = mass A - mass B := integral_sub a.integrable b.integrable
theorem comass_add : comass (A + B) = comass A + comass B := by simp only [← mass_transpose, transpose_add, mass_add a.transpose b.transpose]
theorem comass_sub : comass (A - B) = comass A - comass B := by simp only [← mass_transpose, transpose_sub, mass_sub a.transpose b.transpose]
theorem mass_mono (h : A ≤ B) : mass A ≤ mass B := integral_mono a.integrable b.integrable h
theorem comass_mono (h : A ≤ B) : comass A ≤ comass B := by simpa [comass_sub b a] using comass_nonneg (sub_nonneg.2 h)

section
include c

theorem add_conv : conv (A + B) C = conv A C + conv B C := by
  ext z; simp [conv, add_mul, integral_add (a.integrable_conv c z) (b.integrable_conv c z)]

theorem conv_add : conv A (B + C) = conv A B + conv A C := by
  ext z; simp [conv, mul_add, integral_add (a.integrable_conv b z) (a.integrable_conv c z)]

theorem sub_conv : conv (A - B) C = conv A C - conv B C := by simp [sub_eq_add_neg, add_conv a b.neg c]
theorem conv_sub : conv A (B - C) = conv A B - conv A C := by simp [sub_eq_add_neg, conv_add a b c.neg]

theorem conv_mono_left (h : A ≤ B) (p : 0 ≤ C) : conv A C ≤ conv B C := by simpa [sub_conv b a c] using conv_nonneg (sub_nonneg.2 h) p
theorem conv_mono_right (p : 0 ≤ A) (h : B ≤ C) : conv A B ≤ conv A C := by simpa [conv_sub a c b] using conv_nonneg p (sub_nonneg.2 h)

end

theorem continuous_conv : Continuous (conv A B) := by
  obtain ⟨c, h⟩ := b.bdd
  refine continuous_of_uniform_approx_of_continuous fun u m => ?_
  obtain ⟨ε, p, m⟩ := Metric.mem_uniformity_dist.1 m
  obtain ⟨δ, q, l⟩ := exists_pos_mul_lt p c
  obtain ⟨A', k, near, d, -⟩ := (a.integrable (μ := volume)).exists_hasCompactSupport_integral_sub_le q
  have a' := IsBdd.of_continuous d k
  refine ⟨conv A' B, ?_, fun z => m ?_⟩
  · obtain ⟨r, e⟩ := a'.bdd
    have := b.measurable
    exact continuous_of_dominated (bound := fun y => r * ‖B y‖) (fun _ => by fun_prop) (fun _ => .of_forall fun _ => norm_mul_le_of_le (e _) le_rfl)
      (b.integrable.norm.const_mul r) (.of_forall fun _ => by fun_prop)
  have := abs_conv_le (a.sub a').integrable h z
  rw [sub_conv a a' b] at this
  exact (this.trans (mul_le_mul_of_nonneg_right near ((abs_nonneg _).trans (h 1)))).trans_lt (by linarith)

theorem tsupport_conv : tsupport (conv A B) ⊆ tsupport A * tsupport B :=
  closure_minimal ((support_conv A B).trans (mul_subset_mul subset_closure subset_closure)) (IsCompact.mul a.compact b.compact).isClosed

protected theorem IsBdd.conv : IsBdd (conv A B) :=
  .of_continuous (continuous_conv a b) ((IsCompact.mul a.compact b.compact).of_isClosed_subset isClosed_closure (tsupport_conv a b))

theorem IsBdd.integrable_pair {f : Z × Z → E} (c : Continuous f) : Integrable (fun p : Z × Z => (A p.1 * B p.2) • f p) (volume.prod volume) :=
  ((a.integrable.mul_prod b.integrable).integrableOn.smul_continuousOn c.continuousOn
    (IsCompact.prod a.compact b.compact)).integrable_of_forall_notMem_eq_zero fun p n => by
      rcases not_and_or.1 n with n | n <;> simp [image_eq_zero_of_notMem_tsupport n]

theorem integral_conv_smul [CompleteSpace E] {f : Z → E} (c : Continuous f) : ∫ z, conv A B z • f z = ∫ x, A x • ∫ y, B y • f (x * y) := by
  simp only [conv_apply', ← integral_smul_const]
  rw [← integral_integral_swap]
  · congr with x
    rw [← integral_mul_left_eq_self _ x]; simp [mul_smul, integral_smul]
  simpa [comp_def, uncurry_def] using (measurePreserving_prod_inv_mul volume volume).integrable_comp_of_integrable
    (a.integrable_pair b (c.comp continuous_mul))

theorem mass_conv : mass (conv A B) = mass A * mass B := by
  simpa [mass, integral_mul_const] using integral_conv_smul a b (continuous_const (y := (1 : ℝ)))

theorem comass_conv : comass (conv A B) = comass A * comass B := by
  simp only [← mass_transpose, transpose_conv, mass_conv b.transpose a.transpose, mul_comm]

theorem integral_abs_conv_le : ∫ z, |conv A B z| ≤ (∫ z, |A z|) * ∫ z, |B z| :=
  (mass_mono (a.conv b).abs (a.abs.conv b.abs) fun _ => abs_integral_le_integral_abs.trans (by simp [conv])).trans (mass_conv a.abs b.abs).le

include c in
theorem conv_assoc : conv (conv A B) C = conv A (conv B C) := by
  ext z
  simp only [conv_apply', ← integral_mul_const]
  rw [← integral_integral_swap]
  · congr with x
    rw [← integral_mul_left_eq_self _ x]; simp [mul_assoc, integral_const_mul]
  obtain ⟨r, h⟩ := c.bdd
  exact ((measurePreserving_prod_inv_mul volume volume).integrable_comp_of_integrable (a.integrable.mul_prod b.integrable)).mul_bdd
    (c.measurable.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun _ => h _)

end

section
variable {ι : Type*} {s : Finset ι} {F : ι → Z → ℝ} (h : ∀ i ∈ s, IsBdd (F i))
include h

theorem sum_conv (b : IsBdd B) : conv (∑ i ∈ s, F i) B = ∑ i ∈ s, conv (F i) B := by
  ext z; simp [conv, Finset.sum_mul, integral_finsetSum s fun i m => (h i m).integrable_conv b z]

theorem conv_sum (a : IsBdd A) : conv A (∑ i ∈ s, F i) = ∑ i ∈ s, conv A (F i) := by
  ext z; simp [conv, Finset.mul_sum, integral_finsetSum s fun i m => a.integrable_conv (h i m) z]

theorem mass_sum : mass (∑ i ∈ s, F i) = ∑ i ∈ s, mass (F i) := by simp [mass, integral_finsetSum s fun i m => (h i m).integrable (μ := volume)]

theorem comass_sum : comass (∑ i ∈ s, F i) = ∑ i ∈ s, comass (F i) := by
  simp [comass, Finset.mul_sum, integral_finsetSum s fun i m => (h i m).integrable_exp]

end
end GaussianFoundations.Zeros
