import Gln.GaussianModel.RationalPoints.TestFunctions.IteratedDifferences

noncomputable section
namespace GaussianFoundations.Points.Tests
open Filter Topology MeasureTheory Set
variable {Z : Flow} {α : Type*} {f g V W : Z → ℝ} {c r : ℝ} (z x : Z)

theorem decay_pos : 0 < decay z := Real.exp_pos _
@[simp] theorem decay_one : decay (1 : Z) = 1 := by simp [decay]
theorem decay_le_one : decay z ≤ 1 := Real.exp_le_one_iff.2 (by linarith [neg_abs_le (Z.pos z), abs_nonneg (Z.pos z)])
@[fun_prop] theorem continuous_decay : Continuous (decay (Z := Z)) := by unfold decay; fun_prop
theorem sqrt_exp : √(Z.exp z) = Real.exp (Z.pos z / 2) := (Real.exp_half _).symm
theorem sqrt_exp_pos : 0 < √(Z.exp z) := Real.sqrt_pos.2 (Z.exp_pos z)

theorem sqrt_mul_decay : √(Z.exp z) * decay z = Real.exp (-|Z.pos z|) := by
  rw [sqrt_exp, decay, ← Real.exp_add]; congr 1; ring

theorem adj_decay : (Z.exp z)⁻¹ * decay z⁻¹ = decay z := by
  simp only [decay, Flow.exp, ← Real.exp_neg, ← Real.exp_add, Z.pos_inv, abs_neg]; congr 1; ring

theorem integrable_exp_abs (p : 0 < c) : Integrable fun z : Z => Real.exp (-c * |Z.pos z|) :=
  Zeros.integrable_comp_pos (φ := fun x => Real.exp (-c * |x|)) <| by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := 0)]
    exact ((integrableOn_exp_mul_Iic p 0).congr_fun (fun x m => by simp [abs_of_nonpos m.out]) measurableSet_Iic).union
      ((exp_neg_integrableOn_Ioi 0 p).congr_fun (fun x m => by simp [abs_of_pos m.out]) measurableSet_Ioi)

structure Rough (f : Z → ℝ) : Prop where
  measurable : AEStronglyMeasurable f
  le : ∃ C ≥ 0, ∀ z, |f z| ≤ C * decay z

namespace Rough

protected theorem zero : Rough (0 : Z → ℝ) := ⟨aestronglyMeasurable_const, 0, by simp⟩

protected theorem add (h : Rough f) (k : Rough g) : Rough (f + g) :=
  let ⟨A, p, a⟩ := h.le; let ⟨B, q, b⟩ := k.le
  ⟨h.1.add k.1, A + B, by positivity, fun z => (abs_add_le _ _).trans (by linarith [a z, b z])⟩

theorem mul (h : Rough f) (m : AEStronglyMeasurable g) (b : ∀ z, |g z| ≤ c) : Rough (g * f) :=
  let ⟨A, p, a⟩ := h.le
  ⟨m.mul h.1, c * A, mul_nonneg ((abs_nonneg _).trans (b 1)) p, fun z => (norm_mul_le_of_le (a₁ := g z) (b z) (a z)).trans (mul_assoc ..).ge⟩

protected theorem smul (h : Rough f) (c : ℝ) : Rough (c • f) := h.mul (g := fun _ => c) aestronglyMeasurable_const fun _ => le_rfl
protected theorem neg (h : Rough f) : Rough (-f) := by simpa using h.smul (-1)
protected theorem sub (h : Rough f) (k : Rough g) : Rough (f - g) := h.add k.neg
protected theorem abs (h : Rough f) : Rough fun z => |f z| := ⟨h.1.norm, by simpa using h.le⟩

protected theorem sum {s : Finset α} {F : α → Z → ℝ} (h : ∀ i ∈ s, Rough (F i)) : Rough (∑ i ∈ s, F i) :=
  Finset.sum_induction F Rough (fun _ _ => .add) .zero h

theorem of_isBdd (h : Zeros.IsBdd f) : Rough f := by
  obtain ⟨C, b⟩ := (h.continuous_mul (continuous_decay.inv₀ fun z => (decay_pos z).ne')).bdd
  refine ⟨h.measurable.aestronglyMeasurable, C, (abs_nonneg _).trans (b 1), fun z => ?_⟩
  simpa [abs_of_pos (decay_pos z), inv_mul_le_iff₀' (decay_pos z)] using b z

theorem integrable_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : Rough f) {g : Z → E} (m : AEStronglyMeasurable g)
    (b : ∀ z, ‖g z‖ ≤ c * (1 + Z.exp z)) : Integrable fun z => f z • g z := by
  obtain ⟨C, p, a⟩ := h.le
  have q : 0 ≤ c := by simpa using (norm_nonneg _).trans (b 1)
  refine ((integrable_exp_abs one_half_pos).const_mul (C * c * 2)).mono' (h.1.smul m) (.of_forall fun z => ?_)
  have l : decay z * (1 + Z.exp z) ≤ 2 * Real.exp (-(1 / 2) * |Z.pos z|) := by
    rw [mul_one_add, two_mul, decay, Flow.exp, ← Real.exp_add]
    gcongr <;> linarith [neg_abs_le (Z.pos z), le_abs_self (Z.pos z)]
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg (a z) (b z) (abs_nonneg _) ((norm_nonneg _).trans (b z))).trans ?_
  linarith [mul_le_mul_of_nonneg_left l (mul_nonneg p q)]

theorem integrable_degrees (h : Rough f) : Integrable fun z => f z * (1 + Z.exp z) :=
  h.integrable_smul (g := fun z => 1 + Z.exp z) (c := 1) (by fun_prop) fun z => by simp [abs_of_pos (add_pos one_pos (Z.exp_pos z))]

protected theorem integrable (h : Rough f) : Integrable f := by
  simpa using h.integrable_smul (g := fun _ => (1 : ℝ)) (c := 1) (by fun_prop) fun z => by simp [(Z.exp_pos z).le]

theorem integrable_exp (h : Rough f) : Integrable fun z => Z.exp z * f z :=
  (h.integrable_degrees.sub h.integrable).congr (.of_forall fun z => by simp; ring)

theorem integrable_sqrt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : Rough f) {g : Z → E} (m : AEStronglyMeasurable g)
    (b : ∀ z, ‖g z‖ ≤ c * √(Z.exp z)) : Integrable fun z => f z • g z :=
  h.integrable_smul m fun z => (b z).trans (mul_le_mul_of_nonneg_left (by nlinarith [Real.sq_sqrt (Z.exp_pos z).le])
    (by simpa using (norm_nonneg _).trans (b 1)))

theorem profile (h : Rough f) (p : 0 ≤ f) : Profile f := ⟨p, h.integrable, h.integrable_exp⟩

end Rough

structure Slowly (W : Z → ℝ) : Prop where
  nonneg (x : Z) : 0 ≤ W x
  le (z x : Z) : decay z * W x ≤ W (z * x)

namespace Slowly

protected theorem decay : Slowly (decay (Z := Z)) := ⟨fun x => (decay_pos x).le, fun z x => by
  simp only [decay, ← Real.exp_add, Real.exp_le_exp, Z.pos_mul]; linarith [abs_add_le (Z.pos z) (Z.pos x)]⟩

theorem flat : Slowly fun z : Z => (√(Z.exp z))⁻¹ := ⟨fun _ => by positivity, fun z x => by
  simp only [decay, sqrt_exp, ← Real.exp_neg, ← Real.exp_add, Real.exp_le_exp, Z.pos_mul]; linarith [abs_nonneg (Z.pos z)]⟩

protected theorem smul (h : Slowly W) (p : 0 ≤ c) : Slowly (c • W) :=
  ⟨fun x => mul_nonneg p (h.1 x), fun z x => (mul_left_comm ..).trans_le (mul_le_mul_of_nonneg_left (h.le z x) p)⟩

protected theorem inf (h : Slowly V) (k : Slowly W) : Slowly (V ⊓ W) :=
  ⟨fun x => le_min (h.1 x) (k.1 x), fun z x => (mul_min_of_nonneg _ _ (decay_pos z).le).trans_le (min_le_min (h.le z x) (k.le z x))⟩

theorem near (h : Slowly W) {x y : Z} (l : |Z.pos y - Z.pos x| ≤ r) : W y ≤ Real.exp (2 * r) * W x := by
  have := h.le (x * y⁻¹) y
  rw [inv_mul_cancel_right] at this
  grw [← this, ← mul_assoc]
  refine le_mul_of_one_le_left (h.1 y) ?_
  simp only [decay, ← Real.exp_add, Real.one_le_exp_iff, Z.pos_mul, Z.pos_inv, ← sub_eq_add_neg, abs_sub_comm (Z.pos x)]
  linarith [abs_le.1 l]

end Slowly

structure Weight (W : Z → ℝ) : Prop extends Slowly W where
  rough : Rough W

theorem Weight.decay : Weight (decay (Z := Z)) := ⟨.decay, by fun_prop, 1, zero_le_one, fun z => by simp [abs_of_pos (decay_pos z)]⟩

theorem Weight.smul (h : Weight W) (p : 0 ≤ c) : Weight (c • W) := ⟨h.1.smul p, h.2.smul c⟩

def capped (η C : ℝ) (z : Z) : ℝ := min (η * (√(Z.exp z))⁻¹) (C * decay z)

theorem weight_capped (p : 0 ≤ r) (q : 0 ≤ c) : Weight (capped (Z := Z) r c) :=
  have s : Slowly (capped (Z := Z) r c) := (Slowly.flat.smul p).inf (Slowly.decay.smul q)
  ⟨s, Measurable.aestronglyMeasurable (by unfold capped; fun_prop), c, q, fun z => (abs_of_nonneg (s.1 z)).trans_le (min_le_right ..)⟩

theorem tendsto_capped (q : 0 ≤ c) : Tendsto (capped · c z) (𝓝 0) (𝓝 0) :=
  Continuous.tendsto' (by unfold capped; fun_prop) _ _ (by simpa [capped] using mul_nonneg q (decay_pos z).le)

theorem tendsto_integral_capped (q : 0 ≤ c) : Tendsto (fun η => ∫ z : Z, capped η c z * (1 + Z.exp z)) (𝓝[≥] 0) (𝓝 0) := by
  have := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[≥] 0) (F := fun η (z : Z) => capped η c z * (1 + Z.exp z)) _
    (eventually_nhdsWithin_of_forall fun η p => (weight_capped p q).rough.integrable_degrees.1)
    (eventually_nhdsWithin_of_forall fun η p => .of_forall fun z => norm_mul_le_of_le
      ((abs_of_nonneg ((weight_capped p q).nonneg z)).trans_le (min_le_right ..)) (abs_of_pos (add_pos one_pos (Z.exp_pos z))).le)
    (Weight.decay.smul q).rough.integrable_degrees (.of_forall fun z => ((tendsto_capped z q).mono_left nhdsWithin_le_nhds).mul_const _)
  simpa using this

theorem Below.conv {n} (h : Below n f V) (m : AEStronglyMeasurable g) (c : Continuous f) {b : Z → Z → ℝ} (i : ∀ x, Integrable (b x))
    (l : ∀ x y, |g y| * V (x * y⁻¹) ≤ b x y) (e : ∀ x, ∫ y, b x y ≤ W x) : Below n (Zeros.conv f g) W :=
  (Below.integral (F := fun y x => f (x * y⁻¹) * g y) (W := fun y x => b x y)
    (.of_forall fun y => ((h.right y⁻¹).smul (g y)).congr (fun _ => mul_comm ..) (l · y)) (fun _ => by fun_prop) i).mono e

end GaussianFoundations.Points.Tests
