import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear

noncomputable section

namespace SteinbergRankThree.Hodge
open scoped RealInnerProductSpace

class LorentzAxis (E : Type*) [NormedAddCommGroup E] where
  axis : E
  norm_axis : ‖axis‖ = 1

export LorentzAxis (axis norm_axis)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [LorentzAxis E] {a b c h : E}

variable (E) in
def innerForm : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ

@[irreducible] def form : E →L[ℝ] E →L[ℝ] ℝ :=
  (2 : ℝ) • (innerSL ℝ (axis : E)).smulRight (innerSL ℝ (axis : E)) - innerForm E

def dot (a b : E) : ℝ := form a b

@[inherit_doc form] scoped infixl:72 " ⬝ " => dot

theorem dot_eq (a b : E) : a ⬝ b = 2 * ⟪axis, a⟫ * ⟪axis, b⟫ - ⟪a, b⟫ := by
  unfold dot form
  show 2 * (⟪axis, a⟫ * ⟪axis, b⟫) - ⟪a, b⟫ = _
  ring

theorem dot_comm (a b : E) : a ⬝ b = b ⬝ a := by rw [dot_eq, dot_eq, real_inner_comm a b]; ring
@[simp] theorem add_dot (a b c : E) : (a + b) ⬝ c = a ⬝ c + b ⬝ c := by simp [dot]
@[simp] theorem dot_add (a b c : E) : a ⬝ (b + c) = a ⬝ b + a ⬝ c := by simp [dot]
@[simp] theorem sub_dot (a b c : E) : (a - b) ⬝ c = a ⬝ c - b ⬝ c := by simp [dot]
@[simp] theorem dot_sub (a b c : E) : a ⬝ (b - c) = a ⬝ b - a ⬝ c := by simp [dot]
@[simp] theorem neg_dot (a b : E) : (-a) ⬝ b = -(a ⬝ b) := by simp [dot]
@[simp] theorem dot_neg (a b : E) : a ⬝ (-b) = -(a ⬝ b) := by simp [dot]
@[simp] theorem zero_dot (a : E) : 0 ⬝ a = 0 := by simp [dot]
@[simp] theorem dot_zero (a : E) : a ⬝ 0 = 0 := by simp [dot]
@[simp] theorem smul_dot (t : ℝ) (a b : E) : (t • a) ⬝ b = t * (a ⬝ b) := by simp [dot]
@[simp] theorem dot_smul (t : ℝ) (a b : E) : a ⬝ (t • b) = t * (a ⬝ b) := by simp [dot]
theorem sum_dot {α : Type*} (s : Finset α) (f : α → E) (b : E) : (∑ i ∈ s, f i) ⬝ b = ∑ i ∈ s, f i ⬝ b := by simp [dot]
theorem dot_sum {α : Type*} (s : Finset α) (f : α → E) (b : E) : b ⬝ (∑ i ∈ s, f i) = ∑ i ∈ s, b ⬝ f i := by simp [dot]

@[fun_prop] theorem _root_.Continuous.hodgeDot {X : Type*} [TopologicalSpace X] {f g : X → E} (a : Continuous f) (b : Continuous g) :
    Continuous fun x => f x ⬝ g x := by
  simp only [dot_eq]; fun_prop

structure Timelike (h : E) : Prop where
  pos : 0 < h ⬝ h
  forward : 0 < axis ⬝ h

def Prim (h : E) : Type _ := LinearMap.ker (form h : E →L[ℝ] ℝ).toLinearMap

instance : AddCommGroup (Prim h) := inferInstanceAs (AddCommGroup (LinearMap.ker _))
instance : Module ℝ (Prim h) := inferInstanceAs (Module ℝ (LinearMap.ker _))

theorem axis_dot (a : E) : axis ⬝ a = ⟪axis, a⟫ := by simp [dot_eq, norm_axis]; ring

theorem dot_self (a : E) : a ⬝ a = 2 * (axis ⬝ a) ^ 2 - ‖a‖ ^ 2 := by rw [axis_dot, dot_eq, real_inner_self_eq_norm_sq]; ring

@[simp] theorem axis_dot_axis : (axis : E) ⬝ axis = 1 := by simp [axis_dot, norm_axis]

theorem timelike_axis : Timelike (axis : E) := ⟨by simp, by simp⟩

theorem abs_dot_le (a b : E) : |a ⬝ b| ≤ ‖a‖ * ‖b‖ := by
  have e : ‖(2 * ⟪axis, a⟫) • axis - a‖ = ‖a‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_smul, norm_axis, real_inner_smul_left, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  simpa only [e, inner_sub_left, real_inner_smul_left, dot_eq] using abs_real_inner_le_norm ((2 * ⟪axis, a⟫) • axis - a) b

theorem eq_zero_of_dot (z : ∀ b, a ⬝ b = 0) : a = 0 := by simpa [dot_comm axis, z] using dot_self a

theorem axis_sq_le (a b : E) : (axis ⬝ b) ^ 2 * (a ⬝ a) + (axis ⬝ a) ^ 2 * (b ⬝ b) ≤ 2 * (axis ⬝ a) * (axis ⬝ b) * (a ⬝ b) := by
  have := dot_self ((axis ⬝ b) • a - (axis ⬝ a) • b)
  simp only [dot_sub, sub_dot, dot_smul, smul_dot, dot_comm b a] at this
  nlinarith [sq_nonneg ‖(axis ⬝ b) • a - (axis ⬝ a) • b‖]

namespace Timelike
variable (t : Timelike h)
include t

theorem sq_le (a : E) : ((axis ⬝ a) * (h ⬝ h) - (axis ⬝ h) * (h ⬝ a)) ^ 2 ≤ (axis ⬝ h) ^ 2 * ((h ⬝ a) ^ 2 - (h ⬝ h) * (a ⬝ a)) := by
  nlinarith [mul_le_mul_of_nonneg_left (axis_sq_le h a) t.pos.le]

theorem index (a : E) : (h ⬝ h) * (a ⬝ a) ≤ (h ⬝ a) ^ 2 :=
  sub_nonneg.1 (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (t.sq_le a)) (pow_pos t.forward 2))

theorem exists_norm_le : ∃ C > 0, ∀ a : E, ‖a‖ ^ 2 ≤ C * (2 * (h ⬝ a) ^ 2 - (h ⬝ h) * (a ⬝ a)) := by
  have p := t.pos
  refine ⟨(4 * (axis ⬝ h) ^ 2 + h ⬝ h) / (h ⬝ h) ^ 2, by positivity, fun a => ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), show ‖a‖ ^ 2 = 2 * (axis ⬝ a) ^ 2 - a ⬝ a by linarith [dot_self a]]
  nlinarith [t.sq_le a, sq_nonneg ((axis ⬝ a) * (h ⬝ h) - 2 * (axis ⬝ h) * (h ⬝ a)), mul_nonneg p.le (sq_nonneg (h ⬝ a))]

theorem of_pos (p : 0 < a ⬝ a) (d : 0 ≤ h ⬝ a) : Timelike a := ⟨p, not_le.1 fun n => by
  nlinarith [axis_sq_le h a, mul_pos (pow_pos t.forward 2) p, mul_nonneg (sq_nonneg (axis ⬝ a)) t.pos.le, mul_nonneg t.forward.le d]⟩

theorem axis_nonneg (p : 0 ≤ a ⬝ a) (d : 0 ≤ h ⬝ a) : 0 ≤ axis ⬝ a := not_lt.1 fun n => by
  nlinarith [axis_sq_le h a, mul_nonneg (sq_nonneg (axis ⬝ h)) p, mul_pos (sq_pos_of_neg n) t.pos, mul_nonneg t.forward.le d]

theorem sqrt_mul_le (pa : 0 ≤ a ⬝ a) (da : 0 ≤ h ⬝ a) (pb : 0 ≤ b ⬝ b) (db : 0 ≤ h ⬝ b) : √(a ⬝ a) * √(b ⬝ b) ≤ a ⬝ b := by
  have z {a : E} (p : 0 ≤ a ⬝ a) (e : 0 = axis ⬝ a) : a = 0 := by simpa [dot_self a, ← e] using p
  obtain x | x := (t.axis_nonneg pa da).eq_or_lt
  · simp [z pa x]
  obtain y | y := (t.axis_nonneg pb db).eq_or_lt
  · simp [z pb y]
  have := axis_sq_le a b
  rw [← Real.sq_sqrt pa, ← Real.sq_sqrt pb] at this
  exact le_of_mul_le_mul_left (by nlinarith [sq_nonneg ((axis ⬝ b) * √(a ⬝ a) - (axis ⬝ a) * √(b ⬝ b))]) (mul_pos x y)

end Timelike

namespace Prim

def valₗ : Prim h →ₗ[ℝ] E := Submodule.subtype _

theorem valₗ_injective : Function.Injective (valₗ (h := h)) := Subtype.val_injective
theorem dot_valₗ (x : Prim h) : h ⬝ valₗ x = 0 := x.2

variable [t : Fact (Timelike h)]

@[reducible] def core : InnerProductSpace.Core ℝ (Prim h) where
  inner x y := -(valₗ x ⬝ valₗ y)
  conj_inner_symm x y := by simp [dot_comm]
  re_inner_nonneg x := by
    have := t.out.index (valₗ x); have p := t.out.pos
    rw [dot_valₗ] at this; simp only [RCLike.re_to_real]; nlinarith
  add_left x y z := by simp only [map_add, add_dot]; ring
  smul_left x y r := by simp
  definite x z := by
    obtain ⟨C, -, c⟩ := t.out.exists_norm_le
    have := c (valₗ x)
    rw [dot_valₗ, neg_eq_zero.1 z] at this
    exact valₗ_injective (by simpa using this)

instance : NormedAddCommGroup (Prim h) := core.toNormedAddCommGroup
instance : InnerProductSpace ℝ (Prim h) := .ofCore core.toCore

theorem norm_sq (x : Prim h) : ‖x‖ ^ 2 = -(valₗ x ⬝ valₗ x) := (real_inner_self_eq_norm_sq x).symm

theorem norm_le (x : Prim h) : ‖x‖ ≤ ‖valₗ x‖ :=
  abs_norm x ▸ abs_le_of_sq_le_sq (by rw [norm_sq, sq]; exact (neg_le_abs _).trans (abs_dot_le ..)) (norm_nonneg _)

theorem continuous_valₗ : Continuous (valₗ (h := h)) := by
  obtain ⟨C, p, c⟩ := t.out.exists_norm_le
  refine AddMonoidHomClass.continuous_of_bound _ √(C * (h ⬝ h)) fun x => abs_norm (valₗ x) ▸ abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (mul_pos p t.out.pos).le, norm_sq]
  exact (c _).trans_eq (by rw [dot_valₗ]; ring)

instance instCompleteSpace [CompleteSpace E] : CompleteSpace (Prim h) := by
  let f : Prim h →L[ℝ] E := ⟨valₗ, continuous_valₗ⟩
  have a := f.antilipschitz_of_bound (K := 1) fun x => by simpa [f] using norm_le x
  refine (completeSpace_iff_isComplete_range (a.isUniformInducing f.uniformContinuous)).2 ?_
  have : Set.range f = {a | h ⬝ a = 0} := Set.ext fun a => ⟨fun ⟨x, e⟩ => e ▸ dot_valₗ x, fun z => ⟨⟨a, z⟩, rfl⟩⟩
  exact this ▸ (isClosed_eq (by fun_prop) continuous_const).isComplete

def val : Prim h →L[ℝ] E := ⟨valₗ, continuous_valₗ⟩

theorem val_injective : Function.Injective (val (h := h)) := valₗ_injective
@[simp] theorem dot_val (x : Prim h) : h ⬝ val x = 0 := x.2
theorem inner_eq (x y : Prim h) : ⟪x, y⟫ = -(val x ⬝ val y) := rfl

theorem exists_proj : ∃ f : E →L[ℝ] Prim h, ∀ a, val (f a) = a - (h ⬝ a / (h ⬝ h)) • h := by
  let g : E →L[ℝ] E := .id ℝ E - ((h ⬝ h)⁻¹ • form h).smulRight h
  have e (a) : g a = a - (h ⬝ a / (h ⬝ h)) • h := by simp [g, dot, div_eq_inv_mul]
  let f : E →ₗ[ℝ] Prim h := g.toLinearMap.codRestrict _ fun a => show h ⬝ g a = 0 by simp [e, t.out.pos.ne']
  exact ⟨f.mkContinuous ‖g‖ fun a => (norm_le _).trans (g.le_opNorm a), e⟩

variable (h) in
def proj : E →L[ℝ] Prim h := exists_proj.choose

theorem val_proj (a : E) : val (proj h a) = a - (h ⬝ a / (h ⬝ h)) • h := exists_proj.choose_spec a

@[simp] theorem proj_val (x : Prim h) : proj h (val x) = x := val_injective (by simp [val_proj])

end Prim

end SteinbergRankThree.Hodge
