import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.LorentzForms

namespace SteinbergRankThree.Frobenius
open Filter Topology Hodge
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [LorentzAxis E]

variable (E) in
def Cone : Type := E

instance : NormedAddCommGroup (Cone E) := inferInstanceAs (NormedAddCommGroup E)

noncomputable instance : InnerProductSpace ℝ (Cone E) := inferInstanceAs (InnerProductSpace ℝ E)

instance : LorentzAxis (Cone E) := ‹LorentzAxis E›

def InForwardCone (a : E) : Prop := ‖a‖ ≤ √2 * ⟪axis, a⟫

theorem axis_dot (a : E) : axis ⬝ a = ⟪axis, a⟫ := by simp [dot_eq, norm_axis]; ring

theorem inForwardCone_iff_axis {a : E} : InForwardCone a ↔ 0 ≤ a ⬝ a ∧ 0 ≤ axis ⬝ a := by
  have s : (√2 * ⟪axis, a⟫) ^ 2 = 2 * ⟪axis, a⟫ * ⟪axis, a⟫ := by simp [mul_pow]; ring
  rw [axis_dot, dot_eq, real_inner_self_eq_norm_sq, sub_nonneg, ← s]
  exact ⟨fun h => ⟨by gcongr; exact h, nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h) (by positivity)⟩, fun ⟨h, p⟩ => le_of_sq_le_sq h (by positivity)⟩

theorem timelike_axis : Timelike (axis : E) := by constructor <;> simp [axis_dot, norm_axis]

theorem InForwardCone.sqrt_mul_le {a b : E} (x : InForwardCone a) (y : InForwardCone b) : √(a ⬝ a) * √(b ⬝ b) ≤ a ⬝ b := by
  rw [inForwardCone_iff_axis] at x y; exact timelike_axis.sqrt_mul_le x.1 x.2 y.1 y.2

theorem InForwardCone.dot_nonneg {a b : E} (x : InForwardCone a) (y : InForwardCone b) : 0 ≤ a ⬝ b := le_trans (by positivity) (x.sqrt_mul_le y)

theorem inForwardCone_of_timelike {h : E} (t : Timelike h) : InForwardCone h := inForwardCone_iff_axis.2 ⟨t.1.le, t.2.le⟩

theorem inForwardCone_iff {h a : E} (t : Timelike h) : InForwardCone a ↔ 0 ≤ a ⬝ a ∧ 0 ≤ h ⬝ a := by
  refine ⟨fun c => ⟨(inForwardCone_iff_axis.1 c).1, (inForwardCone_of_timelike t).dot_nonneg c⟩, fun ⟨p, q⟩ => inForwardCone_iff_axis.2 ⟨p, ?_⟩⟩
  exact le_trans (by positivity) (t.sqrt_mul_le timelike_axis.1.le (dot_comm h _ ▸ t.2.le) p q)

theorem InForwardCone.add {a b : E} (x : InForwardCone a) (y : InForwardCone b) : InForwardCone (a + b) := by
  unfold InForwardCone at *; grw [norm_add_le, x, y, inner_add_right, mul_add]

theorem InForwardCone.smul {a : E} {t : ℝ} (x : InForwardCone a) (p : 0 ≤ t) : InForwardCone (t • a) := by
  unfold InForwardCone at *; grw [norm_smul_of_nonneg p, x, inner_smul_right, mul_left_comm]

theorem InForwardCone.timelike_add {a h : E} (x : InForwardCone a) (t : Timelike h) : Timelike (a + h) := by
  have := x.dot_nonneg (inForwardCone_of_timelike t)
  rw [inForwardCone_iff_axis] at x
  constructor <;> simp only [add_dot, dot_add, dot_comm h a] <;> linarith [t.1, t.2]

instance : PartialOrder (Cone E) where
  le a b := InForwardCone (b - a)
  le_refl _ := by simp [InForwardCone]
  le_trans _ _ _ x y := by simpa using InForwardCone.add y x
  le_antisymm a b x y := by
    simp only [InForwardCone, inner_sub_right, norm_sub_rev b] at x y
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))

theorem Cone.le_iff {a b : Cone E} : a ≤ b ↔ InForwardCone (b - a) := .rfl

theorem Cone.nonneg_iff {a : Cone E} : 0 ≤ a ↔ InForwardCone a := by simp [le_iff]

instance : IsOrderedAddMonoid (Cone E) where
  add_le_add_left := by simp [Cone.le_iff]

instance : IsOrderedModule ℝ (Cone E) := .of_smul_nonneg fun t p a h => by
  simp only [Cone.nonneg_iff, InForwardCone, norm_smul_of_nonneg p, inner_smul_right] at *
  grw [h, mul_left_comm]

theorem eventually_timelike {h : E} (t : Timelike h) : ∀ᶠ a in 𝓝 h, Timelike a := by
  filter_upwards [(Continuous.tendsto (f := fun a : E => a ⬝ a) (by fun_prop) h).eventually_const_lt t.1,
    (Continuous.tendsto (f := fun a : E => axis ⬝ a) (by fun_prop) h).eventually_const_lt t.2] with _ using .mk

theorem Cone.normal (h : Cone E) : ∃ c, ∀ (a : Cone E) (t : ℝ), 0 ≤ a → 0 ≤ t → a ≤ t • h → ‖a‖ ≤ c * t := ⟨√2 * ⟪axis, h⟫, fun a t p _ l => by
  rw [nonneg_iff] at p
  simp only [le_iff, InForwardCone, inner_sub_right, inner_smul_right] at p l
  linarith [norm_nonneg (t • h - a)]⟩

end SteinbergRankThree.Frobenius
