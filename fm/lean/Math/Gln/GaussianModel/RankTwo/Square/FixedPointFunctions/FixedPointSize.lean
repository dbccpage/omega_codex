import Gln.GaussianModel.RankTwo.GenericSurface.GenericValues
import Gln.GaussianModel.RankTwo.Planes.Equivalences

noncomputable section
namespace RankTwoForms
open Lattices Planes Real
variable (g : Anchor) (m : Member) {s w : Leg}

def Anchor.flat : G := g.g * dil (.exp (0, 0, g.sheet))⁻¹

theorem Anchor.flat_mirror : g.mirror.flat = g.flat * fricke := by simp [flat, mirror, mul_assoc, dil_mul_fricke, ← dil_inv, ← Leg.exp_neg]

@[simps -fullyApplied] def Member.anchor : Anchor := ⟨m.g * g.g * dil (m.leg 0 / m.leg 1), g.sheet + (m.leg 0 / m.leg 1).cls⟩

def Member.pointLeg (e : Cls) : Leg := m.leg 0 / m.leg 1 * (Leg.exp (0, 0, e + (m.leg 0 / m.leg 1).cls))⁻¹

def Member.point (m : Member) (g : Anchor) : G := m.g * g.g * dil (m.pointLeg g.sheet)

theorem Member.flat_anchor : (m.anchor g).flat = m.point g := by rw [point, pointLeg, dil_mul, ← mul_assoc]; rfl

theorem Planes.AtPoint.log_size_mul (g h : G) : log (size (g * h)) ≤ log (size g) + log (size h) :=
  have p (g : G) : 0 < size g := two_pos.trans_le (two_le_size g)
  (log_le_log (p _) (size_mul_le g h)).trans_eq (log_mul (p _).ne' (p _).ne')

theorem Anchor.exists_size_mirror : ∃ K ≥ 1, ∀ g : Anchor, log (size g.mirror.flat) ≤ K * log (size g.flat) :=
  have := Problem.half_le_log_size fricke
  ⟨1 + 2 * log (size fricke), by linarith, fun g => by grw [flat_mirror, AtPoint.log_size_mul]; nlinarith [Problem.half_le_log_size g.flat]⟩

open Problem in
theorem Anchor.size_ofPoint : (ofPoint g.g s w g.sheet).Size (2 * (s + w) * log (size g.flat)) := by
  let r : Leg := .exp (0, 0, g.sheet)
  obtain ⟨t, e, l, low⟩ : ∃ t : Leg, posn w.log = posn (r⁻¹ * t * s).log ∧ t.skew ≤ max 1 Leg.maxSkew ∧ IsBoundedSheet t.cls :=
    ⟨.exp (posn (r.log + (w.log - s.log))).lift, by simp [-posn_apply], le_max_of_le_right (Leg.skew_le_maxSkew (Leg.norm_lift_le _)), isBoundedSheet_lift _⟩
  have n : ((r⁻¹ * t * s : Leg) : ℝ) = w := congrArg (exp ·.1) e.symm
  have root : fldRoot (s / w) = (fldRoot t)⁻¹ := by rw [← n, Leg.coe_mul, div_mul_cancel_right₀ s.pos.ne', fldRoot, log_inv, neg_div, exp_neg]; simp [r, fldRoot]
  have o := le_max_left 1 Leg.maxSkew
  refine ⟨.on t.cls (g.flat * dil t) s (r⁻¹ * t * s) 0, ?_, (bound_ordinary (B := g.flat * dil t) (s := s) (w := r⁻¹ * t * s)).mono ?_, low⟩
  · convert Near.near_ofPoint_of_position_eq rfl e using 1; ext : 1 <;> simp [flat, dil_mul, mul_assoc, r, Leg.cls, mul_div_assoc]
  generalize g.flat = g
  have := column_nonneg g 0; have := column_nonneg g 1; have := column_nonneg (g * dil t) 0; have := column_nonneg (g * dil t) 1
  have := t.skew_pos
  rw [n, root]
  grw [column_dil_zero, column_dil_one, l]
  rw [div_inv_eq_mul, div_mul_cancel₀ _ (exp_ne_zero _), mul_inv_cancel_right₀ (exp_ne_zero _)]
  grw [log_two_add_le o ‹_›, log_two_add_le o ‹_›, sizeConst, column_le, column_le, log_two_add_size]; linarith

end RankTwoForms
