import Gln.GaussianModel.RankTwo.Square.FixedPointFunctions.Defs
import Gln.GaussianModel.RankTwo.Square.FixedPointFunctions.CoordinateCount

noncomputable section
namespace RankTwoForms
open GaussianFoundations Maass Lattices Planes AtPoint Filter Topology Real MeasureTheory
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} (Y : Coordinate W) (g : Anchor) (m : Member) {s w s' w' : Leg}

def Member.legRatioPosition : Posn := posn (m.leg 0).log - posn (m.leg 1).log

@[simp] theorem Member.legRatioPosition_fst : m.legRatioPosition.1 = log (m.scale 0 / m.scale 1) := by rw [scale, scale, ← exp_sub, log_exp]; rfl

theorem Member.problem_ofPoint : m.problem (.ofPoint g.g s w g.sheet) = .ofPoint (m.anchor g).g (m.leg 0 * s) (m.leg 1 * w) (m.anchor g).sheet := by
  rw [anchor_g, anchor_sheet, ← Problem.scale_ofPoint]; ext : 1 <;> simp [mul_assoc]

theorem Member.near_problem_of_position_eq (a : posn s.log = posn s'.log) (b : posn w.log = posn w'.log) :
    Near 0 (m.problem (.ofPoint g.g s w g.sheet)) (m.problem (.ofPoint g.g s' w' g.sheet)) := by
  rw [m.problem_ofPoint, m.problem_ofPoint]; exact .near_ofPoint_of_position_eq (by simp only [Leg.log_mul, map_add, a]) (by simp only [Leg.log_mul, map_add, b])

theorem Member.problem_prob :
    Near 0 (m.problem (.ofPoint g.g s w g.sheet)) (prob (m.anchor g) (posn (m.leg 0).log + posn s.log) (posn w.log - posn s.log - m.legRatioPosition)) :=
  m.problem_ofPoint g ▸ near_ofPoint _ (map_add ..) ((map_add ..).trans (show _ + posn w.log = _ by rw [legRatioPosition]; abel!))

theorem Member.problem_exp (t : Posn) : Near 0 (m.problem (.ofPoint g.g 1 (.exp t.lift) g.sheet)) (prob (m.anchor g) (posn (m.leg 0).log) (t - m.legRatioPosition)) := by
  simpa [-posn_apply] using m.problem_prob g (s := 1) (w := .exp t.lift)

namespace Planes.Rules
variable (Y : Rules W)

theorem fn_position (w : Leg) : Y.fn g m (posn w.log) = Y.member (.ofPoint g.g 1 w g.sheet) m := Y.val_eq (m.near_problem_of_position_eq g rfl (position_lift _))

theorem count_position (w : Leg) : Y.count g m (posn w.log) = Y.ex (m.problem (.ofPoint g.g 1 w g.sheet)) - Y.least (some g, m) :=
  congrArg (· - _) (Y.ex_eq (m.near_problem_of_position_eq g rfl (position_lift _)))

theorem fn_add_frob (w : Leg) (p : RayPrime) : Y.fn g m (posn w.log + p.frob) = Y.member (.ofPoint g.g 1 (p.leg * w) g.sheet) m := by
  rw [← fn_position, Leg.log_mul, map_add, add_comm]; rfl

end Planes.Rules

namespace Planes.Coordinate

theorem fn_eq (t) : Y.fn g m t = Y.val (prob (m.anchor g) (posn (m.leg 0).log) (t - m.legRatioPosition)) := Y.val_eq (m.problem_exp g t)

theorem count_eq (t) : Y.count g m t = count Y (m.anchor g) (t - m.legRatioPosition) := by
  rw [Rules.count, Y.ex_eq (m.problem_exp ..), ex_prob]
  refine congrArg (_ - sInf ·) (Set.Subset.antisymm ?_ ?_) <;> rintro _ ⟨x, rfl⟩
  · exact ⟨_, ((Y.ex_eq (m.problem_prob g)).trans (ex_prob ..)).symm⟩
  · exact ⟨⟨⟨1, 1, .exp (x + m.legRatioPosition).lift, 0⟩, rfl⟩, (Y.ex_eq (m.problem_exp g _)).trans (by rw [add_sub_cancel_right, ex_prob])⟩

theorem ex_ofPoint (s w) : Y.ex (m.problem (.ofPoint g.g s w g.sheet)) = Y.count g m (posn w.log - posn s.log) + Y.least (some g, m) := by
  rw [Rules.count, sub_add_cancel, Y.ex_eq (m.problem_exp ..), Y.ex_eq (m.problem_prob g), ex_prob, ex_prob Y _ (posn _)]

theorem count_nonneg (t) : 0 ≤ Y.count g m t := Y.count_eq g m t ▸ AtPoint.count_nonneg ..

theorem cost_member_value_pos (i) : 0 < Y.cost g m i := by
  have := Y.C_pos; have := m.pos i; have := log_pos (one_lt_two.trans_le (two_le_size (m.point g)))
  unfold Rules.cost; positivity

theorem ht_fn_le (t) : ht (Y.fn g m t) ≤ Y.cost g m 0 + Y.cost g m 1 * exp t.1 := by
  rw [Rules.fn, Rules.member, m.problem_ofPoint, mul_one]
  refine (Y.ht_le (Anchor.size_ofPoint _)).trans_eq ?_
  rw [m.flat_anchor, Leg.coe_mul, m.coe_leg, m.coe_leg, Leg.coe_exp, Posn.lift_fst]; unfold Rules.cost; ring

end Planes.Coordinate

namespace Square.HasMembers
variable [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] [H : Q.HasMembers Y]
include H

theorem tr_member (u s w : Leg) : Θ.tr (posn u.log) (Y.member (.ofPoint g.g s w g.sheet) m) = Y.member (.ofPoint g.g (u * s) (u * w) g.sheet) m := by
  refine (H.tr_val u rfl).trans (congrArg Y.val ?_)
  ext : 1 <;> simp [mul_left_comm u]

theorem member_eq (s w : Leg) : Y.member (.ofPoint g.g s w g.sheet) m = Θ.tr (posn s.log) (Y.fn g m (posn w.log - posn s.log)) := by
  rw [← map_sub, ← Leg.log_div, Y.fn_position, tr_member Y g m Q, mul_one, mul_div_cancel]

theorem tr_fn_eq {σ t} (a : posn s.log = σ) (b : posn w.log = σ + t) : Θ.tr σ (Y.fn g m t) = Y.member (.ofPoint g.g s w g.sheet) m := by
  rw [member_eq Y g m Q, a, b, add_sub_cancel_left]

theorem tr_fn (s t) : Θ.tr s (Y.fn g m t) = Y.member (.ofPoint g.g (.exp s.lift) (.exp (s + t).lift) g.sheet) m := tr_fn_eq Y g m Q (position_lift _) (position_lift _)

theorem mirror_fn_position (s : Leg) : mirror Θ (Y.fn g m) (posn s.log) = Y.member (.ofPoint g.g s 1 g.sheet) m := tr_fn_eq Y g m Q rfl (by simp [-posn_apply])

theorem scale_fn (a b : Leg) : scale Θ (posn a.log) (posn b.log) (Y.fn g m) = Y.fn ⟨g.g * dil (b / a), g.sheet + (b / a).cls⟩ (m * .ofLegs a b) := by
  refine funext fun t => (tr_fn_eq Y g m Q (w := b * .exp t.lift) rfl (by simp [-posn_apply, add_comm t])).trans (congrArg Y.val ?_)
  ext : 1 <;> simp [mul_assoc, ← dil_mul, mul_div_right_comm, Leg.cls, add_assoc]

theorem mirror_fn : mirror Θ (Y.fn g m) = Y.fn g.mirror m.mirror := by
  refine funext fun t => (tr_fn_eq Y g m Q (s := .exp t.lift) (w := 1) (position_lift _) (by simp [-posn_apply])).trans
    ((Y.val_eq (.mirrorOn _)).symm.trans (congrArg Y.val ?_))
  ext : 1 <;> simp [Anchor.mirror, mul_assoc, dil_mul_fricke, ← dil_inv, Leg.cls, add_comm]

theorem integral_drift : ∃ c > 0, ∀ (g : Anchor) (m : Member) (ε h ℓ : ℝ) (t : Posn), 0 < ε → 0 < h → h ≤ c * ε ^ 2 * m.scale 1 → 0 < ℓ → ℓ ≤ 1 →
    log (size (m.point g)) * exp (m.skew - |t.1|) ≤ (c * ℓ * ε ^ 2) ^ 2 →
    ∃ f : Posn → ℝ, Continuous f ∧ (∀ σ, Q.drift h (Y.fn g m) σ ≤ f σ) ∧ ∫ σ in boxAt t ℓ, f σ ≤ ℓ * ε := by
  obtain ⟨C, c, drift⟩ := H.drift_le
  obtain ⟨D, d, mean⟩ := H.integral_count
  refine ⟨(C ^ 2 * (1 + D))⁻¹, by positivity, fun g m ε h ℓ t e o thin l short far => ?_⟩
  have k := (H.uniformContinuous g m).2.continuous
  have := m.pos 1
  refine ⟨fun σ => (ε ^ 2 + C ^ 2 * (h / m.scale 1) + C ^ 2 * Y.count g m σ) / (2 * ε), by fun_prop, fun σ => (drift g m h σ o).trans ?_, ?_⟩
  · have := Y.count_nonneg g m σ
    have s := sq_sqrt (show 0 ≤ h / m.scale 1 + Y.count g m σ by positivity)
    rw [le_div_iff₀ (by positivity)]
    linear_combination sq_nonneg (C * √(h / m.scale 1 + Y.count g m σ) - ε) + C ^ 2 * s
  rw [integral_div, integral_add continuous_const.integrableOn_boxAt (k.integrableOn_boxAt.const_mul _), integral_boxAt_const l.le, integral_const_mul]
  grw [setIntegral_mono_set (s := boxAt t ℓ) k.integrableOn_boxAt (.of_forall (Y.count_nonneg g m)) (boxAt_mono (ξ := t) short).eventuallyLE,
    mean, far, thin, sqrt_sq (by positivity)]
  exact le_of_eq (by field)

end Square.HasMembers
end RankTwoForms
