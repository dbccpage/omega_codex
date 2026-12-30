import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.OperatorField

noncomputable section

namespace SteinbergForms.Cover

open GaussianFoundations GaussianFoundations.Laurent

class MeanField (R : Type) extends Norm R, Ring R, MulSemiringAction Laurent.Sym R where
  norm_zero' : ‖(0 : R)‖ = 0
  norm_pos {x : R} : x ≠ 0 → 0 < ‖x‖
  norm_unit_mul {u : R} (x : R) : IsUnit u → ‖u * x‖ = ‖x‖
  norm_smul (g : Laurent.Sym) (x : R) : ‖g • x‖ = ‖x‖
  norm_one' : ‖(1 : R)‖ = 1
  norm_le_one (x : R) : ‖x‖ ≤ 1
  sylvester (x y : R) : ‖x‖ + ‖y‖ ≤ 1 + ‖x * y‖
  lies (x : R) : Lies Set.univ x
  commute {x y : R} : x ⫫ y → Commute x y

variable {R : Type} [MeanField R] {α β α' β' : Type*} [MulAction Laurent.Sym α] [MulAction Laurent.Sym β] [MulAction Laurent.Sym α']
  [MulAction Laurent.Sym β'] {x y : R} {z : α}

instance (priority := 80) instNominal_gaussianModel_1 : Nominal R := ⟨MeanField.lies⟩

instance (priority := 80) instNontrivial_gaussianModel_1 : Nontrivial R :=
  ⟨1, 0, fun h => by simpa [MeanField.norm_one', MeanField.norm_zero'] using congrArg norm h⟩

scoped instance (priority := 80) instInv_gaussianModel : Inv R := ⟨Ring.inverse⟩

theorem inv_mul (h : IsUnit x) : x⁻¹ * x = 1 := Ring.inverse_mul_cancel _ h
theorem mul_inv (h : IsUnit x) : x * x⁻¹ = 1 := Ring.mul_inverse_cancel _ h
theorem inv_mul_left (h : IsUnit x) : x⁻¹ * (x * y) = y := Ring.inverse_mul_cancel_left _ _ h
theorem mul_inv_left (h : IsUnit x) : x * (x⁻¹ * y) = y := Ring.mul_inverse_cancel_left _ _ h
theorem isUnit_inv (h : IsUnit x) : IsUnit x⁻¹ := isUnit_ringInverse.2 h

theorem map_inv_of (u : R →+* R) (h : IsUnit x) : u x⁻¹ = (u x)⁻¹ :=
  (h.map u).mul_left_cancel (by rw [← map_mul, mul_inv h, mul_inv (h.map u), map_one])

theorem perm_inv (g : Laurent.Sym) (x : R) : g • x⁻¹ = (g • x)⁻¹ := by
  by_cases h : IsUnit x
  · exact map_inv_of (MulSemiringAction.toRingHom _ _ g) h
  · have k : ¬ IsUnit (g • x) := fun k => h (by simpa using k.map (MulSemiringAction.toRingHom _ R g⁻¹))
    change g • Ring.inverse x = Ring.inverse _
    rw [Ring.inverse_non_unit _ h, Ring.inverse_non_unit _ k, smul_zero]

theorem norm_unit (h : IsUnit x) : ‖x‖ = 1 := by simpa [MeanField.norm_one'] using MeanField.norm_unit_mul 1 h

theorem ne_zero_of_norm (h : 0 < ‖x‖) : x ≠ 0 := by rintro rfl; simp [MeanField.norm_zero'] at h

theorem apart_mul {M : Type*} [Monoid M] [MulDistribMulAction Laurent.Sym M] {x y : M} (h : x ⫫ z) (k : y ⫫ z) : x * y ⫫ z :=
  h.of₂ k fun g a b => by rw [smul_mul', a, b]

theorem apart_one {M : Type*} [Monoid M] [MulDistribMulAction Laurent.Sym M] [Nominal α] : (1 : M) ⫫ z := .of_fixed smul_one

theorem apart_mul' (h : x ⫫ z) (k : y ⫫ z) : x * y ⫫ z := apart_mul h k

theorem apart_one' [Nominal α] : (1 : R) ⫫ z := .of_fixed smul_one

theorem apart_inv (h : x ⫫ z) : x⁻¹ ⫫ z := h.of fun g e => by rw [perm_inv, e]

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible first
  | exact apart_one | exact apart_one' | apply apart_mul' | apply apart_mul | apply apart_inv)

theorem comm (x y : R) (h : x ⫫ y := by apart) : x * y = y * x := MeanField.commute h

theorem left_comm (x y : R) {w : R} (h : x ⫫ y := by apart) : x * (y * w) = y * (x * w) := (MeanField.commute h).left_comm w

theorem apart_of_conj {π : Laurent.Sym} {f : α → α'} {f' : β → β'} (h : ∀ (g : Laurent.Sym) a, f (g • a) = (π * g * π⁻¹) • f a)
    (h' : ∀ (g : Laurent.Sym) a, f' (g • a) = (π * g * π⁻¹) • f' a) {a b} (k : a ⫫ b) : f a ⫫ f' b := by
  refine (((k.smul π).of fun g e => ?_).symm.of fun g e => ?_).symm
  · simpa [mul_smul, e] using (h (π⁻¹ * g * π) a).symm
  · simpa [mul_smul, e] using (h' (π⁻¹ * g * π) b).symm

end SteinbergForms.Cover
