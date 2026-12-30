import Gln.GaussianModel.RankTwo.Lattices.IdentityComponent

noncomputable section
namespace RankTwoForms
open Lattices Real

@[ext] structure Member where
  g : G
  leg : Fin 2 → Leg

namespace Member

@[simps] instance instMul : Mul Member := ⟨fun m u => ⟨m.g * u.g, fun i => m.leg i * u.leg i⟩⟩
@[simps] instance inst : One Member := ⟨⟨1, fun _ => 1⟩⟩
@[simps] instance instInv : Inv Member := ⟨fun m => ⟨m.g⁻¹, fun i => (m.leg i)⁻¹⟩⟩

instance instGroup : Group Member where
  mul_assoc _ _ _ := by ext : 1 <;> simp [mul_assoc, funext_iff]
  one_mul _ := by ext : 1 <;> simp [funext_iff]
  mul_one _ := by ext : 1 <;> simp [funext_iff]
  inv_mul_cancel m := by ext : 1 <;> simp [funext_iff]

instance instInhabited : Inhabited Member := ⟨1⟩
instance instTopologicalSpace : TopologicalSpace Member := .induced (fun m => (m.g, m.leg)) inferInstance

def scale (m : Member) (i : Fin 2) : ℝ := m.leg i
theorem pos (m : Member) (i) : 0 < m.scale i := Leg.pos _
@[simp] theorem coe_leg (m : Member) (i) : (m.leg i : ℝ) = m.scale i := rfl
@[simp] theorem mul_scale (m u : Member) (i) : (m * u).scale i = m.scale i * u.scale i := Leg.coe_mul ..
@[simp] theorem one_scale (i) : scale 1 i = 1 := Leg.coe_one
@[simp] theorem inv_scale (m : Member) (i) : m⁻¹.scale i = (m.scale i)⁻¹ := Leg.coe_inv _

@[simps] def ofLegs (a b : Leg) (g : G := 1) : Member := ⟨g, ![a, b]⟩

@[simps g] def of (a b : ℝ) (g : G := 1) : Member := ⟨g, ![.real a, .real b]⟩

@[simps] def translate : G →* Member where
  toFun g := ⟨g, fun _ => 1⟩
  map_one' := rfl
  map_mul' _ _ := by ext : 1 <;> simp [funext_iff]
@[simp] theorem translate_apply_scale (g i) : (translate g).scale i = 1 := Leg.coe_one

@[simps] def mirror : Member →* Member where
  toFun m := ⟨m.g, fun i => m.leg i.rev⟩
  map_one' := rfl
  map_mul' _ _ := rfl
@[simp] theorem mirror_apply_scale (m i) : (mirror m).scale i = m.scale i.rev := rfl

variable {a b : ℝ} {g : G} (m : Member)

@[simp] theorem of_zero (p : 0 < a) : (of a b g).scale 0 = a := exp_log p
@[simp] theorem of_one (p : 0 < b) : (of a b g).scale 1 = b := exp_log p
@[simp] theorem of_leg_zero : (of a b g).leg 0 = .real a := rfl
@[simp] theorem of_leg_one : (of a b g).leg 1 = .real b := rfl
@[simp] theorem ofLegs_zero (a b) : (ofLegs a b g).scale 0 = a := rfl
@[simp] theorem ofLegs_one (a b) : (ofLegs a b g).scale 1 = b := rfl
@[simp] theorem ofLegs_self : ofLegs (m.leg 0) (m.leg 1) m.g = m := by ext : 1 <;> simp [funext_iff]
@[simp] theorem mirror_mirror : m.mirror.mirror = m := by ext : 1 <;> simp [funext_iff]
@[simp] theorem mirror_ofLegs (a b) : (ofLegs a b g).mirror = ofLegs b a g := by ext : 1 <;> simp [funext_iff]
@[simp] theorem mirror_of : (of a b g).mirror = of b a g := mirror_ofLegs ..

def skew : ℝ := |log (m.scale 0 / m.scale 1)|

def size : ℝ := (m.scale 0 + m.scale 1) * (1 + m.skew)

def move : ℝ := Lattices.move m.g + (‖m.leg 0‖ + ‖m.leg 1‖)

theorem skew_nonneg : 0 ≤ m.skew := abs_nonneg _
theorem size_pos : 0 < m.size := mul_pos (add_pos (m.pos 0) (m.pos 1)) (by linarith [m.skew_nonneg])
theorem move_nonneg : 0 ≤ m.move := add_nonneg (Lattices.move_nonneg _) (by positivity)

end Member
end RankTwoForms
