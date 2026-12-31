import Mathlib.Analysis.Complex.Circle
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.GroupTheory.Commutator.Basic

set_option autoImplicit false

open Function

noncomputable section
namespace MainClauses.ArithmeticGeometry.Twist.Split

structure Cocycle (H : Type) [Group H] [TopologicalSpace H] where
  c : H → H → Circle
  cont : Continuous (uncurry c)
  left : ∀ x, c 1 x = 1
  right : ∀ x, c x 1 = 1
  cocycleIdentity : ∀ x y z, c x y * c (x * y) z = c y z * c x (y * z)

variable {H : Type} [Group H] [TopologicalSpace H] (c : Cocycle H)

def Ext (_ : Cocycle H) : Type := Circle × H

@[reducible] def top : TopologicalSpace (Ext c) := inferInstanceAs (TopologicalSpace (Circle × H))

@[reducible] def grp : Group (Ext c) :=
  letI : Mul (Ext c) := ⟨fun p q => (p.1 * q.1 * c.c p.2 q.2, p.2 * q.2)⟩
  letI : One (Ext c) := ⟨((1 : Circle), (1 : H))⟩
  letI : Inv (Ext c) := ⟨fun p => (p.1⁻¹ * (c.c p.2⁻¹ p.2)⁻¹, p.2⁻¹)⟩
  Group.ofLeftAxioms
    (fun p q r => Prod.ext (by
      change p.1 * q.1 * c.c p.2 q.2 * r.1 * c.c (p.2 * q.2) r.2 = p.1 * (q.1 * r.1 * c.c q.2 r.2) * c.c p.2 (q.2 * r.2)
      calc _ = p.1 * q.1 * r.1 * (c.c p.2 q.2 * c.c (p.2 * q.2) r.2) := by ac_rfl
        _ = _ := by rw [c.cocycleIdentity]; ac_rfl) (mul_assoc p.2 q.2 r.2))
    (fun p => Prod.ext (by
      change 1 * p.1 * c.c 1 p.2 = p.1
      rw [c.left, one_mul, mul_one]) (one_mul p.2))
    (fun p => Prod.ext (by
      change p.1⁻¹ * (c.c p.2⁻¹ p.2)⁻¹ * p.1 * c.c p.2⁻¹ p.2 = 1
      rw [mul_right_comm p.1⁻¹, inv_mul_cancel, one_mul, inv_mul_cancel]) (inv_mul_cancel p.2))

attribute [local instance] top grp

theorem topGroup [IsTopologicalGroup H] : IsTopologicalGroup (Ext c) where
  continuous_mul := by
    change Continuous fun p : (Circle × H) × (Circle × H) => ((p.1.1 * p.2.1 * uncurry c.c (p.1.2, p.2.2), p.1.2 * p.2.2) : Circle × H)
    have := c.cont
    fun_prop
  continuous_inv := by
    change Continuous fun p : Circle × H => ((p.1⁻¹ * (uncurry c.c (p.2⁻¹, p.2))⁻¹, p.2⁻¹) : Circle × H)
    have := c.cont
    fun_prop

def proj : Ext c →ₜ* H where
  toFun p := p.2
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_snd

def incl : Circle →ₜ* Ext c where
  toFun a := (a, 1)
  map_one' := rfl
  map_mul' a a' := Prod.ext (by
    change a * a' = a * a' * c.c 1 1
    rw [c.left, mul_one]) (one_mul (1 : H)).symm
  continuous_toFun := (Continuous.prodMk_left (X := Circle) (1 : H) :)

theorem central (p : Ext c) (h : p.2 = 1) : p ∈ Subgroup.center (Ext c) :=
  Subgroup.mem_center_iff.2 fun q => Prod.ext (by
    change q.1 * p.1 * c.c q.2 p.2 = p.1 * q.1 * c.c p.2 q.2
    rw [h, c.left, c.right, mul_comm q.1]) (by
    change q.2 * p.2 = p.2 * q.2
    rw [h, one_mul, mul_one])

theorem split (ξ : Ext c →ₜ* Circle) (h : ∀ z, ξ (incl c z) = z) :
    ∃ b : H → Circle, Continuous b ∧ ∀ x y, c.c x y * b (x * y) = b x * b y := by
  let s : H → Ext c := fun x => (1, x)
  refine ⟨fun x => ξ (s x), ξ.continuous_toFun.comp (Continuous.prodMk_right (Y := H) (1 : Circle) :), fun x y => ?_⟩
  have e : incl c (c.c x y) * s (x * y) = s x * s y := Prod.ext (by
    change c.c x y * 1 * c.c 1 (x * y) = 1 * 1 * c.c x y
    rw [c.left, mul_one, mul_one, mul_one, one_mul]) (one_mul (x * y))
  rw [← map_mul, ← e, map_mul, h]

theorem derived_bot {C G : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [T2Space C] [Group G] [TopologicalSpace G]
    [TotallyDisconnectedSpace G] (f : C →ₜ* G) (h : ∀ p, f p = 1 → p ∈ Subgroup.center C) (p : C)
    (hp : p ∈ ⁅Subgroup.connectedComponentOfOne C, Subgroup.connectedComponentOfOne C⁆.topologicalClosure) : p = 1 := by
  have e : ⁅Subgroup.connectedComponentOfOne C, Subgroup.connectedComponentOfOne C⁆ ≤ ⊥ := by
    refine Subgroup.commutator_le.2 fun x _ y hy => ?_
    have hy' : f y ∈ connectedComponent (f 1) := f.continuous_toFun.image_connectedComponent_subset 1 ⟨y, hy, rfl⟩
    rw [connectedComponent_eq_singleton, map_one] at hy'
    exact Subgroup.mem_bot.2 (commutatorElement_eq_one_iff_mul_comm.2 (Subgroup.mem_center_iff.1 (h y hy') x))
  exact Subgroup.mem_bot.1 (Subgroup.topologicalClosure_minimal _ e (by rw [Subgroup.coe_bot]; exact isClosed_singleton) hp)

def normal (c : H → H → Circle) (hc : Continuous (uncurry c)) (h : ∀ x y z, c x y * c (x * y) z = c y z * c x (y * z)) : Cocycle H where
  c x y := c x y / c 1 1
  cont := hc.div' continuous_const
  left x := by
    have := h 1 1 x
    rw [one_mul, one_mul] at this
    exact div_eq_one.2 (mul_right_cancel this).symm
  right x := by
    have := h x 1 1
    rw [mul_one, mul_one] at this
    exact div_eq_one.2 (mul_right_cancel this)
  cocycleIdentity x y z := by rw [div_mul_div_comm, div_mul_div_comm, h]

end MainClauses.ArithmeticGeometry.Twist.Split
