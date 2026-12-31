import Gln.GaussianModel.MaassForms.Curve.Group
import Gln.GaussianModel.MaassForms.Adelic.AdeleRing

noncomputable section
namespace Maass.Line
open Adelic MeasureTheory Filter Topology Matrix
variable (ℓ : ℕ) [Fact ℓ.Prime]

abbrev Plane := Fin 2 → 𝔸 ℓ

instance : MeasureSpace (Af ℓ) := ⟨Measure.addHaarMeasure ⟨⟨Zhat ℓ, isCompact_Zhat⟩, 0, isOpen_Zhat.interior_eq.ge (zero_mem (Zhat ℓ))⟩⟩
instance : (volume : Measure (Af ℓ)).IsAddHaarMeasure := Measure.isAddHaarMeasure_addHaarMeasure _
instance : (volume : Measure (𝔸 ℓ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
instance : (volume : Measure (Plane ℓ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _

instance : MeasureSpace (Multiplicative (Plane ℓ)) := inferInstanceAs (MeasureSpace (Plane ℓ))

def Shift : HaarGroup where
  carrier := Multiplicative (Plane ℓ)
  locallyCompact := inferInstanceAs (LocallyCompactSpace (Plane ℓ))
  secondCountable := inferInstanceAs (SecondCountableTopology (Plane ℓ))
  t2 := inferInstanceAs (T2Space (Plane ℓ))
  borel := inferInstanceAs (BorelSpace (Plane ℓ))
  haar :=
    { lt_top_of_isCompact := (inferInstance : IsFiniteMeasureOnCompacts (volume : Measure (Plane ℓ))).1
      map_mul_left_eq_self := map_add_left_eq_self (volume : Measure (Plane ℓ))
      open_pos := (inferInstance : (volume : Measure (Plane ℓ)).IsOpenPosMeasure).1 }
  right := ⟨map_add_right_eq_self (volume : Measure (Plane ℓ))⟩

instance : MulAction (Shift ℓ) (Plane ℓ) := Monoid.toMulAction (Shift ℓ)
instance : IsMulCommutative (Shift ℓ) := ⟨⟨add_comm (G := Plane ℓ)⟩⟩

abbrev Div := Divisor (Shift ℓ) (Plane ℓ)

def disc (r : ℤ) : AddSubgroup (Fin 2 → ℚ) where
  carrier := {a | ∀ i, ‖(a i : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ r}
  zero_mem' _ := by simp; positivity
  add_mem' a b i := by rw [Pi.add_apply, Rat.cast_add]; exact (Padic.nonarchimedean _ _).trans (max_le (a i) (b i))
  neg_mem' a i := by rw [Pi.neg_apply, Rat.cast_neg, norm_neg]; exact a i

def integral : AddSubgroup (Plane ℓ) := .pi .univ fun _ => .prod ⊤ (box ℓ 1)

def square : Set (Plane ℓ) := .pi .univ fun _ => Set.Ico 0 1 ×ˢ Zhat ℓ

def addr : (Fin 2 → ℚ) →+ Plane ℓ := (algebraMap ℚ (𝔸 ℓ)).toAddMonoidHom.compLeft _

def realAddr : (Fin 2 → ℝ) →+ Plane ℓ := (AddMonoidHom.inl ℝ (Af ℓ)).compLeft _

variable {ℓ}
theorem mem_disc {r a} : a ∈ disc ℓ r ↔ ∀ i, ‖(a i : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ r := .rfl
@[simp] theorem addr_apply (a i) : addr ℓ a i = algebraMap ℚ _ (a i) := rfl
@[simp] theorem realAddr_apply (a i) : realAddr ℓ a i = (a i, 0) := rfl

def shift : Plane ℓ ≃ₜ Shift ℓ := .refl _
@[simp] theorem shift_smul (v u : Plane ℓ) : shift v • u = v + u := rfl
@[simp] theorem shift_zero : shift (0 : Plane ℓ) = 1 := rfl
@[simp] theorem shift_mul (v u : Plane ℓ) : shift v * shift u = shift (v + u) := rfl
@[simp] theorem shift_inv (u : Plane ℓ) : (shift u)⁻¹ = shift (-u) := rfl

instance : DistribMulAction (Matrix (Fin 2) (Fin 2) (𝔸 ℓ)) (Plane ℓ) := Module.toDistribMulAction
instance : DistribMulAction (GL (Fin 2) (𝔸 ℓ)) (Plane ℓ) := Units.instDistribMulAction
instance : MulAction (GL (Fin 2) (𝔸 ℓ)) (Plane ℓ) := DistribMulAction.toMulAction
instance : DistribSMul (GL (Fin 2) (𝔸 ℓ)) (Plane ℓ) := DistribMulAction.toDistribSMul
instance : SMulZeroClass (GL (Fin 2) (𝔸 ℓ)) (Plane ℓ) := DistribSMul.toSMulZeroClass
instance : SMul (GL (Fin 2) (𝔸 ℓ)) (Plane ℓ) := SMulZeroClass.toSMul
instance : ContinuousSMul (GL (Fin 2) (𝔸 ℓ)) (Plane ℓ) := ⟨(Units.continuous_val.comp continuous_fst).matrix_mulVec continuous_snd⟩
instance : ContinuousConstSMul (GL (Fin 2) (𝔸 ℓ)) (Plane ℓ) := ContinuousSMul.continuousConstSMul
instance : NoncompactSpace (Plane ℓ) := (Homeomorph.finTwoArrow (X := 𝔸 ℓ)).symm.isClosedEmbedding.noncompactSpace

theorem matrix_smul (g : GL (Fin 2) (𝔸 ℓ)) (u : Plane ℓ) : g • u = g.1 *ᵥ u := rfl

def modulus : GL (Fin 2) (𝔸 ℓ) →* ℝ := NNReal.toRealHom.toMonoidHom.comp (distribHaarChar (Plane ℓ))

theorem far_plane : far (Shift ℓ) (Plane ℓ) = cocompact _ := far_self (G := Shift ℓ)

instance : Points (Shift ℓ) (Plane ℓ) where
  free := .of_forall fun g x h => (add_eq_right (a := shift.symm g)).1 h
  nonempty := ⟨0⟩
  unbounded x := by rw [far_plane]; exact .of_forall fun y => ⟨shift (y - x), sub_add_cancel y x⟩

def divisor (f : Plane ℓ → ℝ) (n : ∀ u, 0 ≤ f u) (c : Continuous f) (s : HasCompactSupport f) : Div ℓ := Divisor.ofFun (G := Shift ℓ) f n c s
@[simp] theorem coe_divisor (f : Plane ℓ → ℝ) (n c s) : ⇑(divisor f n c s) = f := rfl
@[fun_prop] theorem continuous_div (E : Div ℓ) : Continuous E := Divisor.continuous (G := Shift ℓ) E
theorem hasCompactSupport_div (E : Div ℓ) : HasCompactSupport E := Divisor.hasCompactSupport (G := Shift ℓ) E

def pull (g : GL (Fin 2) (𝔸 ℓ)) (E : Div ℓ) : Div ℓ :=
  divisor (fun u => E (g • u)) (by simp) (by fun_prop) ((hasCompactSupport_div E).comp_homeomorph (.smul g))
@[simp] theorem pull_apply (g) (E : Div ℓ) (u) : pull g E u = E (g • u) := rfl

def pullProfile (g : GL (Fin 2) (𝔸 ℓ)) (α : Profile (Shift ℓ)) : Profile (Shift ℓ) := pull g α
@[simp] theorem pullProfile_apply (g) (α : Profile (Shift ℓ)) (u) : pullProfile g α (shift u) = α (shift (g • u)) := rfl

@[simp] theorem about_apply (α : Profile (Shift ℓ)) (u v : Plane ℓ) : α.about u v = α (shift (v - u)) := by
  have (g : Shift ℓ) : g • u = v ↔ g = shift (v - u) := (eq_sub_iff_add_eq (a := shift.symm g)).symm
  simp only [Divisor.about_apply, this, finsum_cond_eq_left]

variable (ℓ) in
structure Quadratic (E : Type) [NormedField E] where
  z : E
  tr : ℤ
  nm : ℤ
  root : z ^ 2 = tr * z - nm
  norm_eq (a b : ℚ) : ‖(a : E) - z * b‖ = max ‖(a : ℚ_[ℓ])‖ ‖(b : ℚ_[ℓ])‖

namespace Quadratic
variable {E : Type} [NormedField E] (F : Quadratic ℓ E)

def pos [CharZero E] : (Fin 2 → ℚ) →+ E := .mk' (fun a => a 0 - F.z * a 1) fun a b => by simp; ring
theorem pos_apply [CharZero E] (a) : F.pos a = a 0 - F.z * a 1 := rfl

def matrix (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R := !![0, F.nm; -1, F.tr]

def ideles : Subgroup (GL (Fin 2) (𝔸 ℓ)) where
  carrier := {t | Commute t.1 (F.matrix _)}
  one_mem' := .one_left _
  mul_mem' := .mul_left
  inv_mem' := Commute.units_inv_left
end Quadratic

end Maass.Line
