import Gln.GaussianModel.QuaternionForms.Plane.Defs.GradedPlane
import Gln.GaussianModel.QuaternionForms.Rings.IndependentCopies

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
variable {E : Type} [VField E] {T κ X : Type*} {g : 𝔖}

theorem HasVal.copy {e : Set T → E} {h : T → ℝ} {a : E} (k : HasVal e h a) (g : 𝔖) : HasVal (fun V => g • e V) h (g • a) where
  unit := isUnit_copy_iff.2 k.unit
  commute V := by simp only [Commute, SemiconjBy, ← smul_mul', (k.commute V).eq]
  le l := by simpa only [← smul_mul', v_smul] using k.le l
  inv l := by simpa only [← smul_inverse, ← smul_mul', v_smul] using k.inv l

theorem HasVSum.copy {f : κ → E} {a : E} (h : HasVSum f a) (g : 𝔖) : HasVSum (fun n => g • f n) (g • a) := by
  simpa only [HasVSum, ← Finset.smul_sum, ← smul_sub, v_smul] using h

section
variable [HasScalars E] {m : κ → X → Spot E} {D : Set X} {a : X → E}

theorem Expands.copy {c : κ → E} (h : Expands m D c a) (g : 𝔖) : Expands m D (fun n => g • c n) fun x => g • a x :=
  ⟨by simpa using h.bounded, fun x d => by simpa only [smul_comm g] using (h.sum x d).copy g⟩

theorem IsSeries.copy (h : IsSeries m D a) (g : 𝔖) : IsSeries m D fun x => g • a x := let ⟨_, h⟩ := h; ⟨_, h.copy g⟩

namespace GradedLine
variable {G : GradedLine E}

instance : SMul 𝔖 (GradedLine E) where
  smul g G := {
    unit := g • G.unit
    weight := g • G.weight
    unit_mem n i j := CField.smul_const g (G.unit_mem n i j)
    unit_eq_zero_of_le h := by simp [G.unit_eq_zero_of_le h]
    unit_mul h := by simp only [Pi.smul_apply, ← smul_mul', G.unit_mul h]; split_ifs <;> simp
    unit_zero := by simp [G.unit_zero]
    unit_succ n i j := by simp only [Pi.smul_apply, G.unit_succ n i j, Finset.smul_sum]
    weight_zero := by simp [G.weight_zero]
    weight_add := by simp [G.weight_add]
    weight_unit t n i j := by simp only [Pi.smul_apply, ← smul_mul', G.weight_unit, smul_comm g]
    le_v_weight t n i := by simpa only [Pi.smul_apply, ← smul_mul', v_smul] using G.le_v_weight t n i
    lies_weight := (G.lies_weight.image g).mono (subset_univ _) }

instance : MulAction 𝔖 (GradedLine E) where
  one_smul _ := GradedLine.ext (one_smul ..) (one_smul ..)
  mul_smul _ _ _ := GradedLine.ext (mul_smul ..) (mul_smul ..)

instance : Nominal (GradedLine E) := ⟨fun G => (lies_pair (Nominal.lies G.unit) G.lies_weight).of fun _ e =>
  GradedLine.ext (congrArg Prod.fst e) (congrArg Prod.snd e)⟩

@[simp] theorem smul_unit (n i j) : (g • G).unit n i j = g • G.unit n i j := rfl
@[simp] theorem smul_weight (t) : (g • G).weight t = g • G.weight t := rfl
@[simp] theorem smul_power (n x) : (g • G).power n x = g • G.power n x := by simp [power, Finset.smul_sum, smul_comm g]
@[simp] theorem smul_fibre (t) (a : E) : (g • G).fibre t (g • a) = g • G.fibre t a := by simp [fibre]

end GradedLine
end

namespace Plane
variable [HasLimits E] {P : Plane E}

instance : SMul 𝔖 (Plane E) where
  smul g P := {
    line := g • P.line
    pos := g • P.pos
    lies_pos := (P.lies_pos.image g).mono (subset_univ _)
    law_pos := P.law_pos
    integral x V := by simpa using P.integral x V
    commute_power x V n := by simpa [Commute, SemiconjBy] using congrArg (g • ·) (P.commute_power x V n).eq
    angle h l α β a d := by
      have a : g • (P.line.unit, P.line.weight, P.pos) ⫫ h • g • (P.line.unit, P.line.weight, P.pos) := a
      have := (P.angle (g⁻¹ * h * g) l α β (by simpa only [mul_smul, inv_smul_smul] using a.smul g⁻¹) d).copy g
      simpa only [← Label.smul_apply, Label.smul_pair, mul_smul, smul_inv_smul, Pi.smul_apply] using this
    harmonic := by
      obtain ⟨L, a, b, c, d⟩ := P.harmonic
      have k {a : E} : a ∈ range (HasLimits.chain.incl L) → g • a ∈ range (HasLimits.chain.incl L) := fun ⟨b, e⟩ => ⟨g • b, by simp [e]⟩
      refine ⟨L, fun n i j => k (a n i j), fun t => k (b t), fun x V => k (c x V), fun f => ?_⟩
      obtain ⟨U, s, h⟩ := d f
      exact ⟨_, s.copy g, fun x => ⟨k (h x).1, by simpa using (h x).2.copy g⟩⟩ }

instance : MulAction 𝔖 (Plane E) where
  one_smul _ := Plane.ext (one_smul ..) (one_smul ..)
  mul_smul _ _ _ := Plane.ext (mul_smul ..) (mul_smul ..)

instance : Nominal (Plane E) := ⟨fun P => (lies_pair (Nominal.lies P.line) P.lies_pos).of fun _ e =>
  Plane.ext (congrArg Prod.fst e) (congrArg Prod.snd e)⟩

@[simp] theorem smul_line : (g • P).line = g • P.line := rfl
@[simp] theorem smul_pos (x) : (g • P).pos x = g • P.pos x := rfl

end Plane
end QuaternionForms
