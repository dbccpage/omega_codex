import Gln.GaussianModel.MaassForms.Lamination.Tree.Basic
noncomputable section
namespace Maass.Lamination
open Adelic

structure InvariantVertexPoints (ℓ : ℕ) [Fact ℓ.Prime] where
  set : Set ℂ_[ℓ]
  nonempty : set.Nonempty
  smul_mem (γ : RationalGLUnitDet ℓ) {z} : z ∈ set → γ • z ∈ set
  vertex {z} : z ∈ set → ∃ n : ℤ, im z = ℓ ^ n

namespace InvariantVertexPoints
variable {ℓ : ℕ} [Fact ℓ.Prime] (Z : InvariantVertexPoints ℓ)

instance : CoeSort (InvariantVertexPoints ℓ) Type := ⟨fun Z => Z.set⟩

instance action : MulAction (RationalGLUnitDet ℓ) Z where
  smul γ z := ⟨γ • z.1, Z.smul_mem γ z.2⟩
  one_smul z := Subtype.ext (one_smul _ z.1)
  mul_smul γ δ z := Subtype.ext (mul_smul γ δ z.1)

instance actionSMul : SMul (RationalGLUnitDet ℓ) Z := Z.action.toSMul

variable {Z}

@[simp] theorem coe_smul (γ : RationalGLUnitDet ℓ) (z : Z) : (γ • z).1 = γ • z.1 := rfl

@[simp] theorem mem_𝔥 (z : Z) : z.1 ∈ 𝔥 ℓ := by
  obtain ⟨n, e⟩ := Z.vertex z.2
  exact (zpow_pos (Nat.cast_pos.2 (Fact.out : ℓ.Prime).pos) n).trans_eq e.symm

variable (Z)

def setoid : Setoid (G ℓ × Z) where
  r a b := ∃ γ, b.1 = a.1 * rat γ ∧ a.2 = γ • b.2
  iseqv := ⟨fun _ => ⟨1, by simp⟩, fun ⟨γ, a, b⟩ => ⟨γ⁻¹, by simp [a, b]⟩, fun ⟨γ, a, b⟩ ⟨δ, c, d⟩ => ⟨γ * δ, by simp [a, b, c, d, mul_assoc, mul_smul]⟩⟩

def Pt : Type := Quotient Z.setoid

instance : MulAction (G ℓ) Z.Pt where
  smul u := Quotient.map (fun a => (u * a.1, a.2)) fun _ _ ⟨γ, a, b⟩ => ⟨γ, by simp [a, mul_assoc], b⟩
  one_smul := Quotient.ind fun a => congrArg (Quotient.mk _) (by simp)
  mul_smul u v := Quotient.ind fun a => congrArg (Quotient.mk _) (by simp [mul_assoc])

end InvariantVertexPoints

variable {ℓ : ℕ} [Fact ℓ.Prime] {Z : InvariantVertexPoints ℓ} {g g' : G ℓ} {z z' : Z}

def pt (g : G ℓ) (z : Z) : Z.Pt := Quotient.mk _ (g, z)

theorem pt_eq_pt : pt g z = pt g' z' ↔ ∃ γ, g' = g * rat γ ∧ z = γ • z' := Quotient.eq
theorem pt_mul (γ : RationalGLUnitDet ℓ) : pt (g * rat γ) z = pt g (γ • z) := (pt_eq_pt.2 ⟨γ, rfl, rfl⟩).symm
@[simp] theorem smul_pt (u : G ℓ) : u • pt g z = pt (u * g) z := rfl
theorem exists_pt (x : Z.Pt) : ∃ g z, pt g z = x := Quotient.inductionOn x fun a => ⟨a.1, a.2, rfl⟩

end Maass.Lamination
