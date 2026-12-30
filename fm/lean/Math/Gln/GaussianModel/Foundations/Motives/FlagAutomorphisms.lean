import Gln.GaussianModel.Foundations.Classes.Transport
import Gln.GaussianModel.Foundations.Slopes.Height
import Gln.GaussianModel.Foundations.Flag.Main

noncomputable section
namespace GaussianFoundations

abbrev Lin.SubspaceFlag (L : Lin) [Ranked L] := Flag (L.Sub Unit)

namespace Motives
open Lin.Map
variable {L : Lin} [World L]

variable (L) in
def Aut : Subgroup (L.Map Unit Unit)ˣ where
  carrier := {τ | Neutral.HasMap τ.1 ∧ Neutral.HasMap τ⁻¹.1}
  one_mem' := by simp
  mul_mem' h k := ⟨h.1.comp k.1, k.2.comp h.2⟩
  inv_mem' h := ⟨h.2, h.1⟩

namespace Aut
variable (τ : Aut L) (X Y : L.Sub Unit)

abbrev graph : L.Sub (Unit ⊕ Unit) := τ.1.1.graph

instance : MulAction (Aut L) (L.Sub Unit) where
  smul τ X := τ.1.1.image X
  one_smul _ := image_one ..
  mul_smul _ _ _ := image_comp ..

theorem smul_def : τ • X = τ.1.1.image X := rfl

@[simp] theorem smul_le_smul {X Y : L.Sub Unit} : τ • X ≤ τ • Y ↔ X ≤ Y :=
  ⟨fun h => by simpa using show τ⁻¹ • τ • X ≤ τ⁻¹ • τ • Y from image_mono _ h, image_mono _⟩

def iso : L.Sub Unit ≃o L.Sub Unit := ⟨MulAction.toPerm τ, smul_le_smul τ⟩

@[simp] theorem smul_inf : τ • (X ⊓ Y) = τ • X ⊓ τ • Y := (iso τ).map_inf X Y
@[simp] theorem smul_sup : τ • (X ⊔ Y) = τ • X ⊔ τ • Y := (iso τ).map_sup X Y
@[simp] theorem smul_top : τ • (⊤ : L.Sub Unit) = ⊤ := (iso τ).map_top
@[simp] theorem smul_bot : τ • (⊥ : L.Sub Unit) = ⊥ := (iso τ).map_bot

@[simp] theorem rk_smul : rk (τ • X) = rk X :=
  have h (τ : Aut L) (X : L.Sub Unit) : rk (τ • X) ≤ rk X := rk_image_le ..
  (h τ X).antisymm (by simpa using h τ⁻¹ (τ • X))

def toMap : Flag.Map (L.Sub Unit) (L.Sub Unit) := .ofRk (τ • ·) (iso τ).monotone (smul_top τ) (rk_smul τ)

instance : MulAction (Aut L) L.SubspaceFlag where
  smul τ y := y.map (toMap τ)
  one_smul y := Flag.ext fun t => one_smul (Aut L) (y t)
  mul_smul σ τ y := Flag.ext fun t => mul_smul σ τ (y t)

theorem smul_flag (y : L.SubspaceFlag) : τ • y = y.map (toMap τ) := rfl
@[simp] theorem smul_apply (y : L.SubspaceFlag) (t) : (τ • y) t = τ • y t := rfl

end Aut
end Motives
end GaussianFoundations
