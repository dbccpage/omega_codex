import Gln.GaussianModel.SteinbergRankThree.Shimura.WeilGroup.Defs

noncomputable section
namespace SteinbergRankThree.Weil
open GaussianFoundations GaussianFoundations.Motives

variable {Z : Flow} {F : Type} [Field F] [NumberField F] (W : Weil Z) (γ : GalQ)

def twist : Weil Z where
  gal := ⟨.mk' (fun z => γ⁻¹ * W.gal z * γ) (by simp [mul_assoc]), show Continuous fun z => γ⁻¹ * W.gal z * γ by fun_prop⟩
  surjective σ := (W.surjective (γ * σ * γ⁻¹)).imp fun z e => show γ⁻¹ * W.gal z * γ = σ by simp [e, mul_assoc]
  artin i := W.artin ((γ : Qbar →+* Qbar).comp i)
  mem_group := W.mem_group.trans (forall_congr' fun _ => γ.symm_apply_eq.symm)
  conj {_ _ _ i _ _} g h := by convert W.conj g h using 3; exact RingHom.ext fun _ => γ.apply_symm_apply _
  norm f h := W.norm f h

@[simp] theorem twist_gal (z) : (W.twist γ).gal z = γ⁻¹ * W.gal z * γ := rfl
@[simp] theorem twist_artin (i : F →+* Qbar) : (W.twist γ).artin i = W.artin ((γ : Qbar →+* Qbar).comp i) := rfl

end SteinbergRankThree.Weil
