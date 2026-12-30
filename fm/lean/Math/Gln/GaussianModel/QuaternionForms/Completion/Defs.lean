import Gln.GaussianModel.QuaternionForms.GlobalCurve.TranslationsAndPeriods
import Gln.GaussianModel.QuaternionForms.Specialisation.Place.Main
import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.Defs

noncomputable section
namespace QuaternionForms.Translations
open GaussianFoundations.Laurent Set Function MeasureTheory
open GaussianFoundations (Flow)
variable {L : Type} [CField L] {Z : Flow} {α : Translations L Z}

variable (α) in
structure Place where
  z : Special L (Const L)
  const (q : Const L) : z q = q
  cocompact : Cocompact (α.periods z)

namespace Place
variable (o : α.Place) {σ τ : Z}

attribute [simp] const

def D : Subgroup Z := α.periods o.z

instance : Cocompact o.D := o.cocompact

theorem mem_D : σ ∈ o.D ↔ ∀ a, o.z (α σ a) = o.z a := .rfl
@[ext] theorem ext {o o' : α.Place} (h : ∀ a, o.z a = o'.z a) : o = o' := by cases o; cases o'; congr; exact Special.ext h

theorem const_mem (σ : Z) : ∀ c ∈ consts L, α σ c ∈ o.z.finite := fun _ h => (α.const σ h).symm ▸ o.z.finite.const_mem h

theorem periods_comp : τ ∈ α.periods (o.z.comp (α σ) (o.const_mem σ)) ↔ σ⁻¹ * τ * σ ∈ o.D :=
  ⟨fun m a => by simpa [mul_apply] using m (α σ⁻¹ a), fun m a => by simpa [mul_apply] using m (α σ a)⟩

instance instSMulCarrier : SMul Z α.Place where
  smul σ o := ⟨o.z.comp (α σ) (o.const_mem σ), by simp, by
    convert (Cocompact.closed (D := o.D)).preimage (f := (σ⁻¹ * · * σ)) (by fun_prop) using 1
    exact Set.ext fun _ => o.periods_comp,
    let ⟨τ, m, p⟩ := Cocompact.exists_pos (D := o.D); ⟨σ * τ * σ⁻¹, o.periods_comp.2 (by simpa [mul_assoc]), by simpa⟩⟩

@[simp] theorem smul_apply (a : L) : (σ • o).z a = o.z (α σ a) := Special.comp_apply (h := o.const_mem σ) ..
theorem mem_D_smul : τ ∈ (σ • o).D ↔ σ⁻¹ * τ * σ ∈ o.D := o.periods_comp

instance instMulActionCarrier : MulAction Z α.Place where
  one_smul _ := ext (by simp)
  mul_smul _ _ _ := ext (by simp [mul_apply])

def Transversal {I : Type} (o : I → α.Place) : Prop := ∀ o' : α.Place, ∃! i, ∃ σ : Z, σ • o i = o'

structure Germ where
  F : Type
  [field : VField F]
  [complete : VComplete F]
  ι : L →ₒ F
  dense (x : F) (s : ℝ) : ∃ a, s ≤ v (x - ι a)
  mem_consts {x : F} : x ∈ consts F ↔ ∃ a ∈ consts L, ι a = x
  finite {a : L} : 0 ≤ v (ι a) ↔ a ∈ o.z.finite
  value {a : L} : a ∈ o.z.finite → rks 0 (ι a - ι (o.z a)) = 0
  S : Scaling F o.D
  equivariant (σ : o.D) (a : L) : S σ (ι a) = ι (α σ a)

attribute [instance] Germ.field Germ.complete

structure Completion extends o.Germ where
  disc : Disc S
  generated : disc.Generated

end Place
end QuaternionForms.Translations
