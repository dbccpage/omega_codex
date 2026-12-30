import Gln.GaussianModel.MaassForms.Classes.FixedCorrespondences
import Gln.GaussianModel.MaassForms.Curve.Sections

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

variable {Ω : Lin} [Tensor Ω] {C C' : AnyCurve Ω} {ι κ μ : Type} {E F : SubField Ω}

@[ext] structure Axis (C : AnyCurve Ω) where
  base : C.P
  pt : C.P

variable (Ω) in
abbrev AnyAxis := Σ C : AnyCurve Ω, Axis C

namespace Axis
variable (x : Axis C)

abbrev any : AnyAxis Ω := ⟨C, x⟩

def frames (E : SubField Ω) : Set (Frame Ω C.G C.P) := {T ∈ C.out.frames | T.Over E x.base}

def adjoin (E : SubField Ω) : SubField Ω := E ⊔ ⨆ T ∈ x.frames E, ⨆ ψ : Profile C.G, .single (T.K (ψ.about x.pt))

structure Defined (E : SubField Ω) : Prop where
  rich : E.Rich
  wide (w : ℝ) : ∃ T ∈ C.out.frames, w ≤ T.width ∧ T.Over E x.base

variable {x} in
@[simps] def Defined.ground (h : x.Defined E) : C.out.Ground := ⟨E, x.base, h.rich, h.wide⟩

structure Generic (E : SubField Ω) : Prop extends x.Defined E where
  generic : toDefined.ground.Generic x.pt

theorem le_adjoin (E) : E ≤ x.adjoin E := le_sup_left

@[gcongr] theorem frames_mono (l : E ≤ F) : x.frames E ⊆ x.frames F := fun _ m => ⟨m.1, fun ψ => l (m.2 ψ)⟩

@[gcongr] theorem adjoin_mono (l : E ≤ F) : x.adjoin E ≤ x.adjoin F := sup_le_sup l (biSup_mono fun _ m => x.frames_mono l m)

variable {x}

theorem Defined.mono (h : x.Defined E) (l : E ≤ F) (r : F.Rich) : x.Defined F := ⟨r, (h.ground.enlarge F l r).wide⟩

def Generic.var (h : x.Generic E) : C.out.Var := ⟨h.ground, x.pt, h.generic⟩

@[simp] theorem Generic.var_const (h : x.Generic E) : h.var.const = E := rfl
@[simp] theorem Generic.var_base (h : x.Generic E) : h.var.base = x.base := rfl
@[simp] theorem Generic.var_pt (h : x.Generic E) : h.var.pt = x.pt := rfl
@[simp] theorem Generic.var_frames (h : x.Generic E) : h.var.frames = x.frames E := rfl
@[simp] theorem Generic.var_field (h : x.Generic E) : h.var.field = x.adjoin E := rfl

theorem generic_of_var (v : C.out.Var) : (⟨v.base, v.pt⟩ : Axis C).Generic v.const := ⟨⟨v.rich, v.wide⟩, v.generic⟩

end Axis

variable (Ω ι) in
@[ext] structure Product where
  const : SubField Ω
  axis : ι → AnyAxis Ω
  rich : const.Rich
  defined (i) : (axis i).2.Defined const
  generic (i) : (axis i).2.Generic (const ⊔ ⨆ j ∈ ({i}ᶜ : Set ι), (axis j).2.adjoin const)

namespace Product
variable (V : Product Ω ι)

abbrev curve (i : ι) : AnyCurve Ω := (V.axis i).1

abbrev pt (i : ι) : (V.curve i).P := (V.axis i).2.pt

def fieldOn (S : Set ι) : SubField Ω := V.const ⊔ ⨆ j ∈ S, (V.axis j).2.adjoin V.const

def field : SubField Ω := V.fieldOn .univ

def var (i : ι) : (V.curve i).out.Var := Axis.Generic.var (E := V.fieldOn {i}ᶜ) (V.generic i)

abbrev frames (i : ι) := (V.axis i).2.frames V.const

abbrev ht [Complete Ω] (i : ι) [Finite κ] (A : Ω.Sub κ) : ℝ := (V.var i).ht A

def FiniteHeight₂ [Complete Ω] : Class Ω := V.field.toClass ⊓ ⨅ i, (V.var i).Subbundle₃

@[simp] theorem var_const (i) : (V.var i).const = V.fieldOn {i}ᶜ := rfl
@[simp] theorem var_pt (i) : (V.var i).pt = V.pt i := rfl
@[simp] theorem var_base (i) : (V.var i).base = (V.axis i).2.base := rfl
@[simp] theorem fieldOn_empty : V.fieldOn ∅ = V.const := by simp [fieldOn]
@[simp] theorem fieldOn_univ : V.fieldOn .univ = V.field := rfl
theorem const_le_fieldOn (S) : V.const ≤ V.fieldOn S := le_sup_left
theorem const_le : V.const ≤ V.field := le_sup_left
@[gcongr] theorem fieldOn_mono {S T : Set ι} (h : S ⊆ T) : V.fieldOn S ≤ V.fieldOn T := sup_le_sup_left (biSup_mono h) _
theorem fieldOn_le (S) : V.fieldOn S ≤ V.field := V.fieldOn_mono (Set.subset_univ _)
theorem fieldOn_singleton (i) : V.fieldOn {i} = (V.axis i).2.adjoin V.const := by simp [fieldOn, Axis.le_adjoin]
theorem fieldOn_union (S T : Set ι) : V.fieldOn (S ∪ T) = V.fieldOn S ⊔ V.fieldOn T := by rw [fieldOn, iSup_union, sup_sup_distrib_left]; rfl
theorem frames_subset (i) : V.frames i ⊆ (V.var i).frames := Axis.frames_mono _ (V.const_le_fieldOn _)

theorem finiteHeight_iff₂ [Complete Ω] [Finite κ] {A : Ω.Sub κ} : V.FiniteHeight₂ A ↔ V.field A ∧ ∀ i, (V.var i).Subbundle₃ A := and_congr_right fun _ => Class.iInf_apply

end Product

@[ext] structure Surface (C C' : AnyCurve Ω) where
  const : SubField Ω
  x : Axis C
  y : Axis C'
  defined_x : x.Defined const
  defined_y : y.Defined const
  generic_x : x.Generic (y.adjoin const)
  generic_y : y.Generic (x.adjoin const)

namespace Surface
variable (S : Surface C C')

@[simps] def swap : Surface C' C := ⟨S.const, S.y, S.x, S.defined_y, S.defined_x, S.generic_y, S.generic_x⟩

def left : C.out.Var := S.generic_x.var

def right : C'.out.Var := S.generic_y.var

def field : SubField Ω := S.x.adjoin S.const ⊔ S.y.adjoin S.const

def FiniteHeightOnBothFactors [Complete Ω] : Class Ω := S.left.Subbundle₃ ⊓ S.right.Subbundle₃

@[simps] def toProduct : Product Ω (Fin 2) where
  const := S.const
  axis := ![S.x.any, S.y.any]
  rich := S.defined_x.rich
  defined := Fin.forall_fin_two.2 ⟨S.defined_x, S.defined_y⟩
  generic := Fin.forall_fin_two.2 ⟨by
    rw [show ({0}ᶜ : Set (Fin 2)) = {1} by ext i; fin_cases i <;> simp, iSup_singleton, sup_of_le_right (Axis.le_adjoin ..)]; exact S.generic_x, by
    rw [show ({1}ᶜ : Set (Fin 2)) = {0} by ext i; fin_cases i <;> simp, iSup_singleton, sup_of_le_right (Axis.le_adjoin ..)]; exact S.generic_y⟩

@[simp] theorem swap_swap : S.swap.swap = S := rfl
@[simp] theorem swap_left : S.swap.left = S.right := rfl
@[simp] theorem swap_right : S.swap.right = S.left := rfl
@[simp] theorem swap_field : S.swap.field = S.field := sup_comm ..
theorem const_le : S.const ≤ S.field := le_sup_of_le_left (Axis.le_adjoin ..)

structure In (V : Product Ω ι) (i j : ι) (R : Set ι := ∅) : Prop where
  const : S.const = V.fieldOn R
  left : V.axis i = S.x.any
  right : V.axis j = S.y.any

end Surface
end Maass
