import Gln.GaussianModel.Ramanujan.Stability.Defs

namespace RamanujanBound
open CategoryTheory Limits ZeroObject
open scoped ENNReal

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {D' : Type*} [Category D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']

variable (D) in
class Sized where
  esize : D → ℝ≥0∞
  esize_le_add {A B C : D} : IsExt A B C → esize B ≤ esize A + esize C
  esize_shift (A : D) (n : ℤ) : esize (A⟦n⟧) = esize A
  esize_eq_zero {A : D} : esize A = 0 ↔ IsZero A

export Sized (esize esize_le_add esize_shift esize_eq_zero)
attribute [simp] esize_shift

theorem isTri_map_iff (F : D ⥤ D') [F.CommShift ℤ] [F.IsTriangulated] [F.Full] [F.Faithful] {A B C : D} {f : A ⟶ B} {g : B ⟶ C} :
    IsTri (F.map f) (F.map g) ↔ IsTri f g := by
  refine ⟨fun t => ?_, (·.map F)⟩
  obtain ⟨C', g', t'⟩ := IsTri.cone f
  obtain ⟨e, h⟩ := (t'.map F).cone_unique t
  convert t'.comp_iso (F.preimageIso e).hom
  exact F.map_injective (by simp [h])

theorem isExt_map_iff (F : D ⥤ D') [F.CommShift ℤ] [F.IsTriangulated] [F.Full] [F.Faithful] {A B C : D} :
    IsExt (F.obj A) (F.obj B) (F.obj C) ↔ IsExt A B C :=
  ⟨fun ⟨f, g, t⟩ => ⟨F.preimage f, F.preimage g, (isTri_map_iff F).1 (by simpa)⟩, (·.map F)⟩

variable [Sized D] [Sized D'] {A B C : D}

theorem esize_iso (e : A ≅ B) : esize A = esize B := by
  have h {A B : D} (e : A ≅ B) : esize B ≤ esize A := by
    simpa [esize_eq_zero.2 (isZero_zero D)] using esize_le_add ((IsExt.id_zero A (isZero_zero D)).iso₂ e)
  exact (h e.symm).antisymm (h e)

theorem IsExt.esize_left_le_add (t : IsExt A B C) : esize A ≤ esize B + esize C := by simpa [add_comm] using esize_le_add t.inv

theorem IsExt.esize_right_le_add (t : IsExt A B C) : esize C ≤ esize A + esize B := by simpa [add_comm] using esize_le_add t.rot

variable (D) in
def isFin : ObjectProperty D := fun E => esize E < ∞

theorem IsExt.fin₁ (t : IsExt A B C) (h : isFin D B) (h' : isFin D C) : isFin D A := t.esize_left_le_add.trans_lt (ENNReal.add_lt_top.2 ⟨h, h'⟩)

theorem IsExt.fin₂ (t : IsExt A B C) (h : isFin D A) (h' : isFin D C) : isFin D B :=
  (esize_le_add t).trans_lt (ENNReal.add_lt_top.2 ⟨h, h'⟩)

theorem IsExt.fin₃ (t : IsExt A B C) (h : isFin D A) (h' : isFin D B) : isFin D C := t.esize_right_le_add.trans_lt (ENNReal.add_lt_top.2 ⟨h, h'⟩)

theorem isFin.of_isZero (h : IsZero A) : isFin D A := by simp [isFin, esize_eq_zero.2 h]

theorem isFin.of_iso (h : isFin D A) (e : A ≅ B) : isFin D B := by rwa [isFin, ← esize_iso e]

@[simp] theorem isFin_shift {n : ℤ} : isFin D (A⟦n⟧) ↔ isFin D A := by simp [isFin]

instance : (isFin D).IsClosedUnderIsomorphisms := ⟨fun e h => h.of_iso e⟩

instance : (isFin D).IsTriangulated where
  exists_zero := ⟨0, isZero_zero D, .of_isZero (isZero_zero D)⟩
  isStableUnderShiftBy _ := ⟨fun _ => isFin_shift.2⟩
  toIsTriangulatedClosed₂ := .mk' fun _ t => (isTri_of_mem t).isExt.fin₂

variable (D) in
abbrev FinPart := (isFin D).FullSubcategory

noncomputable instance : Norm (FinPart D) := ⟨fun E => (esize E.obj).toReal⟩

namespace FinPart
variable {A B C : FinPart D}

theorem norm_def (A : FinPart D) : ‖A‖ = (esize A.obj).toReal := rfl

@[simp] theorem norm_nonneg (A : FinPart D) : 0 ≤ ‖A‖ := ENNReal.toReal_nonneg

theorem ofReal_norm (A : FinPart D) : .ofReal ‖A‖ = esize A.obj := ENNReal.ofReal_toReal A.property.ne

theorem isExt_iff : IsExt A B C ↔ IsExt A.obj B.obj C.obj := (isExt_map_iff (isFin D).ι).symm

theorem isTri_iff {f : A ⟶ B} {g : B ⟶ C} : IsTri f g ↔ IsTri f.hom g.hom := (isTri_map_iff (isFin D).ι).symm

theorem perp_iff : Perp A B ↔ Perp A.obj B.obj := (Perp.map_iff (isFin D).ι).symm

theorem isZero_iff : IsZero A ↔ IsZero A.obj := ⟨(isFin D).ι.map_isZero, IsZero.of_full_of_faithful_of_isZero (isFin D).ι A⟩

noncomputable def shiftIso (A : FinPart D) (n : ℤ) : (A⟦n⟧).obj ≅ A.obj⟦n⟧ := ((isFin D).ι.commShiftIso n).app A

@[simp] theorem norm_shift (A : FinPart D) (n : ℤ) : ‖A⟦n⟧‖ = ‖A‖ := by rw [norm_def, esize_iso (shiftIso A n), esize_shift, norm_def]

theorem isNorm : IsNorm fun A : FinPart D => ‖A‖ where
  le_add {A _ C} t := ENNReal.toReal_le_add (esize_le_add (isExt_iff.1 t)) A.property.ne C.property.ne
  shift_one A := norm_shift A 1
  eq_zero {A} := by simp [norm_def, ENNReal.toReal_eq_zero_iff, A.property.ne, esize_eq_zero, isZero_iff]

end FinPart

class KeepsFin (F : D ⥤ D') : Prop where
  fin {E : D} : isFin D E → isFin D' (F.obj E)

abbrev FinPart.map (F : D ⥤ D') [KeepsFin F] : FinPart D ⥤ FinPart D' := (isFin D').lift ((isFin D).ι ⋙ F) fun E => KeepsFin.fin (F := F) E.property

example (F : D ⥤ D') [KeepsFin F] [F.CommShift ℤ] [F.IsTriangulated] : (FinPart.map F).IsTriangulated := inferInstance

def Slicing.Upper (σ : Slicing (FinPart D)) (θ : ℝ) (X : D) : Prop := ∀ A, σ.below θ A → Perp A.obj X

inductive Generated (S : D → Prop) : D → Prop
  | of {A : D} : S A → Generated S A
  | ext {A B C : D} : IsExt A B C → Generated S A → Generated S C → Generated S B
  | shift {A : D} : Generated S A → Generated S (A⟦(1 : ℤ)⟧)
  | sum {ι : Type} {A : ι → D} {B : D} (i : ∀ a, A a ⟶ B) : IsColimit (Cofan.mk B i) → (∀ a, Generated S (A a)) → Generated S B

inductive Built (S : D → Prop) : D → Prop
  | of {A : D} : S A → Built S A
  | zero {A : D} : IsZero A → Built S A
  | ext {A B C : D} : IsExt A B C → Built S A → Built S C → Built S B
  | shift {A : D} : Built S A → Built S (A⟦(1 : ℤ)⟧)
  | retract {A B : D} : Retract A B → Built S B → Built S A

end RamanujanBound
