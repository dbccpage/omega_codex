import Gln.GaussianModel.FormsAsCovers.ShearedStability.StableValues.CauchySequences
import Gln.GaussianModel.Ramanujan.Stability.Mass

noncomputable section

namespace FormsAsCovers.Shear
open CategoryTheory Limits Filter Topology Real RamanujanBound RamanujanBound.Descent

variable {V : Type*} [Category V] [Preadditive V] [HasZeroObject V] [HasShift V ℤ] [∀ n : ℤ, (shiftFunctor V n).Additive] [Pretriangulated V]

variable (V) in
structure Cond where
  P : ObjectProperty V
  [triangulated : P.IsTriangulated]
  [replete : P.IsClosedUnderIsomorphisms]
  σ : Stability P.FullSubcategory

attribute [instance] Cond.triangulated Cond.replete

namespace Cond
variable (S : Cond V) {X Y W : V} {θ a b : ℝ}

def below (θ : ℝ) (X : V) : Prop := ∃ h : S.P X, S.σ.below θ ⟨X, h⟩

def above (θ : ℝ) (X : V) : Prop := ∃ h : S.P X, S.σ.above θ ⟨X, h⟩

open Classical in
def Z (X : V) : ℂ := if h : S.P X then S.σ.Z ⟨X, h⟩ else 0

open Classical in
def mass (X : V) : ℝ := if h : S.P X then S.σ.mass ⟨X, h⟩ else 0

theorem Z_eq (h : S.P X) : S.Z X = S.σ.Z ⟨X, h⟩ := by simp [Z, h]

theorem mass_eq (h : S.P X) : S.mass X = S.σ.mass ⟨X, h⟩ := by simp [mass, h]

theorem Z_of_not (h : ¬ S.P X) : S.Z X = 0 := by simp [Z, h]

theorem mass_of_not (h : ¬ S.P X) : S.mass X = 0 := by simp [mass, h]

@[simp] theorem mass_nonneg (X : V) : 0 ≤ S.mass X := by unfold mass; split <;> simp

theorem Z_iso (e : X ≅ Y) : S.Z X = S.Z Y := by
  by_cases h : S.P X
  · rw [S.Z_eq h, S.Z_eq (S.P.prop_of_iso e h)]; exact S.σ.additive.iso (ObjectProperty.isoMk _ e)
  · rw [S.Z_of_not h, S.Z_of_not (mt (S.P.prop_of_iso e.symm) h)]

theorem mass_iso (e : X ≅ Y) : S.mass X = S.mass Y := by
  by_cases h : S.P X
  · rw [S.mass_eq h, S.mass_eq (S.P.prop_of_iso e h)]; exact S.σ.mass_iso (ObjectProperty.isoMk _ e)
  · rw [S.mass_of_not h, S.mass_of_not (mt (S.P.prop_of_iso e.symm) h)]

theorem isZero_iff {h : S.P X} : IsZero (⟨X, h⟩ : S.P.FullSubcategory) ↔ IsZero X :=
  ⟨S.P.ι.map_isZero, IsZero.of_full_of_faithful_of_isZero S.P.ι ⟨X, h⟩⟩

theorem isExt (t : IsExt X Y W) (x : S.P X) (y : S.P Y) (w : S.P W) : IsExt (⟨X, x⟩ : S.P.FullSubcategory) ⟨Y, y⟩ ⟨W, w⟩ :=
  (isExt_map_iff S.P.ι).1 t

theorem Z_zero (h : IsZero X) : S.Z X = 0 := (S.Z_eq (S.P.prop_of_isZero h)).trans (S.σ.additive.zero (S.isZero_iff.2 h))

theorem Z_add (t : IsExt X Y W) (x : S.P X) (w : S.P W) : S.Z Y = S.Z X + S.Z W := by
  rw [S.Z_eq x, S.Z_eq w, S.Z_eq (mem₂ _ t x w)]; exact S.σ.additive (S.isExt t ..)

section
variable {S}

theorem below.mono (h : S.below a X) (l : a ≤ θ := by angles) : S.below θ X := ⟨h.fst, h.snd.mono l⟩

theorem above.mono (h : S.above a X) (l : θ ≤ a := by angles) : S.above θ X := ⟨h.fst, h.snd.mono l⟩

theorem below.of_iso (h : S.below θ X) (e : X ≅ Y) : S.below θ Y := ⟨S.P.prop_of_iso e h.fst, h.snd.of_iso (ObjectProperty.isoMk _ e)⟩

theorem above.of_iso (h : S.above θ X) (e : X ≅ Y) : S.above θ Y := ⟨S.P.prop_of_iso e h.fst, h.snd.of_iso (ObjectProperty.isoMk _ e)⟩

theorem below.zero (h : IsZero X) : S.below θ X := ⟨S.P.prop_of_isZero h, .zero (S.isZero_iff.2 h)⟩

theorem above.zero (h : IsZero X) : S.above θ X := ⟨S.P.prop_of_isZero h, .zero (S.isZero_iff.2 h)⟩

end

variable [IsTriangulated V]

theorem mass_zero (h : IsZero X) : S.mass X = 0 := (S.mass_eq (S.P.prop_of_isZero h)).trans (S.σ.mass_zero (S.isZero_iff.2 h))

theorem isZero_of_mass (h : S.P X) (l : S.mass X ≤ 0) : IsZero X := S.isZero_iff.1 (S.σ.isZero_of_mass (S.mass_eq h ▸ l))

theorem mass_shift (h : S.P X) (n : ℤ) : S.mass (X⟦n⟧) = S.mass X := by
  rw [S.mass_eq h, ← S.σ.mass_shift _ n]
  exact (S.mass_iso ((S.P.ι.commShiftIso n).app ⟨X, h⟩).symm).trans (S.mass_eq _)

theorem norm_Z_le (X : V) : ‖S.Z X‖ ≤ S.mass X := by unfold Z mass; split <;> simp [S.σ.norm_Z_le]

theorem mass_le₁ (t : IsExt X Y W) (y : S.P Y) (w : S.P W) : S.mass X ≤ S.mass Y + S.mass W := by
  rw [S.mass_eq y, S.mass_eq w, S.mass_eq (mem₁ _ t y w)]; exact S.σ.isNorm.le₁ (S.isExt t ..)

theorem mass_le₂ (t : IsExt X Y W) (x : S.P X) (w : S.P W) : S.mass Y ≤ S.mass X + S.mass W := by
  rw [S.mass_eq x, S.mass_eq w, S.mass_eq (mem₂ _ t x w)]; exact S.σ.isNorm.le_add (S.isExt t ..)

theorem mass_le₃ (t : IsExt X Y W) (x : S.P X) (y : S.P Y) : S.mass W ≤ S.mass X + S.mass Y := by
  rw [S.mass_eq x, S.mass_eq y, S.mass_eq (mem₃ _ t x y)]; exact S.σ.isNorm.le₃ (S.isExt t ..)

theorem mass_retract (r : Retract X Y) (y : S.P Y) : S.mass X ≤ S.mass Y := by
  by_cases x : S.P X
  · rw [S.mass_eq x, S.mass_eq y]
    exact S.σ.mass_retract ⟨ObjectProperty.homMk r.i, ObjectProperty.homMk r.r, ObjectProperty.hom_ext _ r.retract⟩
  · simp [S.mass_of_not x]

end Cond

variable (V) [HasCoproducts.{0} V] [HasProductsOfShape ℕ V]

structure Stable extends Cond V where
  converges (a b : ℝ) : Converges P toCond.mass fun X => toCond.above a X ∧ toCond.below b X

end FormsAsCovers.Shear
