import Gln.GaussianModel.Ramanujan.LengthCategory.Basic
import Gln.GaussianModel.Foundations.LinearAlgebra.Lattice
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Subobject.Limits

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits GaussianFoundations
variable {C : Type*} [Category C] [Abelian C] {X Y : C}

section
variable [SemiLength C]

theorem len_subobject_mono {A B : Subobject X} (h : A ≤ B) : len (A : C) ≤ len (B : C) := len_le_of_mono (A.ofLE B h)
theorem len_subobject_le (A : Subobject X) : len (A : C) ≤ len X := len_le_of_mono A.arrow
@[simp] theorem len_mk (f : Y ⟶ X) [Mono f] : len (Subobject.mk f : C) = len Y := len_congr (Subobject.underlyingIso f)
@[simp] theorem len_top : len ((⊤ : Subobject X) : C) = len X := len_mk (𝟙 X)
@[simp] theorem len_bot : len ((⊥ : Subobject X) : C) = 0 := (len_congr Subobject.botCoeIsoZero).trans len_zero
@[simp] theorem len_imageSubobject (f : Y ⟶ X) : len (imageSubobject f : C) = rank f := len_mk _
@[simp] theorem len_kernelSubobject (f : X ⟶ Y) : len (kernelSubobject f : C) = len X - rank f := (len_mk _).trans (len_kernel f)

theorem len_sup_add_inf (A B : Subobject X) : len (↑(A ⊔ B) : C) + len (↑(A ⊓ B) : C) = len (A : C) + len (B : C) := by
  have p := Subobject.inf_isPullback A B
  have := p.mono_shortComplex'_f
  have h := len_of_exact p.exact_shortComplex'
  rw [rank_of_mono] at h
  change len ((A : C) ⊞ (B : C)) = len (↑(A ⊓ B) : C) + rank (biprod.desc A.arrow (-B.arrow)) at h
  have e : A ⊔ B = imageSubobject (biprod.desc A.arrow (-B.arrow)) := le_antisymm
    (sup_le (Subobject.le_of_comm (biprod.inl ≫ factorThruImageSubobject _) (by simp))
      (Subobject.le_of_comm (-biprod.inr ≫ factorThruImageSubobject _) (by simp)))
    (imageSubobject_le _ (biprod.desc (A.ofLE _ le_sup_left) (-B.ofLE _ le_sup_right)) (by ext <;> simp))
  rw [← len_imageSubobject, ← e, len_biprod] at h; linarith
end

variable [Length C]

instance instRankLatticeSubobject : RankLattice (Subobject X) where
  rk A := len (A : C)
  rk_bot := len_bot
  rk_sup_add_inf := len_sup_add_inf
  rk_strictMono A B h := lt_of_not_ge fun l =>
    have := isIso_of_mono_of_len_le (A.ofLE B h.le) l
    h.ne (Subobject.eq_of_comm (asIso (A.ofLE B h.le)) (by simp))

theorem rk_subobject (A : Subobject X) : rk A = len (A : C) := rfl

end RamanujanBound
