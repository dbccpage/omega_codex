import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.GroupTheory.OrderOfElement

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

namespace MainClauses.ArithmeticGeometry.Complete.Lift

variable {X Y : Scheme.{0}} (π : Y ⟶ X)

section

variable {a b : Y ⟶ Y} {c d : X ⟶ X} (h : a ≫ π = π ≫ c)

include h

theorem comp (h' : b ≫ π = π ≫ d) : (a ≫ b) ≫ π = π ≫ c ≫ d := by
  rw [Category.assoc, h', ← Category.assoc, h, Category.assoc]

theorem base {S : Scheme.{0}} {f : X ⟶ S} (hc : c ≫ f = f) : a ≫ π ≫ f = π ≫ f := by
  rw [← Category.assoc, h, Category.assoc, hc]

theorem trans {S : Scheme.{0}} {f : X ⟶ S} {s : S ⟶ S} (hc : c ≫ f = f ≫ s) : a ≫ π ≫ f = (π ≫ f) ≫ s := by
  rw [← Category.assoc, h, Category.assoc, hc, Category.assoc]

theorem apply (y : Y) : π (a y) = c (π y) := by
  rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]

end

theorem pow_comp {δ : End Y} {e : End X} (h : δ ≫ π = π ≫ e) (n : ℕ) : (δ ^ n : End Y) ≫ π = π ≫ (e ^ n : End X) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact (Category.id_comp π).trans (Category.comp_id π).symm
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact comp π h ih

variable [IsIntegral Y] [IsSeparated π] (W : X.Opens) (ne : (W : Set X).Nonempty) [IsIso (π ∣_ W)]

include ne

theorem eq_id (γ : Y ⟶ Y) (h : γ ≫ π = π) : γ = 𝟙 Y := by
  obtain ⟨x, hx⟩ := ne
  have : IsDominant (π ⁻¹ᵁ W).ι := ⟨by
    rw [DenseRange, (π ⁻¹ᵁ W).range_ι]
    exact (π ⁻¹ᵁ W).2.dense ⟨_, (inv (π ∣_ W) ⟨x, hx⟩).2⟩⟩
  refine ext_of_isDominant_of_isSeparated π (h.trans (Category.id_comp π).symm) (π ⁻¹ᵁ W).ι ?_
  have s := isPullback_morphismRestrict π W
  have w : π ∣_ W ≫ W.ι = ((π ⁻¹ᵁ W).ι ≫ γ) ≫ π := by rw [Category.assoc, h, morphismRestrict_ι]
  have l : s.lift _ _ w = 𝟙 _ := by rw [← cancel_mono (π ∣_ W), s.lift_fst, Category.id_comp]
  rw [← s.lift_snd _ _ w, l, Category.id_comp, Category.comp_id]

theorem isOfFinOrder {δ : End Y} {e : End X} (h : δ ≫ π = π ≫ e) (he : IsOfFinOrder e) : IsOfFinOrder δ := by
  obtain ⟨n, pos, hn⟩ := he.exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, pos, eq_id π W ne _ ((pow_comp π h n).trans ?_)⟩
  rw [hn]
  exact Category.comp_id π

end MainClauses.ArithmeticGeometry.Complete.Lift
