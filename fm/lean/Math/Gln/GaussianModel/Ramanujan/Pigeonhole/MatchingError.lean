import Gln.GaussianModel.Ramanujan.LengthCategory.Homology
import Gln.GaussianModel.Ramanujan.Field.Spaces.SplitCategories

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits

attribute [local instance] Abelian.hasFiniteBiproducts

variable {K : Type} [Field K] {A : Type} [Fintype A] {C D : LenCat K}

structure Mean (A : Type) [Fintype A] (C D : LenCat K) where
  w : A → ℝ
  nonneg (a) : 0 ≤ w a
  sum_eq : ∑ a, w a = 1
  T (a) : LenFunctor K C D (w a)

namespace Mean
variable (M N : Mean A C D) {X Y Z : A → C}

abbrev obj (X : A → C) : D := ⨁ fun a => (M.T a).obj (X a)

def map (f : ∀ a, X a ⟶ Y a) : M.obj X ⟶ M.obj Y := biproduct.map fun a => (M.T a).map (f a)

protected def Disjoint : Prop := ∀ a, M.w a = 0 ∨ N.w a = 0

@[simp] theorem map_id : (M.map fun a => 𝟙 (X a)) = 𝟙 _ := by ext; simp [map]

theorem map_comp (f : ∀ a, X a ⟶ Y a) (g : ∀ a, Y a ⟶ Z a) : (M.map fun a => f a ≫ g a) = M.map f ≫ M.map g := by ext; simp [map]

theorem map_add (f g : ∀ a, X a ⟶ Y a) : (M.map fun a => f a + g a) = M.map f + M.map g := by ext; simp [map]

protected theorem len_obj (X : A → C) : len (M.obj X) = ∑ a, M.w a * len (X a) :=
  (len_biproduct _).trans (Finset.sum_congr rfl fun a _ => len_obj (M.T a).toFunctor _)

def error {V X : Type} [Fintype V] [Fintype X] (s t : X → V) (E : V → A → C) (f : ∀ x a, E (s x) a ⟶ E (t x) a)
    (φ : ∀ v, M.obj (E v) ⟶ N.obj (E v)) : ℝ :=
  ∑ v, isoError (φ v) + ∑ x, rank (M.map (f x) ≫ φ (t x) - φ (s x) ≫ N.map (f x))

end Mean
end RamanujanBound
