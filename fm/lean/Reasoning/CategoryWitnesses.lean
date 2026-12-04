import DGCategory
import DerivedCategory
import Monoidal
import Regression
import TwoCategory

namespace Reasoning.CategoryWitnesses

-- OWE-3366

theorem isHomotopic_refl : type_of% @HigherCategoryTheory.DGCategory.isHomotopic_refl :=
  @HigherCategoryTheory.DGCategory.isHomotopic_refl

theorem isHomotopic_symm : type_of% @HigherCategoryTheory.DGCategory.isHomotopic_symm :=
  @HigherCategoryTheory.DGCategory.isHomotopic_symm

theorem isHomotopic_trans : type_of% @HigherCategoryTheory.DGCategory.isHomotopic_trans :=
  @HigherCategoryTheory.DGCategory.isHomotopic_trans

-- OWE-3367

theorem mapping_cone_differential_sq : type_of% @HigherCategoryTheory.mapping_cone_differential_sq :=
  @HigherCategoryTheory.mapping_cone_differential_sq

open HigherCategoryTheory in
theorem canonical_cone_object {O : Type u} {A : AdditiveCategory.{u,v} O}
    {C D : ChainComplex A} (f : ChainMap C D) (n : Int) :
    (canonicalMappingConeData f).coneObj n = A.biprod (D.X n) (C.X (n - 1)) := rfl

-- OWE-3368

open HigherCategoryTheory in
theorem delooping_tensor {O : Type u} (M : MonoidalCategory.{u,v} O) :
    M.toBicategory.Hom () () = O ∧
    (∀ X Y : O, M.toBicategory.Hom2 (A := ()) (B := ()) X Y = M.cat.Hom X Y) ∧
    (∀ X Y : O, M.toBicategory.hcomp1 (A := ()) (B := ()) (C := ()) X Y = M.tensorObj X Y) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

open HigherCategoryTheory in
theorem delooping_interchange {O : Type u} (M : MonoidalCategory.{u,v} O)
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : O} (a : M.cat.Hom X₁ X₂) (b : M.cat.Hom X₂ X₃)
    (c : M.cat.Hom Y₁ Y₂) (d : M.cat.Hom Y₂ Y₃) :
    M.tensorHom (M.cat.comp a b) (M.cat.comp c d) =
      M.cat.comp (M.tensorHom a c) (M.tensorHom b d) :=
  M.toBicategory.interchange (A := ()) (B := ()) (C := ()) a b c d

-- OWE-3369

theorem nonidentity_unitors_are_not_strict : type_of% @HigherCategoryTheory.nonidentity_unitors_are_not_strict :=
  @HigherCategoryTheory.nonidentity_unitors_are_not_strict

-- OWE-3370

theorem nonidentity_functor_comparisons_are_not_strict : type_of% @HigherCategoryTheory.nonidentity_functor_comparisons_are_not_strict :=
  @HigherCategoryTheory.nonidentity_functor_comparisons_are_not_strict

-- OWE-3371

theorem nonidentity_transformation_comparisons_are_not_strict : type_of% @HigherCategoryTheory.nonidentity_transformation_comparisons_are_not_strict :=
  @HigherCategoryTheory.nonidentity_transformation_comparisons_are_not_strict

-- OWE-3372

theorem whisker_exchange : type_of% @HigherCategoryTheory.Strict2Category.whisker_exchange :=
  @HigherCategoryTheory.Strict2Category.whisker_exchange

end Reasoning.CategoryWitnesses
