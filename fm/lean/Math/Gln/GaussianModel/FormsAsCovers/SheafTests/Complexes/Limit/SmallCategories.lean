import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.Main
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.ObjectProperty.Small
import Gln.GaussianModel.Ramanujan.LengthCategory.Product
import Mathlib.Tactic.Module

noncomputable section
namespace FormsAsCovers.Tests.Limit
open CategoryTheory Limits RamanujanBound
open scoped ZeroObject

theorem exists_small {A : Type 1} [Category.{0} A] [Abelian A] [Linear ℚ A] (Q : ObjectProperty A) [Q.IsSerreClass] {κ : Type} (X : κ → A)
    (h : ∀ Y, Q Y → ∃ k, Nonempty (X k ≅ Y)) : ∃ (C : Type) (_ : SmallCategory C) (_ : Abelian C) (_ : Linear ℚ C) (ι : C ⥤ A),
      ι.Additive ∧ ι.Full ∧ ι.Faithful ∧ PreservesFiniteLimits ι ∧ PreservesFiniteColimits ι ∧ ι.essImage = Q := by
  let f (k : {k // Q (X k)}) : Q.FullSubcategory := ⟨_, k.2⟩
  have s : (inducedFunctor f).EssSurj := ⟨fun Y => let ⟨k, ⟨e⟩⟩ := h _ Y.2; ⟨⟨k, Q.prop_of_iso e.symm Y.2⟩, ⟨Q.isoMk e⟩⟩⟩
  have : (inducedFunctor f).IsEquivalence := {}
  have : HasFiniteProducts (InducedCategory _ f) := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (inducedFunctor f)⟩
  refine ⟨InducedCategory _ f, inferInstance, abelianOfEquivalence (inducedFunctor f), Linear.inducedCategory f, inducedFunctor f ⋙ Q.ι, ⟨rfl⟩, inferInstance,
    inferInstance, comp_preservesFiniteLimits .., comp_preservesFiniteColimits .., ?_⟩
  rw [Functor.essImage_comp_of_essSurj]
  exact le_antisymm (fun _ ⟨Y, ⟨e⟩⟩ => Q.prop_of_iso e Y.2) fun Y m => ⟨⟨Y, m⟩, ⟨.refl _⟩⟩

inductive Tree (G : Type) | zero | leaf (a : G) | node (x y : Tree G)

variable {G κ : Type} {P : Type 1} [Category.{0} P] [Preadditive P] [HasFiniteBiproducts P] {A : κ → Type 1} [∀ k, Category.{0} (A k)] [∀ k, Preadditive (A k)]
  [∀ k, Linear ℚ (A k)] (F : ∀ k, P ⥤ A k) [∀ k, (F k).Additive] (X : G → P)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def Tree.sum : Tree G → P
  | zero => 0
  | leaf a => X a
  | node x y => x.sum ⊞ y.sum

structure Sums (F : ∀ k, P ⥤ A k) (X : G → P) : Type where
  tree : Tree G

namespace Sums
variable {F X}

def hom (x y : Sums F X) : Submodule ℚ (∀ k, (F k).obj (x.1.sum X) ⟶ (F k).obj (y.1.sum X)) where
  carrier := {p | ∃ n : ℕ, n ≠ 0 ∧ ∃ h, ∀ k, (F k).map h = (n : ℚ) • p k}
  zero_mem' := ⟨1, one_ne_zero, 0, by simp⟩
  add_mem' := fun ⟨n, a, f, e⟩ ⟨m, b, g, d⟩ => ⟨n * m, mul_ne_zero a b, m • f + n • g, fun k => by
    rw [Functor.map_add, Functor.map_nsmul, Functor.map_nsmul, e, d, Pi.add_apply]; module⟩
  smul_mem' := fun q _ ⟨n, a, f, e⟩ => ⟨n * q.den, mul_ne_zero a q.den_ne_zero, q.num • f, fun k => by
    rw [Functor.map_zsmul, e, Pi.smul_apply]; match_scalars; rw [← q.den_mul_eq_num]; ring⟩

instance : SmallCategory (Sums F X) where
  Hom x y := hom x y
  id _ := ⟨fun _ => 𝟙 _, 1, one_ne_zero, 𝟙 _, by simp⟩
  comp p q := ⟨fun k => p.1 k ≫ q.1 k, let ⟨n, a, f, e⟩ := p.2; let ⟨m, b, g, d⟩ := q.2; ⟨m * n, mul_ne_zero b a, f ≫ g, by simp [e, d, mul_smul]⟩⟩

instance instPreadditive : Preadditive (Sums F X) where
  homGroup x y := inferInstanceAs (AddCommGroup (hom x y))
  add_comp _ _ _ _ _ _ := Subtype.ext (funext fun _ => Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := Subtype.ext (funext fun _ => Preadditive.comp_add ..)

instance : Linear ℚ (Sums F X) where
  homModule x y := inferInstanceAs (Module ℚ (hom x y))
  smul_comp _ _ _ _ _ _ := Subtype.ext (funext fun _ => Linear.smul_comp ..)
  comp_smul _ _ _ _ _ _ := Subtype.ext (funext fun _ => Linear.comp_smul ..)

def of {x y : Sums F X} (f : x.1.sum X ⟶ y.1.sum X) : x ⟶ y := ⟨fun k => (F k).map f, 1, one_ne_zero, f, by simp⟩

instance : HasFiniteBiproducts (Sums F X) := by
  have : HasZeroObject (Sums F X) := ⟨⟨.zero⟩, (IsZero.iff_id_eq_zero _).2 (Subtype.ext (funext fun k => ((F k).map_isZero (isZero_zero P)).eq_of_src ..))⟩
  have : HasBinaryBiproducts (Sums F X) := ⟨fun x y =>
    let b := BinaryBiproduct.bicone (x.1.sum X) (y.1.sum X)
    let c k := (F k).mapBinaryBicone b
    hasBinaryBiproduct_of_total ⟨⟨.node x.1 y.1⟩, of b.fst, of b.snd, of b.inl, of b.inr, Subtype.ext (funext fun k => (c k).inl_fst),
      Subtype.ext (funext fun k => (c k).inl_snd), Subtype.ext (funext fun k => (c k).inr_fst), Subtype.ext (funext fun k => (c k).inr_snd)⟩
      (Subtype.ext (funext fun k => show (F k).map b.fst ≫ (F k).map b.inl + (F k).map b.snd ≫ (F k).map b.inr = 𝟙 _ by
        rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add, ← (F k).map_id]; exact congrArg _ biprod.total))⟩
  have := hasFiniteProducts_of_has_binary_and_terminal (C := Sums F X)
  exact .of_hasFiniteProducts

variable (F X) in
@[reducible] def proj (k : κ) : Sums F X ⥤ A k where
  obj x := (F k).obj (x.1.sum X)
  map f := f.1 k

instance (k) : (proj F X k).Additive := ⟨rfl⟩

end Sums
end FormsAsCovers.Tests.Limit
