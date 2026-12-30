import Gln.GaussianModel.Ramanujan.LengthCategory.Basic
import Mathlib.Algebra.Module.MinimalAxioms
import Mathlib.CategoryTheory.Abelian.FreydMitchell
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits
universe v u
variable (R : Type*) [CommRing R] {C : Type u} [Category.{v} C] [Abelian C] [Linear R C] {X Y Z : C}

namespace Elements
open Abelian.FreydMitchell

def Carrier (R : Type*) (X : C) : Type max u v := (functor C).obj X

instance : AddCommGroup (Carrier R X) := inferInstanceAs (AddCommGroup ((functor C).obj X))

def app (f : X ⟶ Y) : Carrier R X →+ Carrier R Y := ((functor C).map f).hom.toAddMonoidHom

instance instAdditiveModuleCatEmbeddingRingFunctor : (functor C).Additive := (functor C).additive_of_preserves_binary_products

section
omit [CommRing R] [Linear R C]
variable {R}
theorem app_id (x : Carrier R X) : app R (𝟙 X) x = x := congr($((functor C).map_id X).hom x)
theorem app_app (f : X ⟶ Y) (g : Y ⟶ Z) (x : Carrier R X) : app R g (app R f x) = app R (f ≫ g) x :=
  congr($((functor C).map_comp f g).hom x).symm
theorem app_add (f g : X ⟶ Y) (x : Carrier R X) : app R (f + g) x = app R f x + app R g x :=
  congr($((functor C).map_add (f := f) (g := g)).hom x)
end

instance instSMulCarrier : SMul R (Carrier R X) := ⟨fun r => app R (r • 𝟙 X)⟩
theorem smul_def (r : R) (x : Carrier R X) : r • x = app R (r • 𝟙 X) x := rfl

instance instModuleCarrier : Module R (Carrier R X) := .ofMinimalAxioms (by simp [smul_def]) (by simp [smul_def, add_smul, app_add])
  (by simp [smul_def, app_app, mul_smul]) (by simp [smul_def, app_id])

variable (C) in
def fibre : C ⥤ ModuleCat.{max u v} R where
  obj X := .of R (Carrier R X)
  map f := ModuleCat.ofHom ⟨⟨app R f, map_add _⟩, by simp [smul_def, app_app]⟩
  map_id X := by ext x; exact app_id (R := R) x
  map_comp f g := by ext x; exact (app_app (R := R) f g x).symm

instance : (fibre R C).Additive := ⟨fun {_ _ f g} => by ext x; exact app_add (R := R) f g x⟩

theorem fibre_exact (S : ShortComplex C) (h : S.Exact) : (S.map (fibre R C)).Exact :=
  (ShortComplex.moduleCat_exact_iff _).2 ((ShortComplex.moduleCat_exact_iff (S.map (functor C))).1 (h.map (functor C)))

variable (C) in
theorem exists_fibre : ∃ F : C ⥤ ModuleCat.{max u v} R,
    F.Additive ∧ F.Linear R ∧ F.Faithful ∧ PreservesFiniteLimits F ∧ PreservesFiniteColimits F := by
  refine ⟨fibre R C, inferInstance, ⟨fun f r => ?_⟩, ⟨fun h => (functor C).map_injective ?_⟩, ?_⟩
  · ext x; exact ((app_app (R := R) f (r • 𝟙 _) x).trans (by rw [Linear.comp_smul, Category.comp_id]; rfl)).symm
  · ext x; exact congr($(h).hom x)
  · have := (fibre R C).preservesHomology_of_map_exact (fibre_exact R)
    exact ⟨Functor.preservesFiniteLimits_of_preservesHomology _, Functor.preservesFiniteColimits_of_preservesHomology _⟩

end Elements

variable (C) in
def elements : C ⥤ ModuleCat.{max u v} R := (Elements.exists_fibre R C).choose

instance : (elements R C).Additive := (Elements.exists_fibre R C).choose_spec.1
instance : (elements R C).Linear R := (Elements.exists_fibre R C).choose_spec.2.1
instance : (elements R C).Faithful := (Elements.exists_fibre R C).choose_spec.2.2.1
instance : PreservesFiniteLimits (elements R C) := (Elements.exists_fibre R C).choose_spec.2.2.2.1
instance : PreservesFiniteColimits (elements R C) := (Elements.exists_fibre R C).choose_spec.2.2.2.2

variable {R : Type*} [Ring R] (F : C ⥤ ModuleCat R) [F.Faithful]

omit [Abelian C] in
theorem hom_ext_elements {f g : X ⟶ Y} (h : ∀ x, F.map f x = F.map g x) : f = g := F.map_injective (by ext x; exact h x)

omit [Abelian C] in
theorem mono_iff_elements [PreservesFiniteLimits F] (f : X ⟶ Y) : Mono f ↔ Function.Injective (F.map f) := by
  rw [← ModuleCat.mono_iff_injective, F.mono_map_iff_mono]

omit [Abelian C] in
theorem epi_iff_elements [PreservesFiniteColimits F] (f : X ⟶ Y) : Epi f ↔ Function.Surjective (F.map f) := by
  rw [← ModuleCat.epi_iff_surjective, F.epi_map_iff_epi]

theorem isZero_iff_elements [F.Additive] : IsZero X ↔ Subsingleton (F.obj X) := by
  rw [← ModuleCat.isZero_iff_subsingleton]
  exact ⟨F.map_isZero, fun h => (IsZero.iff_id_eq_zero _).2 (F.map_injective (h.eq_of_src ..))⟩

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

theorem isIso_iff_elements (f : X ⟶ Y) : IsIso f ↔ Function.Bijective (F.map f) := by
  rw [isIso_iff_mono_and_epi, mono_iff_elements F, epi_iff_elements F]; rfl

theorem exact_iff_elements [F.Additive] (S : ShortComplex C) : S.Exact ↔ Function.Exact (F.map S.f) (F.map S.g) :=
  (S.exact_map_iff_of_faithful F).symm.trans (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _)

end RamanujanBound
