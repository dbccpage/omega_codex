import Gln.GaussianModel.Ramanujan.LengthCategory.Freyd.UniversalProperty
import Gln.GaussianModel.Ramanujan.LengthCategory.NullQuotient
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.CategoryTheory.Preadditive.Transfer

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits
variable {P Q C D E : Type*} [Category P] [Category Q] [Category C] [Abelian C] [SemiLength C] [Category D] [Abelian D] [SemiLength D]
  [Category E] [Abelian E] [Length E]

def SameRanks (G : P ⥤ D) (F : P ⥤ C) : Prop := ∀ ⦃X Y : P⦄ (f : X ⟶ Y), rank (G.map f) = rank (F.map f)

namespace SameRanks
variable {F : P ⥤ C} {G : P ⥤ D} {H : P ⥤ E} {X Y : P}

theorem len_obj (h : SameRanks G F) (X : P) : len (G.obj X) = len (F.obj X) := by simpa using h (𝟙 X)

theorem comp (h : SameRanks G F) (J : Q ⥤ P) {F' : Q ⥤ C} (e : J ⋙ F ≅ F') : SameRanks (J ⋙ G) F' :=
  fun X Y f => (h _).trans (rank_congr (e.app X) (e.app Y) (e.hom.naturality f).symm)

theorem mono (h : SameRanks H F) (f : X ⟶ Y) [Mono (F.map f)] : Mono (H.map f) := by rw [mono_iff_rank, h, h.len_obj, rank_of_mono]
theorem epi (h : SameRanks H F) (f : X ⟶ Y) [Epi (F.map f)] : Epi (H.map f) := by rw [epi_iff_rank, h, h.len_obj, rank_of_epi]

theorem isIso (h : SameRanks H F) (f : X ⟶ Y) [IsIso (F.map f)] : IsIso (H.map f) :=
  (isIso_iff_mono_and_epi _).2 ⟨h.mono f, h.epi f⟩

variable [HasZeroMorphisms P] [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]

theorem len_homology (h : SameRanks G F) (S : ShortComplex P) : len (S.map G).homology = len (S.map F).homology := by
  rw [RamanujanBound.len_homology, RamanujanBound.len_homology]
  exact congrArg₂ _ (congrArg₂ _ (h.len_obj _) (h _)) (h _)

theorem len_homology' (h : SameRanks G F) {ι : Type*} {s : ComplexShape ι} (L : HomologicalComplex P s) (j : ι) :
    len (((G.mapHomologicalComplex s).obj L).homology j) = len (((F.mapHomologicalComplex s).obj L).homology j) :=
  h.len_homology (L.sc j)

theorem exact (h : SameRanks H F) {S : ShortComplex P} (e : (S.map F).Exact) : (S.map H).Exact := by
  rw [ShortComplex.exact_iff_isZero_homology] at *
  exact isZero_of_len ((h.len_homology S).trans (len_of_isZero e))

theorem shortExact (h : SameRanks H F) {S : ShortComplex P} (e : (S.map F).ShortExact) : (S.map H).ShortExact :=
  have : Mono (F.map S.f) := e.mono_f
  have : Epi (F.map S.g) := e.epi_g
  .mk' (h.exact e.exact) (h.mono _) (h.epi _)

end SameRanks

variable (K : Type) [Field K] [Linear K C]

namespace Freyd
variable [Preadditive P] [Linear K P] [Preadditive Q] [Linear K Q] (F : P ⥤ C) [F.Additive] [F.Linear K]

def Shrinks : Prop := ∃ (D : LenCat K) (G : P ⥤ D), G.Additive ∧ G.Linear K ∧ SameRanks G F

omit [Linear K C] [F.Additive] [F.Linear K] in
variable {K F} in
theorem Shrinks.comp (h : Shrinks K F) (J : Q ⥤ P) [J.Additive] [J.Linear K] {F' : Q ⥤ C} (e : J ⋙ F ≅ F') : Shrinks K F' :=
  have ⟨D, G, _, _, h⟩ := h
  ⟨D, J ⋙ G, inferInstance, inferInstance, h.comp J e⟩

theorem shrinks_of_small {P : Type} [SmallCategory P] [Preadditive P] [Linear K P] [HasFiniteBiproducts P] (F : P ⥤ C) [F.Additive]
    [F.Linear K] : Shrinks K F :=
  letI := SemiLength.comap (Formula.lift F)
  Shrinks.comp (F := Formula.lift F) ⟨.of (NullSerreQuotient (Formula P)), NullSerreQuotient.Q _, inferInstance, inferInstance,
    fun _ _ f => (NullSerreQuotient.rank_map f).trans (rank_map_eq_len (Formula.lift F) f).symm⟩ _ (Formula.liftIso F)

theorem shrinks_of_biproducts [EssentiallySmall.{0} P] [HasFiniteBiproducts P] : Shrinks K F := by
  obtain ⟨Q, _, ⟨e⟩⟩ := EssentiallySmall.equiv_smallCategory.{0} (C := P)
  replace e := e.symm
  let := Preadditive.ofFullyFaithful e.fullyFaithfulFunctor
  have := e.fullyFaithfulFunctor.additive_ofFullyFaithful
  let (X Y : Q) : SMul K (X ⟶ Y) := ⟨fun c f => e.functor.preimage (c • e.functor.map f)⟩
  have m {X Y : Q} (c : K) (f : X ⟶ Y) : e.functor.map (c • f) = c • e.functor.map f := e.functor.map_preimage _
  let : Linear K Q :=
    { homModule X Y := Function.Injective.module K e.functor.mapAddHom e.functor.map_injective m
      smul_comp _ _ _ c f g := e.functor.map_injective (by simp [m])
      comp_smul _ _ _ f c g := e.functor.map_injective (by simp [m]) }
  have : e.functor.Linear K := ⟨fun f c => m c f⟩
  have : HasFiniteProducts Q := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  have : HasFiniteBiproducts Q := .of_hasFiniteProducts
  exact (shrinks_of_small K (e.functor ⋙ F)).comp e.inverse (e.invFunIdAssoc F)

scoped instance matModule (M N : Mat_ P) : Module K (M ⟶ N) := (inferInstance : Module K (∀ i j, M.X i ⟶ N.X j))

theorem mat_smul {M N : Mat_ P} (c : K) (f : M ⟶ N) (i j) : (c • f) i j = c • f i j := rfl

scoped instance matLinear : Linear K (Mat_ P) where
  smul_comp _ _ _ c f g := by ext; simp [mat_smul, Finset.smul_sum]
  comp_smul _ _ _ f c g := by ext; simp [mat_smul, Finset.smul_sum]

theorem essentiallySmall_mat [EssentiallySmall.{0} P] : EssentiallySmall.{0} (Mat_ P) := by
  obtain ⟨Q, _, ⟨e⟩⟩ := EssentiallySmall.equiv_smallCategory.{0} (C := P)
  let o (x : Σ n, Fin n → Q) : Mat_ P := ⨁ fun i => (Mat_.embedding P).obj (e.inverse.obj (x.2 i))
  have : (inducedFunctor o).EssSurj := ⟨fun M =>
    ⟨⟨_, fun i => e.functor.obj (M.X ((Fintype.equivFin M.ι).symm i))⟩, ⟨biproduct.whiskerEquiv (Fintype.equivFin M.ι).symm
      (fun _ => (Mat_.embedding P).mapIso (e.unitIso.app _)) ≪≫ M.isoBiproductEmbedding.symm⟩⟩⟩
  have : (inducedFunctor o).IsEquivalence := {}
  have : LocallySmall.{0} (Mat_ P) := ⟨fun M N => inferInstanceAs (Small.{0} (∀ i j, M.X i ⟶ N.X j))⟩
  have := locallySmall_of_faithful.{0} (inducedFunctor o)
  exact (essentiallySmall_congr (inducedFunctor o).asEquivalence).1 (essentiallySmall_of_small_of_locallySmall _)

attribute [local instance] Abelian.hasFiniteBiproducts

abbrev matLift : Mat_ P ⥤ C where
  obj M := ⨁ fun i => F.obj (M.X i)
  map f := biproduct.matrix fun i j => F.map (f i j)
  map_id M := by
    ext i j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  map_comp f g := by ext; simp [biproduct.lift_desc]

end Freyd

open Freyd in
theorem exists_shrink [Preadditive P] [Linear K P] [EssentiallySmall.{0} P] (F : P ⥤ C) [F.Additive] [F.Linear K] :
    ∃ (D : LenCat K) (G : P ⥤ D), G.Additive ∧ G.Linear K ∧ SameRanks G F := by
  have := essentiallySmall_mat (P := P)
  have := Abelian.hasFiniteBiproducts (C := C)
  have : (matLift F).Additive := {}
  have : (matLift F).Linear K := ⟨fun f c => by dsimp; ext; simp [mat_smul]⟩
  have : (Mat_.embedding P).Linear K := ⟨fun _ _ => rfl⟩
  let e (X : P) : (⨁ fun _ : Unit => F.obj X) ≅ F.obj X :=
    ⟨biproduct.π (fun _ => F.obj X) (), biproduct.ι (fun _ => F.obj X) (), by ext; simp, by simp⟩
  refine (shrinks_of_biproducts K (matLift F)).comp (Mat_.embedding P) (NatIso.ofComponents e fun {X Y} f => ?_)
  show biproduct.matrix (fun _ _ : Unit => F.map f) ≫ (e Y).hom = (e X).hom ≫ F.map f
  ext; simp [e]

theorem exists_lenCat (C : Type*) [Category C] [Abelian C] [SemiLength C] [Linear K C] [EssentiallySmall.{0} C] :
    ∃ D : LenCat K, Nonempty (LenFunctor K C D 1) := by
  obtain ⟨D, G, _, _, h⟩ := exists_shrink K (𝟭 C)
  have := G.preservesHomology_of_map_exact fun S e => h.exact e
  exact ⟨D, ⟨G, ‹_›, ‹_›, G.preservesFiniteLimits_of_preservesHomology, G.preservesFiniteColimits_of_preservesHomology,
    ⟨fun X => (h.len_obj X).trans (one_mul _).symm⟩⟩⟩

end RamanujanBound
