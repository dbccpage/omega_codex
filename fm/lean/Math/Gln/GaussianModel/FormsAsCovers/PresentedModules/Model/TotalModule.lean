import Gln.GaussianModel.FormsAsCovers.PresentedModules.Model.Subquotients
import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.Main
import Gln.GaussianModel.Ramanujan.LengthCategory.CompleteLattice
import Gln.GaussianModel.Foundations.Flag.CompleteLattice

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Language.Model
open CategoryTheory.Limits hiding span
open CategoryTheory RamanujanBound RamanujanBound.OfObject GaussianFoundations FormsAsCovers.Tuples FormsAsCovers.GenericFibreTheory FormsAsCovers.GenericFibreTheory.Rational
open NullSerreQuotient (Q out)
attribute [local instance] Abelian.hasFiniteBiproducts

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] (𝒜 : G → S) [GradedRing 𝒜] {J : Type} [Fintype J] (d : J → G)

section
variable (C : Type*) [Category C] [Abelian C]

abbrev total : GrMod 𝒜 C ⥤ C where
  obj M := ⨁ fun a => M.obj (d a)
  map f := biproduct.map fun _ => f.app _

instance : (total 𝒜 d C).Additive where

variable {𝒜 C} in
def letter (M : GrMod 𝒜 C) (x : J × J × B) : (total 𝒜 d C).obj M ⟶ (total 𝒜 d C).obj M :=
  biproduct.π _ x.1 ≫ M.act _ _ x.2.2 ≫ biproduct.ι (fun a => M.obj (d a)) x.2.1

variable {𝒜 C} in
@[reassoc] theorem map_letter {M N : GrMod 𝒜 C} (f : M ⟶ N) (x) : (total 𝒜 d C).map f ≫ letter d N x = letter d M x ≫ (total 𝒜 d C).map f := by
  simp [letter, reassoc_of% f.comm]

variable [Length C]

instance : (total 𝒜 d C).PreservesHomology := Functor.preservesHomology_of_map_exact _ fun T h => (exact_iff_len _).2 <| by
  change len (⨁ fun a => T.X₂.obj (d a)) = RamanujanBound.rank (biproduct.map fun a => T.f.app (d a)) + RamanujanBound.rank (biproduct.map fun a => T.g.app (d a))
  rw [len_biproduct, rank_biproduct_map, rank_biproduct_map, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => len_of_exact ((GrMod.exact_iff _).1 h (d a))

instance : PreservesFiniteLimits (total 𝒜 d C) := Functor.preservesFiniteLimits_of_preservesHomology _
instance : PreservesFiniteColimits (total 𝒜 d C) := Functor.preservesFiniteColimits_of_preservesHomology _
instance : Scales (ofRows 𝒜 d C ⋙ total 𝒜 d C) 1 := ⟨fun _ => (len_biproduct _).trans (one_mul _).symm⟩

abbrev totalOf : Modules 𝒜 d C ⥤ C := NullSerreQuotient.lift (ofRows 𝒜 d C ⋙ total 𝒜 d C) fun X z => isZero_of_len (by rw [len_obj (_ ⋙ _), z, mul_zero])

def letterOf (x : J × J × B) : totalOf 𝒜 d C ⟶ totalOf 𝒜 d C :=
  NullSerreQuotient.natTrans ⟨fun M => letter d ((ofRows 𝒜 d C).obj M) x, fun _ _ f => by
    simp only [Functor.comp_map, NullSerreQuotient.lift_map]; exact map_letter d ((ofRows 𝒜 d C).map f) x⟩

variable {𝒜 C d}

theorem totalOf_map {M N : GrMod 𝒜 C} (m : M ⟶ N) : (totalOf 𝒜 d C).map ((toModules 𝒜 d C).map m) = (total 𝒜 d C).map m := NullSerreQuotient.lift_map ..

def under (M : Modules 𝒜 d C) : GrMod 𝒜 C := (ofRows 𝒜 d C).obj (out M)

theorem letterOf_app (x) (M : Modules 𝒜 d C) : (letterOf 𝒜 d C x).app M = letter d (under M) x := NullSerreQuotient.natTrans_app _ (out M)

variable [CauchyComplete C]

theorem exists_kernel {ι : Type} {X Y : C} (g : ι → (X ⟶ Y)) : ∃ K : Subobject X, ∀ {Z} (f : Z ⟶ X), K.Factors f ↔ ∀ i, f ≫ g i = 0 := by
  obtain ⟨K, h⟩ : ∃ K, IsGLB (.range fun i => kernelSubobject (g i)) K := (Flag.exists_tendsto_finset_inf fun i => kernelSubobject (g i)).imp fun K t =>
    ⟨Set.forall_mem_range.2 fun i => le_of_tendsto t ((Filter.eventually_ge_atTop {i}).mono fun s m => Finset.inf_le (s := s) (f := fun i => kernelSubobject (g i)) (Finset.singleton_subset_iff.1 m)),
      fun _ l => ge_of_tendsto' t fun s => Finset.le_inf (s := s) (f := fun i => kernelSubobject (g i)) fun i _ => l ⟨i, rfl⟩⟩
  have k {Z} (f : Z ⟶ X) (K : Subobject X) : K.Factors f ↔ imageSubobject f ≤ K :=
    ⟨fun h => imageSubobject_le _ _ (K.factorThru_arrow f h), fun l => Subobject.factors_of_le _ l (by simpa using imageSubobject_factors_comp_self (f := f) (𝟙 _))⟩
  exact ⟨K, fun f => by simp only [← kernelSubobject_factors_iff, k, le_isGLB_iff h, mem_lowerBounds, Set.forall_mem_range]⟩

theorem exists_largest (M : GrMod 𝒜 C) {Y : C} (q : ∀ a, M.obj (d a) ⟶ Y) : ∃ (P : GrMod 𝒜 C) (m : P ⟶ M), ∀ {b Z} (f : Z ⟶ M.obj b),
    (∃ u, u ≫ m.app b = f) ↔ ∀ a x, f ≫ M.act b (d a) x ≫ q a = 0 := by
  choose K h using fun b => exists_kernel fun i : J × B => M.act b (d i.1) i.2 ≫ q i.1
  have z (b a x) := (h b _).1 (K b).factors_self (a, x)
  have k (a b x) (m : x ∈ 𝒜 (b - a)) : (K b).Factors ((K a).arrow ≫ M.act a b x) := (h ..).2 fun i => by
    rw [Category.assoc, reassoc_of% M.act_comp m]; exact z a i.1 (i.2 * x)
  refine ⟨.mk' (K ·) (fun a b x m => (K b).factorThru _ (k a b x m)) (by intros; ext; simp) (by intros; ext; simp [M.act_one])
    (fun _ _ _ _ _ m _ _ => by ext; simp [M.act_comp m]), GrMod.homMk (fun b => (K b).arrow) fun a b x m => by rw [GrMod.mk'_act m]; simp, fun {b _} f => ?_⟩
  exact ⟨by rintro ⟨u, rfl⟩ a x; exact (Category.assoc ..).trans ((u ≫= z ..).trans comp_zero),
    fun e => ⟨_, (K b).factorThru_arrow f ((h ..).2 fun _ => e ..)⟩⟩

end

theorem isSub_of_keeps {𝒜 : G → S} [GradedRing 𝒜] {d : J → G} {C : Type} [SmallCategory C] [Abelian C] [Length C] [CauchyComplete C] {M : Modules 𝒜 d C}
    {X : (lin ((totalOf 𝒜 d C).obj M)).Sub Unit} (h : ∀ x, Keeps (op ((letterOf 𝒜 d C x).app M)) X) : IsSub (totalOf 𝒜 d C) X := by
  obtain ⟨A, f, rfl⟩ := exists_span X
  obtain ⟨P, m, k⟩ := exists_largest (under M) fun a => biproduct.ι (fun a => (under M).obj (d a)) a ≫ cokernel.π f
  refine ⟨(toModules 𝒜 d C).obj P, (toModules 𝒜 d C).map m, ?_⟩
  rw [totalOf_map]
  refine le_antisymm (span_le_iff.2 (biproduct.hom_ext' _ _ fun a => ?_)) ?_
  · exact (biproduct.ι_map_assoc (fun a => m.app (d a)) a (cokernel.π f)).trans (c := 0) (by simpa [GrMod.act_one] using (k (m.app (d a))).1 ⟨𝟙 _, by simp⟩ a 1) |>.trans comp_zero.symm
  choose u e using fun a => (k (f ≫ biproduct.π (fun a => (under M).obj (d a)) a)).2 fun b x => by
    simpa [Keeps, img_span, span_le_iff, letterOf_app, letter] using h (a, b, x)
  exact (span_comp_le (biproduct.lift u) _).trans_eq' (congrArg span (biproduct.hom_ext (f := fun a => (under M).obj (d a)) _ _ fun a => by
    rw [← e, Category.assoc]; exact (_ ≫= biproduct.map_π (fun a => m.app (d a)) a).trans (biproduct.lift_π_assoc u a _)))

end FormsAsCovers.Language.Model
