import Gln.GaussianModel.Ramanujan.Module.LargeCoefficients
import Gln.GaussianModel.Ramanujan.LengthCategory.Product
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.RingTheory.Finiteness.Basic

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits Function Submodule
open scoped ENNReal
variable {R : Type} [Ring R] [BigLength R]

section
variable {M N L : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L]

def moduleLength (R : Type) [Ring R] [BigLength R] (M : Type) [AddCommGroup M] [Module R M] : ℝ≥0∞ := elen (ModuleCat.of R M)

theorem objectLength_eq_moduleLength (M : ModuleCat.{0} R) : elen M = moduleLength R M := rfl
@[simp] theorem moduleLength_of_subsingleton [Subsingleton M] : moduleLength R M = 0 := elength_zero (ModuleCat.isZero_of_subsingleton _)

theorem moduleLength_eq_add_of_exact {f : L →ₗ[R] M} {g : M →ₗ[R] N} (e : Exact f g) (i : Injective f) (s : Surjective g) : moduleLength R M = moduleLength R L + moduleLength R N :=
  elength_add (.moduleCatMk f g e.linearMap_comp_eq_zero) (.mk' ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 e)
    ((ModuleCat.mono_iff_injective _).2 i) ((ModuleCat.epi_iff_surjective _).2 s))

theorem moduleLength_eq_add_quotient (A : Submodule R M) : moduleLength R M = moduleLength R A + moduleLength R (M ⧸ A) :=
  moduleLength_eq_add_of_exact (LinearMap.exact_subtype_mkQ A) A.injective_subtype A.mkQ_surjective

theorem moduleLength_le_of_injective (f : M →ₗ[R] N) (i : Injective f) : moduleLength R M ≤ moduleLength R N :=
  le_self_add.trans (moduleLength_eq_add_of_exact f.exact_map_mkQ_range i (mkQ_surjective _)).ge

theorem moduleLength_le_of_surjective (f : M →ₗ[R] N) (s : Surjective f) : moduleLength R N ≤ moduleLength R M :=
  le_add_self.trans (moduleLength_eq_add_of_exact f.exact_subtype_ker_map (injective_subtype _) s).ge

theorem moduleLength_congr (e : M ≃ₗ[R] N) : moduleLength R M = moduleLength R N :=
  (moduleLength_le_of_injective e.toLinearMap e.injective).antisymm (moduleLength_le_of_surjective e.toLinearMap e.surjective)

theorem moduleLength_submodule_le (A : Submodule R M) : moduleLength R A ≤ moduleLength R M := moduleLength_le_of_injective _ A.injective_subtype
theorem moduleLength_quotient_le (A : Submodule R M) : moduleLength R (M ⧸ A) ≤ moduleLength R M := moduleLength_le_of_surjective _ A.mkQ_surjective
theorem moduleLength_mono {A B : Submodule R M} (h : A ≤ B) : moduleLength R A ≤ moduleLength R B := moduleLength_le_of_injective _ (inclusion_injective h)
@[simp] theorem moduleLength_top : moduleLength R (⊤ : Submodule R M) = moduleLength R M := moduleLength_congr topEquiv

theorem moduleLength_eq_ker_add_range (f : M →ₗ[R] N) : moduleLength R M = moduleLength R f.ker + moduleLength R f.range := by
  rw [moduleLength_eq_add_quotient f.ker, moduleLength_congr f.quotKerEquivRange]

theorem moduleLength_range_le (f : M →ₗ[R] N) : moduleLength R f.range ≤ moduleLength R M := le_add_self.trans (moduleLength_eq_ker_add_range f).ge
theorem moduleLength_map_le (f : M →ₗ[R] N) (A : Submodule R M) : moduleLength R (A.map f) ≤ moduleLength R A := moduleLength_le_of_surjective _ (f.submoduleMap_surjective A)
@[simp] theorem moduleLength_prod : moduleLength R (M × N) = moduleLength R M + moduleLength R N := moduleLength_eq_add_of_exact Exact.inl_snd LinearMap.inl_injective LinearMap.snd_surjective

theorem moduleLength_sup_le (A B : Submodule R M) : moduleLength R ↥(A ⊔ B) ≤ moduleLength R A + moduleLength R B := by
  rw [sup_eq_range, ← moduleLength_prod]; exact moduleLength_range_le _

theorem moduleLength_le_of_fg {A : Submodule R M} {c : ℝ≥0∞} (h : ∀ B ≤ A, B.FG → moduleLength R B ≤ c) : moduleLength R A ≤ c :=
  (elength_le_iSup_fg (.of R A)).trans (iSup₂_le fun (B : Submodule R A) b =>
    (moduleLength_congr (A.equivSubtypeMap B)).trans_le (h _ (map_subtype_le A B) (b.map _)))

theorem moduleLength_iSup_of_directed {ι : Type*} {A : ι → Submodule R M} (d : Directed (· ≤ ·) A) : moduleLength R ↥(⨆ i, A i) = ⨆ i, moduleLength R (A i) := by
  cases isEmpty_or_nonempty ι
  · rw [iSup_of_empty]; simp
  refine le_antisymm (moduleLength_le_of_fg fun B l b => ?_) (iSup_le fun i => moduleLength_mono (le_iSup A i))
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := (fg_iff_compact B).1 b _ _ (Set.range_nonempty A) d.directedOn_range isLUB_iSup l
  exact le_iSup_of_le i (moduleLength_mono h)

theorem moduleLength_finsetSup_le {ι : Type*} (s : Finset ι) (A : ι → Submodule R M) : moduleLength R ↥(s.sup A) ≤ ∑ i ∈ s, moduleLength R (A i) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sup_empty]; simp
  | cons i s _ ih => rw [Finset.sup_cons, Finset.sum_cons]; exact (moduleLength_sup_le ..).trans (by gcongr)

theorem moduleLength_iSup_le {ι : Type*} (A : ι → Submodule R M) : moduleLength R ↥(⨆ i, A i) ≤ ∑' i, moduleLength R (A i) := by
  classical
  refine (moduleLength_mono (B := ⨆ s : Finset ι, s.sup A) (iSup_le fun i => le_iSup_of_le {i} (by simp))).trans ?_
  rw [moduleLength_iSup_of_directed (Monotone.directed_le fun _ _ => Finset.sup_mono)]
  exact iSup_le fun s => (moduleLength_finsetSup_le s A).trans (ENNReal.sum_le_tsum s)

section
variable {ι : Type} (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

theorem moduleLength_dfinsupp_le : moduleLength R (Π₀ i, M i) ≤ ∑' i, moduleLength R (M i) := by
  classical
  rw [← moduleLength_top, ← DFinsupp.iSup_range_lsingle]
  exact (moduleLength_iSup_le _).trans (ENNReal.tsum_le_tsum fun _ => moduleLength_range_le _)

theorem moduleLength_pi_le [Countable ι] : moduleLength R (∀ i, M i) ≤ ∑' i, moduleLength R (M i) := by
  obtain ⟨e, h⟩ := Countable.exists_injective_nat ι
  refine (moduleLength_le_of_injective (N := ∀ n, ∀ i : e ⁻¹' {n}, M i) (.pi fun _ => .pi fun i => .proj i.1)
    fun x y w => funext fun i => congr($w (e i) ⟨i, rfl⟩)).trans ((elength_pi_le fun n => .of R (∀ i : e ⁻¹' {n}, M i)).trans ?_)
  rw [← ENNReal.tsum_fiberwise _ e]
  refine ENNReal.tsum_le_tsum fun n => ?_
  have := ((Set.finite_singleton n).preimage h.injOn).fintype
  exact (moduleLength_congr DFinsupp.linearEquivFunOnFintype).ge.trans (moduleLength_dfinsupp_le _)
end
end

variable {W X Y Z : ModuleCat.{0} R}

theorem objectLength_congr (e : X ≅ Y) : elen X = elen Y := moduleLength_congr e.toLinearEquiv
theorem objectLength_le_of_mono (f : X ⟶ Y) [Mono f] : elen X ≤ elen Y := le_self_add.trans (elength_add _ (shortExact_cokernel f)).ge
theorem objectLength_le_of_epi (f : X ⟶ Y) [Epi f] : elen Y ≤ elen X := le_add_self.trans (elength_add _ (shortExact_kernel f)).ge
@[simp] theorem objectLength_biprod (X Y : ModuleCat.{0} R) : elen (X ⊞ Y) = elen X + elen Y := elength_add _ (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact

def erank (f : X ⟶ Y) : ℝ≥0∞ := moduleLength R f.hom.range

theorem imageLength_le_src (f : X ⟶ Y) : erank f ≤ elen X := moduleLength_range_le _
theorem imageLength_le_tgt (f : X ⟶ Y) : erank f ≤ elen Y := moduleLength_submodule_le _
theorem imageLength_comp_le_right (f : X ⟶ Y) (g : Y ⟶ Z) : erank (f ≫ g) ≤ erank g := moduleLength_mono (LinearMap.range_comp_le_range f.hom g.hom)
theorem imageLength_comp_le_left (f : X ⟶ Y) (g : Y ⟶ Z) : erank (f ≫ g) ≤ erank f := (moduleLength_mono (LinearMap.range_comp f.hom g.hom).le).trans (moduleLength_map_le ..)
theorem imageLength_add_le (f g : X ⟶ Y) : erank (f + g) ≤ erank f + erank g := (moduleLength_mono (LinearMap.range_add_le f.hom g.hom)).trans (moduleLength_sup_le ..)
@[simp] theorem imageLength_zero : erank (0 : X ⟶ Y) = 0 := by rw [erank, ModuleCat.hom_zero, LinearMap.range_zero]; simp
@[simp] theorem imageLength_neg (f : X ⟶ Y) : erank (-f) = erank f := by rw [erank, ModuleCat.hom_neg, LinearMap.range_neg, erank]
theorem imageLength_sub_le (f g : X ⟶ Y) : erank (f - g) ≤ erank f + erank g := by simpa [sub_eq_add_neg] using imageLength_add_le f (-g)

theorem imageLength_sum_le {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) : erank (∑ i ∈ s, f i) ≤ ∑ i ∈ s, erank (f i) :=
  Finset.le_sum_of_subadditive erank imageLength_zero.le imageLength_add_le s f

theorem imageLength_of_mono (f : X ⟶ Y) [h : Mono f] : erank f = elen X := (moduleLength_congr (.ofInjective _ ((ModuleCat.mono_iff_injective f).1 h))).symm
theorem imageLength_of_epi (f : X ⟶ Y) [Epi f] : erank f = elen Y := by rw [erank, ModuleCat.range_eq_top_of_epi]; exact moduleLength_top
@[simp] theorem imageLength_id (X : ModuleCat.{0} R) : erank (𝟙 X) = elen X := imageLength_of_mono _

@[simp] theorem imageLength_epi_comp (e : W ⟶ X) [Epi e] (f : X ⟶ Y) : erank (e ≫ f) = erank f := by
  rw [erank, ModuleCat.hom_comp, LinearMap.range_comp_of_range_eq_top _ (ModuleCat.range_eq_top_of_epi e), erank]

theorem erank_eq_objectLength {f : X ⟶ Z} (e : X ⟶ Y) (m : Y ⟶ Z) [Epi e] [Mono m] (w : e ≫ m = f) : erank f = elen Y := by
  rw [← w, imageLength_epi_comp, imageLength_of_mono]

@[simp] theorem objectLength_image (f : X ⟶ Y) : elen (image f) = erank f := (erank_eq_objectLength _ _ (image.fac f)).symm

@[simp] theorem imageLength_comp_mono (f : X ⟶ Y) (m : Y ⟶ Z) [Mono m] : erank (f ≫ m) = erank f :=
  (erank_eq_objectLength (factorThruImage f) (image.ι f ≫ m) (by simp)).trans (objectLength_image f)

theorem objectLength_of_exact {S : ShortComplex (ModuleCat.{0} R)} (h : S.Exact) : elen S.X₂ = erank S.f + erank S.g := by
  rw [erank, h.moduleCat_range_eq_ker]; exact moduleLength_eq_ker_add_range _

theorem objectLength_le_of_exact {S : ShortComplex (ModuleCat.{0} R)} (h : S.Exact) : elen S.X₂ ≤ elen S.X₁ + elen S.X₃ :=
  (objectLength_of_exact h).trans_le (add_le_add (imageLength_le_src _) (imageLength_le_tgt _))

theorem moduleLength_le_of_ker_le_range {M N L : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L]
    {f : L →ₗ[R] M} {g : M →ₗ[R] N} (h : g.ker ≤ f.range) : moduleLength R M ≤ moduleLength R L + moduleLength R N :=
  (moduleLength_eq_ker_add_range g).trans_le (add_le_add ((moduleLength_mono h).trans (moduleLength_range_le f)) (moduleLength_submodule_le _))

theorem elen_kernel_add_imageLength (f : X ⟶ Y) : elen (kernel f) + erank f = elen X := by
  rw [← imageLength_of_mono (kernel.ι f)]; exact (objectLength_of_exact (ShortComplex.exact_kernel f)).symm

theorem imageLength_add_cokernel (f : X ⟶ Y) : erank f + elen (cokernel f) = elen Y := by
  rw [← imageLength_of_epi (cokernel.π f)]; exact (objectLength_of_exact (ShortComplex.exact_cokernel f)).symm

theorem imageLength_add_elen_homology (S : ShortComplex (ModuleCat.{0} R)) : erank S.f + elen S.homology + erank S.g = elen S.X₂ := by
  rw [objectLength_congr S.homologyIsoCokernelLift, ← elen_kernel_add_imageLength S.g, ← imageLength_add_cokernel (kernel.lift S.g S.f S.zero),
    ← imageLength_comp_mono (kernel.lift ..) (kernel.ι _), kernel.lift_ι]

theorem objectLength_homology_le (S : ShortComplex (ModuleCat.{0} R)) : elen S.homology ≤ elen S.X₂ :=
  (le_add_self.trans le_self_add).trans (imageLength_add_elen_homology S).le

theorem imageLength_add_imageLength_le {f : X ⟶ Y} {g : Y ⟶ Z} (w : f ≫ g = 0) : erank f + erank g ≤ elen Y :=
  (add_le_add le_self_add le_rfl).trans (imageLength_add_elen_homology (.mk f g w)).le

omit [BigLength R] in
theorem iSup_range_of_isColimit {J : Type*} [Category J] {F : J ⥤ ModuleCat.{0} R} {c : Cocone F} (h : IsColimit c) :
    ⨆ j, (show F.obj j ⟶ c.pt from c.ι.app j).hom.range = ⊤ := by
  set A := ⨆ j, (show F.obj j ⟶ c.pt from c.ι.app j).hom.range
  have : (ModuleCat.ofHom A.mkQ : c.pt ⟶ _) = 0 := h.hom_ext fun j => by
    ext x; exact (Submodule.Quotient.mk_eq_zero A).2 (mem_iSup_of_mem j ⟨x, rfl⟩)
  exact eq_top_iff'.2 fun x => (Submodule.Quotient.mk_eq_zero A).1 congr($(this).hom x)

theorem objectLength_le_of_isColimit {J : Type*} [Category J] {F : J ⥤ ModuleCat.{0} R} {c : Cocone F} (h : IsColimit c) :
    elen c.pt ≤ ∑' j, elen (F.obj j) := by
  rw [objectLength_eq_moduleLength, ← moduleLength_top, ← iSup_range_of_isColimit h]
  exact (moduleLength_iSup_le _).trans (ENNReal.tsum_le_tsum fun _ => moduleLength_range_le _)

theorem objectLength_of_isColimit_filtered {J : Type*} [Category J] [IsFiltered J] {F : J ⥤ ModuleCat.{0} R} {c : Cocone F} (h : IsColimit c) :
    elen c.pt = ⨆ j, erank (c.ι.app j) := by
  rw [objectLength_eq_moduleLength, ← moduleLength_top, ← iSup_range_of_isColimit h]
  refine moduleLength_iSup_of_directed fun i j => ⟨IsFiltered.max i j, ?_, ?_⟩ <;> rintro _ ⟨x, rfl⟩
  · exact ⟨_, congr($(c.w (IsFiltered.leftToMax i j)).hom x)⟩
  · exact ⟨_, congr($(c.w (IsFiltered.rightToMax i j)).hom x)⟩

theorem objectLength_cofan_le {ι : Type*} {M : ι → ModuleCat.{0} R} {c : Cofan M} (h : IsColimit c) : elen c.pt ≤ ∑' i, elen (M i) :=
  (objectLength_le_of_isColimit h).trans (discreteEquiv.tsum_eq fun i => elen (M i)).le

theorem objectLength_sigma_le {ι : Type*} (M : ι → ModuleCat.{0} R) [HasCoproduct M] : elen (∐ M) ≤ ∑' i, elen (M i) := objectLength_cofan_le (colimit.isColimit _)

theorem objectLength_fan_le {ι : Type} [Countable ι] {M : ι → ModuleCat.{0} R} {c : Fan M} (h : IsLimit c) : elen c.pt ≤ ∑' i, elen (M i) :=
  (objectLength_congr (h.conePointUniqueUpToIso (ModuleCat.productConeIsLimit M))).trans_le (moduleLength_pi_le fun i => M i)

@[simp] theorem objectLength_biproduct {ι : Type} [Fintype ι] (M : ι → ModuleCat.{0} R) [HasBiproduct M] : elen (⨁ M) = ∑ i, elen (M i) := by
  classical
  have key (s : Finset ι) : ∀ {X} (f : ⨁ M ⟶ X), (∀ i ∈ s, ∃ g, f ≫ g = biproduct.π M i) → ∑ i ∈ s, elen (M i) ≤ elen X := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
      intro X f h
      obtain ⟨g, hg⟩ := h i (by simp)
      have := mono_of_mono_fac (show (biproduct.ι M i ≫ f) ≫ g = 𝟙 _ by simp [hg])
      rw [Finset.sum_cons, ← imageLength_add_cokernel (biproduct.ι M i ≫ f), imageLength_of_mono]
      refine add_le_add le_rfl (ih (f ≫ cokernel.π _) fun j hj => ?_)
      obtain ⟨k, hk⟩ := h j (by simp [hj])
      exact ⟨cokernel.desc _ k (by simp [hk, biproduct.ι_π_ne _ (ne_of_mem_of_not_mem hj hi).symm]), by simp [hk]⟩
  exact le_antisymm ((objectLength_cofan_le (biproduct.isColimit M)).trans (tsum_fintype _).le) (key _ (𝟙 _) (by simp))

namespace BigLength
variable (R)

def null : ObjectProperty (ModuleCat.{0} R) := fun M => elen M = 0
def finite : ObjectProperty (ModuleCat.{0} R) := fun M => elen M < ⊤

instance : (null R).IsSerreClass where
  exists_zero := ⟨_, isZero_zero _, elength_zero (isZero_zero _)⟩
  prop_of_mono f _ h := nonpos_iff_eq_zero.1 ((objectLength_le_of_mono f).trans h.le)
  prop_of_epi f _ h := nonpos_iff_eq_zero.1 ((objectLength_le_of_epi f).trans h.le)
  prop_X₂_of_shortExact {S} h (a : elen _ = 0) (b : elen _ = 0) := (elength_add S h).trans (by rw [a, b, add_zero])

instance : (finite R).IsSerreClass where
  exists_zero := ⟨_, isZero_zero _, (elength_zero (isZero_zero _)).trans_lt ENNReal.zero_lt_top⟩
  prop_of_mono f _ := (objectLength_le_of_mono f).trans_lt
  prop_of_epi f _ := (objectLength_le_of_epi f).trans_lt
  prop_X₂_of_shortExact {S} h a b := (elength_add S h).trans_lt (ENNReal.add_lt_top.2 ⟨a, b⟩)

instance : SemiLength (finite R).FullSubcategory where
  len M := (elen M.obj).toReal
  len_nonneg _ := ENNReal.toReal_nonneg
  len_add S h := (congrArg _ (elength_add _ (h.map_of_exact (finite R).ι))).trans (ENNReal.toReal_add S.X₁.2.ne S.X₃.2.ne)

variable {R}
theorem len_eq (M : (finite R).FullSubcategory) : len M = (elen M.obj).toReal := rfl

theorem rank_eq {M N : (finite R).FullSubcategory} (f : M ⟶ N) : rank f = (erank f.hom).toReal :=
  congrArg ENNReal.toReal (erank_eq_objectLength (f := (finite R).ι.map f) ((finite R).ι.map (factorThruImage f)) ((finite R).ι.map (image.ι f))
    (by rw [← Functor.map_comp, image.fac])).symm

end BigLength

open scoped ModuleCat.Algebra in
structure Enlargement {K : Type} [Field K] (C : LenCat K) : Type 1 where
  R : Type
  [ring : Ring R]
  [algebra : Algebra K R]
  [big : BigLength R]
  F : C ⥤ ModuleCat.{0} R
  [additive : F.Additive]
  [linear : F.Linear K]
  [leftExact : PreservesFiniteLimits F]
  [rightExact : PreservesFiniteColimits F]
  elen_obj (X : C) : elen (F.obj X) = .ofReal (len X)

namespace Enlargement
attribute [instance] ring algebra big additive linear leftExact rightExact
variable {K : Type} [Field K] {C : LenCat K} (E : Enlargement C)

theorem erank_map {X Y : C} (f : X ⟶ Y) : erank (E.F.map f) = .ofReal (rank f) :=
  (erank_eq_objectLength (E.F.map (factorThruImage f)) (E.F.map (image.ι f)) (by rw [← Functor.map_comp, image.fac])).trans (E.elen_obj _)

instance : E.F.Faithful := ⟨fun {_ _ f g} h =>
  sub_eq_zero.1 (rank_eq_zero_iff.1 (le_antisymm (by simpa [h] using (E.erank_map (f - g)).symm) (rank_nonneg _)))⟩

end Enlargement
end RamanujanBound
