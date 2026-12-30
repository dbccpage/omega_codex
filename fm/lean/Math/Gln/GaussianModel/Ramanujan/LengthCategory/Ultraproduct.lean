import Gln.GaussianModel.Ramanujan.LengthCategory.NullQuotient
import Gln.GaussianModel.Ramanujan.LengthCategory.Product
import Gln.GaussianModel.Ramanujan.LengthCategory.Homology

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits Filter Topology
universe v u v' u' w
variable {ι : Type w} (𝒰 : Ultrafilter ι) (C : ι → Type u) [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)] [∀ i, SemiLength (C i)]

def isBdd : ObjectProperty (∀ i, C i) := fun X => ∃ c, ∀ᶠ i in 𝒰, len (X i) ≤ c

instance : (isBdd 𝒰 C).IsSerreClass where
  exists_zero := ⟨_, isZero_zero _, 0, .of_forall fun i => (len_of_isZero ((Pi.eval C i).map_isZero (isZero_zero _))).le⟩
  prop_of_mono f _ := fun ⟨c, h⟩ => ⟨c, h.mono fun i => (len_le_of_mono ((Pi.eval C i).map f)).trans⟩
  prop_of_epi f _ := fun ⟨c, h⟩ => ⟨c, h.mono fun i => (len_le_of_epi ((Pi.eval C i).map f)).trans⟩
  prop_X₂_of_shortExact h := fun ⟨a, ha⟩ ⟨b, hb⟩ =>
    ⟨a + b, (ha.and hb).mono fun i l => (len_add _ (h.map_of_exact (Pi.eval C i))).trans_le (add_le_add l.1 l.2)⟩

abbrev BddFamily := (isBdd 𝒰 C).FullSubcategory

variable {𝒰 C}

theorem isBdd_of_le {X : ∀ i, C i} {c : ℝ} (h : ∀ i, len (X i) ≤ c) : isBdd 𝒰 C X := ⟨c, .of_forall h⟩

theorem isBdd_of_tendsto {X : ∀ i, C i} {c : ℝ} (h : Tendsto (fun i => len (X i)) 𝒰 (𝓝 c)) : isBdd 𝒰 C X :=
  ⟨c + 1, h.eventually_le_const (lt_add_one c)⟩

theorem isBdd.tendsto {X : ∀ i, C i} (h : isBdd 𝒰 C X) : Tendsto (fun i => len (X i)) 𝒰 (𝓝 (limUnder 𝒰 fun i => len (X i))) := by
  obtain ⟨c, h⟩ := h
  obtain ⟨l, -, hl⟩ := (isCompact_Icc (a := 0) (b := c)).ultrafilter_le_nhds' (𝒰.map fun i => len (X i))
    (h.mono fun _ l => ⟨len_nonneg _, l⟩)
  exact tendsto_nhds_limUnder ⟨l, hl⟩

variable {A : Type*} [Category A] {K : Type*} [Ring K] [∀ i, Linear K (C i)]

namespace BddFamily

variable (𝒰 C) in
@[reducible] def eval (i : ι) : BddFamily 𝒰 C ⥤ C i where
  obj X := X.obj i
  map f := f.hom i

instance (i : ι) : (eval 𝒰 C i).Additive := ⟨rfl⟩
instance (i : ι) : (eval 𝒰 C i).Linear K := ⟨fun _ _ => rfl⟩
instance (i : ι) : PreservesFiniteLimits (eval 𝒰 C i) := comp_preservesFiniteLimits (isBdd 𝒰 C).ι (Pi.eval C i)
instance (i : ι) : PreservesFiniteColimits (eval 𝒰 C i) := comp_preservesFiniteColimits (isBdd 𝒰 C).ι (Pi.eval C i)

instance : SemiLength (BddFamily 𝒰 C) where
  len X := limUnder (𝒰 : Filter ι) fun i => len (X.obj i)
  len_nonneg X := ge_of_tendsto' (isBdd.tendsto X.2) fun _ => len_nonneg _
  len_add S h := tendsto_nhds_unique (isBdd.tendsto S.X₂.2)
    (((isBdd.tendsto S.X₁.2).add (isBdd.tendsto S.X₃.2)).congr fun i => (len_add _ (h.map_of_exact (eval 𝒰 C i))).symm)

variable {X Y : BddFamily 𝒰 C}

theorem tendsto_len (X : BddFamily 𝒰 C) : Tendsto (fun i => len (X.obj i)) 𝒰 (𝓝 (len X)) := isBdd.tendsto X.2

theorem tendsto_rank (f : X ⟶ Y) : Tendsto (fun i => rank (f.hom i)) 𝒰 (𝓝 (rank f)) :=
  (tendsto_len (image f)).congr fun i => (rank_map_eq_len (eval 𝒰 C i) f).symm

theorem rank_eq_zero_iff {f : X ⟶ Y} : rank f = 0 ↔ Tendsto (fun i => rank (f.hom i)) 𝒰 (𝓝 0) :=
  ⟨fun h => h ▸ tendsto_rank f, tendsto_nhds_unique (tendsto_rank f)⟩

abbrev homMk (f : ∀ i, X.obj i ⟶ Y.obj i) : X ⟶ Y := ObjectProperty.homMk f
@[ext] theorem hom_ext {f g : X ⟶ Y} (h : ∀ i, f.hom i = g.hom i) : f = g := ObjectProperty.hom_ext _ (funext h)

theorem isZero_iff : IsZero X ↔ ∀ i, IsZero (X.obj i) :=
  ⟨fun h i => (eval 𝒰 C i).map_isZero h, fun h => (IsZero.iff_id_eq_zero _).2 (hom_ext fun i => (h i).eq_of_src ..)⟩

theorem exact_iff (S : ShortComplex (BddFamily 𝒰 C)) : S.Exact ↔ ∀ i, (S.map (eval 𝒰 C i)).Exact := by
  simp only [ShortComplex.exact_iff_isZero_homology, isZero_iff]
  exact forall_congr' fun i => (S.mapHomologyIso (eval 𝒰 C i)).symm.isZero_iff

variable (𝒰) (G : ∀ i, A ⥤ C i) (h : ∀ X, isBdd 𝒰 C fun i => (G i).obj X)

@[reducible] def lift : A ⥤ BddFamily 𝒰 C where
  obj X := ⟨fun i => (G i).obj X, h X⟩
  map f := homMk fun i => (G i).map f
  map_id X := hom_ext fun i => (G i).map_id X
  map_comp f g := hom_ext fun i => (G i).map_comp f g

theorem lift_comp_eval (i : ι) : lift 𝒰 G h ⋙ eval 𝒰 C i = G i := rfl

instance [Preadditive A] [∀ i, (G i).Additive] : (lift 𝒰 G h).Additive := ⟨hom_ext fun i => (G i).map_add⟩
instance [Preadditive A] [Linear K A] [∀ i, (G i).Linear K] : (lift 𝒰 G h).Linear K := ⟨fun _ _ => hom_ext fun i => (G i).map_smul ..⟩

instance [∀ i, PreservesFiniteLimits (G i)] : PreservesFiniteLimits (lift 𝒰 G h) :=
  have : PreservesFiniteLimits (lift 𝒰 G h ⋙ (isBdd 𝒰 C).ι) := (inferInstance : PreservesFiniteLimits (Functor.pi' G))
  preservesFiniteLimits_of_reflects_of_preserves _ (isBdd 𝒰 C).ι

instance [∀ i, PreservesFiniteColimits (G i)] : PreservesFiniteColimits (lift 𝒰 G h) :=
  have : PreservesFiniteColimits (lift 𝒰 G h ⋙ (isBdd 𝒰 C).ι) := (inferInstance : PreservesFiniteColimits (Functor.pi' G))
  preservesFiniteColimits_of_reflects_of_preserves _ (isBdd 𝒰 C).ι

end BddFamily

variable (𝒰 C) in
abbrev Ultra := NullSerreQuotient (BddFamily 𝒰 C)

namespace Ultra
open NullSerreQuotient (Q)
variable {X Y : BddFamily 𝒰 C}

theorem isZero_iff : IsZero ((Q _).obj X) ↔ Tendsto (fun i => len (X.obj i)) 𝒰 (𝓝 0) :=
  NullSerreQuotient.isZero_obj_iff.trans ⟨fun h => h ▸ X.tendsto_len, tendsto_nhds_unique X.tendsto_len⟩

theorem map_eq_zero_iff {f : X ⟶ Y} : (Q _).map f = 0 ↔ Tendsto (fun i => rank (f.hom i)) 𝒰 (𝓝 0) :=
  NullSerreQuotient.map_eq_zero_iff.trans BddFamily.rank_eq_zero_iff

theorem map_eq_iff {f g : X ⟶ Y} : (Q _).map f = (Q _).map g ↔ Tendsto (fun i => rank (f.hom i - g.hom i)) 𝒰 (𝓝 0) :=
  NullSerreQuotient.map_eq_iff.trans BddFamily.rank_eq_zero_iff

theorem tendsto_isoError (f : X ⟶ Y) : Tendsto (fun i => isoError (f.hom i)) 𝒰 (𝓝 (isoError ((Q _).map f))) := by
  simpa only [isoError_eq, NullSerreQuotient.len_obj, NullSerreQuotient.rank_map] using (X.tendsto_len.add Y.tendsto_len).sub ((BddFamily.tendsto_rank f).const_mul 2)

theorem isIso_iff {f : X ⟶ Y} : IsIso ((Q _).map f) ↔ Tendsto (fun i => isoError (f.hom i)) 𝒰 (𝓝 0) :=
  isoError_eq_zero_iff.symm.trans ⟨fun h => h ▸ tendsto_isoError f, tendsto_nhds_unique (tendsto_isoError f)⟩

theorem tendsto_homology (S : ShortComplex (BddFamily 𝒰 C)) :
    Tendsto (fun i => len (S.map (BddFamily.eval 𝒰 C i)).homology) 𝒰 (𝓝 (len (S.map (Q _)).homology)) := by
  rw [len_homology_map, one_mul]
  exact (BddFamily.tendsto_len S.homology).congr fun i => (len_congr (S.mapHomologyIso (BddFamily.eval 𝒰 C i))).symm

theorem exact_iff (S : ShortComplex (BddFamily 𝒰 C)) :
    (S.map (Q _)).Exact ↔ Tendsto (fun i => len (S.map (BddFamily.eval 𝒰 C i)).homology) 𝒰 (𝓝 0) := by
  rw [ShortComplex.exact_iff_isZero_homology, ← len_eq_zero_iff]
  exact ⟨fun h => h ▸ tendsto_homology S, tendsto_nhds_unique (tendsto_homology S)⟩

section
variable (𝒰) (G : ∀ i, A ⥤ C i) (h : ∀ X, isBdd 𝒰 C fun i => (G i).obj X) {X Y : A}

abbrev lim : A ⥤ Ultra 𝒰 C := BddFamily.lift 𝒰 G h ⋙ Q _

instance [∀ i, PreservesFiniteLimits (G i)] : PreservesFiniteLimits (lim 𝒰 G h) := comp_preservesFiniteLimits ..
instance [∀ i, PreservesFiniteColimits (G i)] : PreservesFiniteColimits (lim 𝒰 G h) := comp_preservesFiniteColimits ..

theorem len_lim (X : A) : Tendsto (fun i => len ((G i).obj X)) 𝒰 (𝓝 (len ((lim 𝒰 G h).obj X))) :=
  BddFamily.tendsto_len ((BddFamily.lift 𝒰 G h).obj X)

theorem rank_lim (f : X ⟶ Y) : Tendsto (fun i => rank ((G i).map f)) 𝒰 (𝓝 (rank ((lim 𝒰 G h).map f))) :=
  NullSerreQuotient.rank_map ((BddFamily.lift 𝒰 G h).map f) ▸ BddFamily.tendsto_rank ((BddFamily.lift 𝒰 G h).map f)

theorem lim_map_eq_iff {f g : X ⟶ Y} :
    (lim 𝒰 G h).map f = (lim 𝒰 G h).map g ↔ Tendsto (fun i => rank ((G i).map f - (G i).map g)) 𝒰 (𝓝 0) := map_eq_iff

theorem isIso_lim_iff {f : X ⟶ Y} : IsIso ((lim 𝒰 G h).map f) ↔ Tendsto (fun i => isoError ((G i).map f)) 𝒰 (𝓝 0) := isIso_iff

@[simps] def limNat {G' : ∀ i, A ⥤ C i} (h' : ∀ X, isBdd 𝒰 C fun i => (G' i).obj X) (τ : ∀ i X, (G i).obj X ⟶ (G' i).obj X)
    (n : ∀ {X Y} (f : X ⟶ Y), Tendsto (fun i => rank ((G i).map f ≫ τ i Y - τ i X ≫ (G' i).map f)) 𝒰 (𝓝 0)) : lim 𝒰 G h ⟶ lim 𝒰 G' h' where
  app X := (Q _).map (BddFamily.homMk fun i => τ i X)
  naturality _ _ f := by rw [Functor.comp_map, Functor.comp_map, ← Functor.map_comp, ← Functor.map_comp, map_eq_iff]; exact n f

variable [Preadditive A] [∀ i, (G i).Additive]

theorem homology_lim (S : ShortComplex A) : Tendsto (fun i => len (S.map (G i)).homology) 𝒰 (𝓝 (len (S.map (lim 𝒰 G h)).homology)) :=
  tendsto_homology (S.map (BddFamily.lift 𝒰 G h))

theorem exact_lim_iff (S : ShortComplex A) : (S.map (lim 𝒰 G h)).Exact ↔ Tendsto (fun i => len (S.map (G i)).homology) 𝒰 (𝓝 0) :=
  exact_iff (S.map (BddFamily.lift 𝒰 G h))

theorem exactAt_lim_iff {κ : Type*} {s : ComplexShape κ} (E : HomologicalComplex A s) (j : κ) :
    (((lim 𝒰 G h).mapHomologicalComplex s).obj E).ExactAt j ↔
      Tendsto (fun i => len ((((G i).mapHomologicalComplex s).obj E).homology j)) 𝒰 (𝓝 0) := exact_lim_iff 𝒰 G h (E.sc j)
end
end Ultra

namespace LenFunctor
variable [Abelian A] [SemiLength A] [Linear K A] {c : ι → ℝ} {d : ℝ} {D : ι → Type u'} [∀ i, Category.{v'} (D i)] [∀ i, Abelian (D i)]
  [∀ i, SemiLength (D i)] [∀ i, Linear K (D i)] (𝒰)

abbrev toFamily (G : ∀ i, LenFunctor K A (C i) (c i)) (t : Tendsto c 𝒰 (𝓝 d)) : LenFunctor K A (BddFamily 𝒰 C) d :=
  haveI l (X : A) : Tendsto (fun i => len ((G i).obj X)) 𝒰 (𝓝 (d * len X)) := (t.mul_const _).congr fun i => (len_obj (G i).toFunctor X).symm
  { toFunctor := BddFamily.lift 𝒰 (fun i => (G i).toFunctor) fun X => isBdd_of_tendsto (l X)
    scales := ⟨fun X => (l X).limUnder_eq⟩ }

abbrev ulim (G : ∀ i, LenFunctor K A (C i) (c i)) (t : Tendsto c 𝒰 (𝓝 d)) : LenFunctor K A (Ultra 𝒰 C) d :=
  (toFamily 𝒰 G t).trans (NullSerreQuotient.functor K (BddFamily 𝒰 C))

abbrev const (K : Type*) [Ring K] (A : Type*) [Category A] [Abelian A] [SemiLength A] [Linear K A] :
    LenFunctor K A (Ultra 𝒰 fun _ => A) 1 := ulim 𝒰 (fun _ => .id K A) tendsto_const_nhds

abbrev family (F : ∀ i, LenFunctor K (C i) (D i) (c i)) (t : Tendsto c 𝒰 (𝓝 d)) : LenFunctor K (BddFamily 𝒰 C) (BddFamily 𝒰 D) d :=
  haveI l (X : BddFamily 𝒰 C) : Tendsto (fun i => len ((F i).obj (X.obj i))) 𝒰 (𝓝 (d * len X)) :=
    (t.mul X.tendsto_len).congr fun i => (len_obj (F i).toFunctor _).symm
  haveI _l (i : ι) := comp_preservesFiniteLimits (BddFamily.eval 𝒰 C i) (F i).toFunctor
  haveI _r (i : ι) := comp_preservesFiniteColimits (BddFamily.eval 𝒰 C i) (F i).toFunctor
  { toFunctor := BddFamily.lift 𝒰 (fun i => BddFamily.eval 𝒰 C i ⋙ (F i).toFunctor) fun X => isBdd_of_tendsto (l X)
    scales := ⟨fun X => (l X).limUnder_eq⟩ }

abbrev ultra (F : ∀ i, LenFunctor K (C i) (D i) (c i)) (t : Tendsto c 𝒰 (𝓝 d)) : LenFunctor K (Ultra 𝒰 C) (Ultra 𝒰 D) d :=
  (family 𝒰 F t).neglect

end LenFunctor

abbrev LenCat.ultra {K : Type} [Field K] {ι : Type} (𝒰 : Ultrafilter ι) (C : ι → LenCat K) : LenCat K := .of (Ultra 𝒰 fun i => C i)

end RamanujanBound
