import Gln.GaussianModel.Ramanujan.LengthCategory.Basic
import Gln.GaussianModel.Ramanujan.LengthCategory.ModuleEmbedding

noncomputable section

namespace RamanujanBound.Lift
open CategoryTheory Limits

variable {A C D : Type*} [Category A] [Category C] [Abelian C] [Category D] [Abelian D] {W X Y Z X' Y' Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z}

def Exact (f : X ⟶ Y) (g : Y ⟶ Z) : Prop := ∃ w, (ShortComplex.mk f g w).Exact

structure Short (f : X ⟶ Y) (g : Y ⟶ Z) : Prop where
  mono : Mono f
  exact : Exact f g
  epi : Epi g

def Resolves (m : ℕ) {X : ℕ → C} (d : ∀ j, X j ⟶ X (j + 1)) : Prop := Mono (d 0) ∧ ∀ j < m, Exact (d j) (d (j + 1))

theorem Exact.zero (h : Exact f g) : f ≫ g = 0 := h.1
theorem Short.zero (h : Short f g) : f ≫ g = 0 := h.exact.1
theorem Short.shortExact (h : Short f g) : (ShortComplex.mk f g h.zero).ShortExact := .mk' h.exact.2 h.mono h.epi
theorem short_of {S : ShortComplex C} (h : S.ShortExact) : Short S.f S.g := ⟨h.mono_f, ⟨_, h.exact⟩, h.epi_g⟩
theorem Short.len [SemiLength C] (h : Short f g) : len Y = len X + len Z := len_add _ h.shortExact

theorem Short.map (h : Short f g) (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    Short (F.map f) (F.map g) := short_of (h.shortExact.map_of_exact F)

theorem Exact.map (h : Exact f g) (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    Exact (F.map f) (F.map g) := ⟨_, h.2.map F⟩

theorem Resolves.map {m : ℕ} {X : ℕ → C} {d : ∀ j, X j ⟶ X (j + 1)} (h : Resolves m d) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] : Resolves m (X := fun j => F.obj (X j)) fun j => F.map (d j) :=
  have := h.1
  ⟨F.map_mono _, fun j l => (h.2 j l).map F⟩

abbrev el (f : X ⟶ Y) : (elements ℤ C).obj X →+ (elements ℤ C).obj Y := ((elements ℤ C).map f).hom.toAddMonoidHom

theorem elementMap_comp₃ (f : X ⟶ Y) (g : Y ⟶ Z) (x) : el (f ≫ g) x = el g (el f x) := by simp [el]
theorem elementMap_zero₂ (x) : el (0 : X ⟶ Y) x = 0 := by simp [el]
theorem mono_iff_elementMap : Mono f ↔ ∀ x, el f x = 0 → x = 0 := (mono_iff_elements (elements ℤ C) f).trans (injective_iff_map_eq_zero (el f))
theorem epi_iff_elementMap : Epi f ↔ ∀ y, ∃ x, el f x = y := epi_iff_elements (elements ℤ C) f
theorem el_injective_of_mono (h : Mono f) : Function.Injective (el f) := (mono_iff_elements (elements ℤ C) f).1 h

theorem exact_iff_elementMap : Exact f g ↔ ∀ y, el g y = 0 ↔ ∃ x, el f x = y :=
  ⟨fun h => (exact_iff_elements (elements ℤ C) _).1 h.2, fun h => ⟨hom_ext_elements (elements ℤ C) fun x =>
    (elementMap_comp₃ f g x).trans (((h _).2 ⟨x, rfl⟩).trans (elementMap_zero₂ x).symm), (exact_iff_elements (elements ℤ C) _).2 h⟩⟩

theorem exact_congr (e : W ⟶ X) (m : Z ⟶ Z') [he : Epi e] [hm : Mono m] : Exact (e ≫ f) (g ≫ m) ↔ Exact f g := by
  simp only [exact_iff_elementMap, elementMap_comp₃, map_eq_zero_iff _ (el_injective_of_mono hm)]
  exact forall_congr' fun y => iff_congr .rfl (Function.Surjective.exists (epi_iff_elementMap.1 he) (p := fun x => el f x = y)).symm

theorem Exact.of_iso (h : Exact f g) {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z') [IsIso a] [IsIso b] [IsIso c]
    (u : a ≫ f' = f ≫ b) (v : b ≫ g' = g ≫ c) : Exact f' g' :=
  ⟨by simp [← cancel_epi a, reassoc_of% u, v, reassoc_of% h.zero],
    ShortComplex.exact_of_iso (ShortComplex.isoMk (S₁ := .mk f g h.zero) (asIso a) (asIso b) (asIso c) u v) h.2⟩

theorem Short.of_iso (h : Short f g) {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z') [IsIso a] [IsIso b] [IsIso c]
    (u : a ≫ f' = f ≫ b) (v : b ≫ g' = g ≫ c) : Short f' g' :=
  short_of (S := .mk f' g' (h.exact.of_iso a b c u v).zero)
    (ShortComplex.shortExact_of_iso (ShortComplex.isoMk (S₁ := .mk f g h.zero) (asIso a) (asIso b) (asIso c) u v) h.shortExact)

section
variable {F G H : A ⥤ C} {α : F ⟶ G} {β : G ⟶ H} {X Y Z : A} {f : X ⟶ Y} {g : Y ⟶ Z} (s : ∀ X, Short (α.app X) (β.app X))

theorem el_naturality (α : F ⟶ G) (f : X ⟶ Y) (x) : el (α.app Y) (el (F.map f) x) = el (G.map f) (el (α.app X) x) := by
  rw [← elementMap_comp₃, α.naturality, elementMap_comp₃]

include s

theorem nine₃ (a : Short (F.map f) (F.map g)) (b : Short (G.map f) (G.map g)) : Short (H.map f) (H.map g) := by
  have e X := exact_iff_elementMap.1 (s X).exact
  have o X := epi_iff_elementMap.1 (s X).epi
  have z X x := (e X _).2 ⟨x, rfl⟩
  have zb x := (exact_iff_elementMap.1 b.exact _).2 ⟨x, rfl⟩
  refine ⟨mono_iff_elementMap.2 fun x h => ?_, exact_iff_elementMap.2 fun y => ⟨fun h => ?_, ?_⟩, epi_iff_elementMap.2 fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := o _ x
    obtain ⟨y, hy⟩ := (e _ _).1 ((el_naturality ..).trans h)
    obtain ⟨w, rfl⟩ := (exact_iff_elementMap.1 a.exact y).1 (mono_iff_elementMap.1 (s _).mono _ (by rw [el_naturality, hy, zb]))
    rw [← el_injective_of_mono b.mono ((el_naturality ..).symm.trans hy), z]
  · obtain ⟨y, rfl⟩ := o _ y
    obtain ⟨w, hw⟩ := (e _ _).1 ((el_naturality ..).trans h)
    obtain ⟨w, rfl⟩ := epi_iff_elementMap.1 a.epi w
    obtain ⟨x, hx⟩ := (exact_iff_elementMap.1 b.exact (y - el (α.app Y) w)).1 (by rw [map_sub, ← el_naturality, hw, sub_self])
    exact ⟨el (β.app X) x, by rw [← el_naturality, hx, map_sub, z, sub_zero]⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := o _ x
    rw [← el_naturality, ← el_naturality, zb, map_zero]
  · obtain ⟨y, rfl⟩ := o _ y
    obtain ⟨y, rfl⟩ := epi_iff_elementMap.1 b.epi y
    exact ⟨_, (el_naturality ..).symm⟩

theorem nine₁ (b : Short (G.map f) (G.map g)) (c : Short (H.map f) (H.map g)) : Short (F.map f) (F.map g) := by
  have e X := exact_iff_elementMap.1 (s X).exact
  have i X := el_injective_of_mono (s X).mono
  have z X x := (e X _).2 ⟨x, rfl⟩
  have zb x := (exact_iff_elementMap.1 b.exact _).2 ⟨x, rfl⟩
  refine ⟨mono_iff_elementMap.2 fun x h => i _ (el_injective_of_mono b.mono ?_), exact_iff_elementMap.2 fun y => ⟨fun h => ?_, ?_⟩, epi_iff_elementMap.2 fun y => ?_⟩
  · simp only [← el_naturality, h, map_zero]
  · obtain ⟨x, hx⟩ := (exact_iff_elementMap.1 b.exact (el (α.app Y) y)).1 (by rw [← el_naturality, h, map_zero])
    obtain ⟨x, rfl⟩ := (e _ x).1 (mono_iff_elementMap.1 c.mono _ (by rw [← el_naturality, hx, z]))
    exact ⟨x, i _ ((el_naturality ..).trans hx)⟩
  · rintro ⟨x, rfl⟩
    exact i _ (by rw [el_naturality, el_naturality, zb, map_zero])
  · obtain ⟨w, hw⟩ := epi_iff_elementMap.1 b.epi (el (α.app Z) y)
    obtain ⟨x, hx⟩ := (exact_iff_elementMap.1 c.exact (el (β.app Y) w)).1 (by rw [← el_naturality, hw, z])
    obtain ⟨x, rfl⟩ := epi_iff_elementMap.1 (s X).epi x
    obtain ⟨v, hv⟩ := (e _ (w - el (G.map f) x)).1 (by rw [map_sub, el_naturality, hx, sub_self])
    exact ⟨v, i _ (by rw [el_naturality, hv, map_sub, zb, hw, sub_zero])⟩

theorem exact₂ (w : G.map f ≫ G.map g = 0) (a : Exact (F.map f) (F.map g)) (c : Exact (H.map f) (H.map g)) : Exact (G.map f) (G.map g) := by
  have zb x : el (G.map g) (el (G.map f) x) = 0 := by rw [← elementMap_comp₃, w, elementMap_zero₂]
  refine exact_iff_elementMap.2 fun y => ⟨fun h => ?_, fun ⟨x, h⟩ => h ▸ zb x⟩
  obtain ⟨x, hx⟩ := (exact_iff_elementMap.1 c (el (β.app Y) y)).1 (by rw [← el_naturality, h, map_zero])
  obtain ⟨x, rfl⟩ := epi_iff_elementMap.1 (s X).epi x
  obtain ⟨v, hv⟩ := (exact_iff_elementMap.1 (s _).exact (y - el (G.map f) x)).1 (by rw [map_sub, el_naturality, hx, sub_self])
  obtain ⟨u, rfl⟩ := (exact_iff_elementMap.1 a v).1 (mono_iff_elementMap.1 (s _).mono _ (by rw [el_naturality, hv, map_sub, h, zb, sub_zero]))
  exact ⟨el (α.app X) u + x, by rw [map_add, ← el_naturality, hv, sub_add_cancel]⟩

theorem mono₂ (a : Mono (F.map f)) (c : Mono (H.map f)) : Mono (G.map f) := mono_iff_elementMap.2 fun x h => by
  obtain ⟨x, rfl⟩ := (exact_iff_elementMap.1 (s _).exact x).1 (mono_iff_elementMap.1 c _ (by rw [← el_naturality, h, map_zero]))
  rw [mono_iff_elementMap.1 a x (mono_iff_elementMap.1 (s _).mono _ ((el_naturality ..).trans h)), map_zero]

theorem epi₂ (a : Epi (F.map f)) (c : Epi (H.map f)) : Epi (G.map f) := epi_iff_elementMap.2 fun y => by
  obtain ⟨x, hx⟩ := epi_iff_elementMap.1 c (el (β.app Y) y)
  obtain ⟨x, rfl⟩ := epi_iff_elementMap.1 (s X).epi x
  obtain ⟨v, hv⟩ := (exact_iff_elementMap.1 (s _).exact (y - el (G.map f) x)).1 (by rw [map_sub, el_naturality, hx, sub_self])
  obtain ⟨u, rfl⟩ := epi_iff_elementMap.1 a v
  exact ⟨el (α.app X) u + x, by rw [map_add, ← el_naturality, hv, sub_add_cancel]⟩

theorem short₂ (w : G.map f ≫ G.map g = 0) (a : Short (F.map f) (F.map g)) (c : Short (H.map f) (H.map g)) : Short (G.map f) (G.map g) :=
  ⟨mono₂ s a.mono c.mono, exact₂ s w a.exact c.exact, epi₂ s a.epi c.epi⟩

end

def Joint {ι : Type*} {D : ι → Type} [∀ i, SmallCategory (D i)] (F : ∀ i, C ⥤ D i) : Prop :=
  ∀ {X Y} {f g : X ⟶ Y}, (∀ i, (F i).map f = (F i).map g) → f = g

namespace Joint
variable {ι : Type*} {D : ι → Type} [∀ i, SmallCategory (D i)] [∀ i, Abelian (D i)] {F : ∀ i, C ⥤ D i} [∀ i, PreservesFiniteLimits (F i)]
  [∀ i, PreservesFiniteColimits (F i)] (j : Joint F)
include j

theorem mono (h : ∀ i, Mono ((F i).map f)) : Mono f := ⟨fun _ _ e => j fun i => (h i).1 _ _ (by simp only [← Functor.map_comp, e])⟩
theorem epi (h : ∀ i, Epi ((F i).map f)) : Epi f := ⟨fun _ _ e => j fun i => (h i).1 _ _ (by simp only [← Functor.map_comp, e])⟩

theorem exact (h : ∀ i, Exact ((F i).map f) ((F i).map g)) : Exact f g := by
  refine ⟨j fun i => by simpa using (h i).zero, ?_⟩
  rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
  refine j fun i => IsZero.eq_of_src (.of_iso ?_ (ShortComplex.mapHomologyIso _ (F i)).symm) ..
  exact (ShortComplex.exact_iff_isZero_homology _).1 (h i).2

theorem short (h : ∀ i, Short ((F i).map f) ((F i).map g)) : Short f g := ⟨mono j (h · |>.1), exact j (h · |>.2), epi j (h · |>.3)⟩

theorem resolves {m : ℕ} {X : ℕ → C} {d : ∀ j, X j ⟶ X (j + 1)}
    (h : ∀ i, Resolves m (X := fun j => (F i).obj (X j)) fun j => (F i).map (d j)) : Resolves m d :=
  ⟨mono j (h · |>.1), fun n l => exact j (h · |>.2 n l)⟩

end Joint

end RamanujanBound.Lift
