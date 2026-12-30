import Gln.GaussianModel.Ramanujan.LengthCategory.Defs
import Mathlib.CategoryTheory.Abelian.Refinements

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits ZeroObject
variable {C D E : Type*} [Category C] [Abelian C] [Category D] [Abelian D] [Category E] [Abelian E] {W X Y Z : C}

theorem shortExact_kernel (f : X ⟶ Y) [Epi f] : (ShortComplex.mk (kernel.ι f) f (by simp)).ShortExact :=
  .mk' (ShortComplex.exact_kernel f) (inferInstanceAs (Mono (kernel.ι f))) ‹_›

theorem shortExact_cokernel (f : X ⟶ Y) [Mono f] : (ShortComplex.mk f (cokernel.π f) (by simp)).ShortExact :=
  .mk' (ShortComplex.exact_cokernel f) ‹_› (inferInstanceAs (Epi (cokernel.π f)))

namespace IsAdditive
variable {ν ν' : C → ℝ} (h : IsAdditive ν)
include h

theorem of_isZero (hX : IsZero X) : ν X = 0 := by
  have : ν X = ν X + ν X := h (.mk (𝟙 X) (𝟙 X) (hX.eq_of_src ..))
    (.mk' (ShortComplex.exact_of_isZero_X₂ _ hX) (inferInstanceAs (Mono (𝟙 X))) (inferInstanceAs (Epi (𝟙 X))))
  linarith

theorem of_epi (f : X ⟶ Y) [Epi f] : ν X = ν (kernel f) + ν Y := h _ (shortExact_kernel f)
theorem of_mono (f : X ⟶ Y) [Mono f] : ν Y = ν X + ν (cokernel f) := h _ (shortExact_cokernel f)

theorem congr (e : X ≅ Y) : ν X = ν Y := by rw [h.of_epi e.hom, h.of_isZero (isZero_kernel_of_mono _), zero_add]

protected theorem biprod (X Y : C) : ν (X ⊞ Y) = ν X + ν Y := h _ (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact

protected theorem kernel (f : X ⟶ Y) : ν (kernel f) = ν X - ν (image f) := by
  rw [h.of_epi (factorThruImage f), h.congr (kernelFactorThruImage f)]; ring

protected theorem cokernel (f : X ⟶ Y) : ν (cokernel f) = ν Y - ν (image f) := by
  rw [h.of_mono (image.ι f), h.congr (cokernelImageι f)]; ring

theorem image_eq {f : X ⟶ Z} (e : X ⟶ Y) (m : Y ⟶ Z) [Epi e] [Mono m] (w : e ≫ m = f) : ν (image f) = ν Y :=
  have := strongEpi_of_epi e
  (h.congr (image.isoStrongEpiMono e m w)).symm

protected theorem homology (S : ShortComplex C) : ν S.homology = ν S.X₂ - ν (image S.f) - ν (image S.g) := by
  rw [h.congr S.homologyIsoCokernelLift, h.cokernel, h.kernel,
    h.image_eq (f := S.f) (factorThruImage (kernel.lift S.g S.f S.zero)) (image.ι _ ≫ kernel.ι _) (by simp)]
  ring

theorem add (h' : IsAdditive ν') : IsAdditive fun X => ν X + ν' X := fun S hS => by simp only [h S hS, h' S hS]; ring
theorem const_mul (c : ℝ) : IsAdditive fun X => c * ν X := fun S hS => by simp only [h S hS]; ring

theorem comp (F : D ⥤ C) [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    IsAdditive fun X => ν (F.obj X) := fun _ hS => h _ (hS.map_of_exact F)

end IsAdditive

section
variable [SemiLength C] [SemiLength D] [SemiLength E]

theorem isAdditive_len : IsAdditive (len : C → ℝ) := len_add
theorem len_of_isZero (h : IsZero X) : len X = 0 := isAdditive_len.of_isZero h
@[simp] theorem len_zero : len (0 : C) = 0 := len_of_isZero (isZero_zero C)
theorem len_congr (e : X ≅ Y) : len X = len Y := isAdditive_len.congr e
@[simp] theorem len_biprod (X Y : C) : len (X ⊞ Y) = len X + len Y := isAdditive_len.biprod X Y
theorem len_kernel (f : X ⟶ Y) : len (kernel f) = len X - rank f := isAdditive_len.kernel f
theorem len_cokernel (f : X ⟶ Y) : len (cokernel f) = len Y - rank f := isAdditive_len.cokernel f
theorem len_homology (S : ShortComplex C) : len S.homology = len S.X₂ - rank S.f - rank S.g := isAdditive_len.homology S

theorem rank_eq_len {f : X ⟶ Z} (e : X ⟶ Y) (m : Y ⟶ Z) [Epi e] [Mono m] (w : e ≫ m = f) : rank f = len Y :=
  isAdditive_len.image_eq e m w

@[simp] theorem len_image (f : X ⟶ Y) : len (image f) = rank f := rfl
@[simp] theorem len_abelianImage (f : X ⟶ Y) : len (Abelian.image f) = rank f := (rank_eq_len _ _ (Abelian.image.fac f)).symm
@[simp] theorem len_coimage (f : X ⟶ Y) : len (Abelian.coimage f) = rank f := (rank_eq_len _ _ (Abelian.coimage.fac f)).symm
@[simp] theorem rank_nonneg (f : X ⟶ Y) : 0 ≤ rank f := len_nonneg _
theorem rank_le_src (f : X ⟶ Y) : rank f ≤ len X := by linarith [len_kernel f, len_nonneg (kernel f)]
theorem rank_le_tgt (f : X ⟶ Y) : rank f ≤ len Y := by linarith [len_cokernel f, len_nonneg (cokernel f)]
theorem rank_of_mono (f : X ⟶ Y) [Mono f] : rank f = len X := rank_eq_len (𝟙 X) f (by simp)
theorem rank_of_epi (f : X ⟶ Y) [Epi f] : rank f = len Y := rank_eq_len f (𝟙 Y) (by simp)
@[simp] theorem rank_id (X : C) : rank (𝟙 X) = len X := rank_of_mono _
theorem len_le_of_mono (f : X ⟶ Y) [Mono f] : len X ≤ len Y := rank_of_mono f ▸ rank_le_tgt f
theorem len_le_of_epi (f : X ⟶ Y) [Epi f] : len Y ≤ len X := rank_of_epi f ▸ rank_le_src f
@[simp] theorem rank_zero : rank (0 : X ⟶ Y) = 0 := (len_congr imageZero).trans len_zero

@[simp] theorem rank_epi_comp (e : W ⟶ X) [Epi e] (f : X ⟶ Y) : rank (e ≫ f) = rank f :=
  rank_eq_len (e ≫ factorThruImage f) (image.ι f) (by simp)

@[simp] theorem rank_comp_mono (f : X ⟶ Y) (m : Y ⟶ Z) [Mono m] : rank (f ≫ m) = rank f :=
  rank_eq_len (factorThruImage f) (image.ι f ≫ m) (by simp)

theorem rank_congr {f : W ⟶ X} {g : Y ⟶ Z} (a : W ≅ Y) (b : X ≅ Z) (w : a.hom ≫ g = f ≫ b.hom) : rank f = rank g := by
  rw [← rank_comp_mono f b.hom, ← w, rank_epi_comp]

theorem rank_of_arrowIso {f : W ⟶ X} {g : Y ⟶ Z} (e : Arrow.mk f ≅ Arrow.mk g) : rank f = rank g :=
  rank_congr (Arrow.leftFunc.mapIso e) (Arrow.rightFunc.mapIso e) e.hom.w

theorem rank_comp_le_left (f : X ⟶ Y) (g : Y ⟶ Z) : rank (f ≫ g) ≤ rank f := by
  rw [← image.fac_assoc f g, rank_epi_comp]; exact rank_le_src _

theorem rank_comp_le_right (f : X ⟶ Y) (g : Y ⟶ Z) : rank (f ≫ g) ≤ rank g := by
  rw [show f ≫ g = (f ≫ factorThruImage g) ≫ image.ι g by simp, rank_comp_mono]; exact rank_le_tgt _

theorem rank_comp_le_mid (f : X ⟶ Y) (g : Y ⟶ Z) : rank (f ≫ g) ≤ len Y := (rank_comp_le_left f g).trans (rank_le_tgt f)

theorem rank_comp_comp_le (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) : rank (f ≫ g ≫ h) ≤ rank g :=
  (rank_comp_le_right ..).trans (rank_comp_le_left ..)

theorem rank_add_le (f g : X ⟶ Y) : rank (f + g) ≤ rank f + rank g := by
  simpa using rank_comp_le_mid (biprod.lift (factorThruImage f) (factorThruImage g)) (biprod.desc (image.ι f) (image.ι g))

@[simp] theorem rank_neg (f : X ⟶ Y) : rank (-f) = rank f := by
  have (f : X ⟶ Y) : rank (-f) ≤ rank f := by simpa using rank_comp_le_left f (-𝟙 Y)
  exact (this f).antisymm (by simpa using this (-f))

theorem rank_sub_le (f g : X ⟶ Y) : rank (f - g) ≤ rank f + rank g := by simpa [sub_eq_add_neg] using rank_add_le f (-g)
theorem rank_sub_comm (f g : X ⟶ Y) : rank (f - g) = rank (g - f) := by rw [← rank_neg, neg_sub]
theorem rank_triangle (f g h : X ⟶ Y) : rank (f - h) ≤ rank (f - g) + rank (g - h) := by simpa using rank_add_le (f - g) (g - h)

theorem abs_rank_sub_le (f g : X ⟶ Y) : |rank f - rank g| ≤ rank (f - g) := by
  have a := rank_triangle f g 0
  have b := rank_triangle g f 0
  simp only [sub_zero, rank_sub_comm g f] at a b
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem rank_sum_le {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) : rank (∑ i ∈ s, f i) ≤ ∑ i ∈ s, rank (f i) :=
  Finset.le_sum_of_subadditive rank rank_zero.le rank_add_le s f

theorem rank_smul_le {R : Type*} [Semiring R] [Linear R C] (r : R) (f : X ⟶ Y) : rank (r • f) ≤ rank f := by
  simpa using rank_comp_le_left f (r • 𝟙 Y)

theorem rank_smul {K : Type*} [Field K] [Linear K C] {r : K} (hr : r ≠ 0) (f : X ⟶ Y) : rank (r • f) = rank f :=
  (rank_smul_le r f).antisymm (by simpa [hr] using rank_smul_le r⁻¹ (r • f))

theorem rank_add_rank_le {f : X ⟶ Y} {g : Y ⟶ Z} (w : f ≫ g = 0) : rank f + rank g ≤ len Y := by
  have : _ = len Y - rank f - rank g := len_homology (.mk f g w)
  linarith [len_nonneg (ShortComplex.mk f g w).homology]

theorem len_of_exact {S : ShortComplex C} (h : S.Exact) : len S.X₂ = rank S.f + rank S.g := by
  linarith [len_homology S, len_of_isZero (S.exact_iff_isZero_homology.1 h)]

theorem len_le_of_exact {S : ShortComplex C} (h : S.Exact) : len S.X₂ ≤ len S.X₁ + len S.X₃ := by
  linarith [len_of_exact h, rank_le_src S.f, rank_le_tgt S.g]

theorem rank_comp_eq (f : X ⟶ Y) (g : Y ⟶ Z) : rank (f ≫ g) = rank f - rank (kernel.ι (f ≫ g) ≫ f) := by
  have h : (ShortComplex.mk (kernel.ι (f ≫ g) ≫ factorThruImage f) (image.ι f ≫ g) (by simp)).Exact := by
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro A x hx
    obtain ⟨B, π, _, y, hy⟩ := surjective_up_to_refinements_of_epi (factorThruImage f) x
    have hx : x ≫ image.ι f ≫ g = 0 := hx
    exact ⟨B, π, ‹_›, kernel.lift _ y (by rw [← image.fac_assoc f g, ← reassoc_of% hy, hx, comp_zero]), by simpa using hy⟩
  have h : rank f = rank (kernel.ι (f ≫ g) ≫ factorThruImage f) + rank (image.ι f ≫ g) := len_of_exact h
  rw [← rank_comp_mono (_ ≫ factorThruImage f) (image.ι f), ← rank_epi_comp (factorThruImage f) (_ ≫ g), image.fac_assoc,
    Category.assoc, image.fac] at h
  linarith

theorem rank_frobenius (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) : rank (f ≫ g) + rank (g ≫ h) ≤ rank g + rank (f ≫ g ≫ h) := by
  have := rank_comp_le_right (kernel.lift (g ≫ h) (kernel.ι ((f ≫ g) ≫ h) ≫ f)
    (by simpa only [Category.assoc] using kernel.condition ((f ≫ g) ≫ h))) (kernel.ι _ ≫ g)
  rw [kernel.lift_ι_assoc, Category.assoc _ f g] at this
  rw [← Category.assoc]
  linarith [rank_comp_eq g h, rank_comp_eq (f ≫ g) h]

theorem rank_sylvester (f : X ⟶ Y) (g : Y ⟶ Z) : rank f + rank g ≤ len Y + rank (f ≫ g) := by
  simpa using rank_frobenius f (𝟙 Y) g

theorem rank_add_of_orthogonal {f g : X ⟶ Y} (p : X ⟶ X) (q : Y ⟶ Y) (pf : p ≫ f = f) (pg : p ≫ g = 0) (fq : f ≫ q = 0)
    (gq : g ≫ q = g) : rank (f + g) = rank f + rank g :=
  (rank_add_le f g).antisymm (by simpa [pf, pg, fq, gq] using rank_frobenius p (f + g) q)

@[simp] theorem rank_biprod_map (f : W ⟶ X) (g : Y ⟶ Z) : rank (biprod.map f g) = rank f + rank g := by
  rw [biprod.map_eq, rank_add_of_orthogonal (biprod.fst ≫ biprod.inl) (biprod.snd ≫ biprod.inr)] <;> simp

theorem rank_sum_of_orthogonal {ι : Type*} (s : Finset ι) (e : ι → (X ⟶ X)) (h : ∀ i, e i ≫ e i = e i)
    (o : Pairwise fun i j => e i ≫ e j = 0) : rank (∑ i ∈ s, e i) = ∑ i ∈ s, rank (e i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    have z : e i ≫ ∑ j ∈ s, e j = 0 := by
      rw [Preadditive.comp_sum]; exact Finset.sum_eq_zero fun j hj => o (ne_of_mem_of_not_mem hj hi).symm
    rw [Finset.sum_cons, Finset.sum_cons, ← ih, rank_add_of_orthogonal (e i) (∑ j ∈ s, e j) (h i) z z]
    rw [Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Preadditive.comp_sum, Finset.sum_eq_single_of_mem j hj fun k _ hk => o hk.symm, h]

theorem rank_id_sub {e : X ⟶ X} (h : e ≫ e = e) : rank (𝟙 X - e) = len X - rank e := by
  have := rank_add_of_orthogonal (f := e) (g := 𝟙 X - e) e (𝟙 X - e) h (by simp [h]) (by simp [h]) (by simp [h])
  rw [add_sub_cancel, rank_id] at this; linarith

@[simp] theorem len_biproduct {ι : Type*} [Fintype ι] (X : ι → C) [HasBiproduct X] : len (⨁ X) = ∑ i, len (X i) := by
  have t : ∑ i, biproduct.π X i ≫ biproduct.ι X i = 𝟙 _ := by
    classical
    refine biproduct.hom_ext _ _ fun j => ?_
    rw [Preadditive.sum_comp, Finset.sum_eq_single j (fun i _ h => by simp [biproduct.ι_π_ne _ h])] <;> simp
  rw [← rank_id, ← t, rank_sum_of_orthogonal _ _ (by simp) fun i j h => by simp [biproduct.ι_π_ne_assoc _ h]]
  simp [rank_of_mono]

@[simp] theorem rank_biproduct_map {ι : Type*} [Fintype ι] {X Y : ι → C} [HasBiproduct X] [HasBiproduct Y] (f : ∀ i, X i ⟶ Y i) :
    rank (biproduct.map f) = ∑ i, rank (f i) := by
  have := Abelian.hasFiniteBiproducts (C := C)
  rw [rank_eq_len (biproduct.map fun i => factorThruImage (f i)) (biproduct.map fun i => image.ι (f i))
    (biproduct.hom_ext _ _ (by simp)), len_biproduct]; rfl

instance : Scales (𝟭 C) 1 := ⟨fun _ => (one_mul _).symm⟩

theorem Scales.comp (F : C ⥤ D) (G : D ⥤ E) {c d : ℝ} [Scales F c] [Scales G d] : Scales (F ⋙ G) (c * d) :=
  ⟨fun X => by rw [Functor.comp_obj, RamanujanBound.len_obj G, RamanujanBound.len_obj F]; ring⟩

theorem Scales.of_iso {F G : C ⥤ D} (e : F ≅ G) {c : ℝ} [Scales F c] : Scales G c :=
  ⟨fun X => by rw [← len_congr (e.app X), RamanujanBound.len_obj F]⟩

omit [SemiLength C] in
theorem rank_map_eq_len (F : C ⥤ D) [F.PreservesMonomorphisms] [F.PreservesEpimorphisms] (f : X ⟶ Y) :
    rank (F.map f) = len (F.obj (image f)) :=
  rank_eq_len (F.map (factorThruImage f)) (F.map (image.ι f)) (by rw [← F.map_comp, image.fac])

theorem rank_map (F : C ⥤ D) [F.PreservesMonomorphisms] [F.PreservesEpimorphisms] {c : ℝ} [Scales F c] (f : X ⟶ Y) :
    rank (F.map f) = c * rank f := by rw [rank_map_eq_len, len_obj F, len_image]

abbrev SemiLength.comap {C : Type*} [Category C] [Abelian C] (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] : SemiLength C := ⟨fun X => len (F.obj X), fun _ => len_nonneg _, isAdditive_len.comp F⟩

end

section
variable [Length C]

theorem len_eq_zero_iff : len X = 0 ↔ IsZero X := ⟨isZero_of_len, len_of_isZero⟩
theorem len_pos_iff : 0 < len X ↔ ¬IsZero X := by rw [← len_eq_zero_iff, (len_nonneg X).lt_iff_ne']

@[simp] theorem rank_eq_zero_iff {f : X ⟶ Y} : rank f = 0 ↔ f = 0 :=
  ⟨fun h => by rw [← image.fac f, (isZero_of_len h).eq_zero_of_src (image.ι f), comp_zero], fun h => by simp [h]⟩

theorem mono_iff_rank (f : X ⟶ Y) : Mono f ↔ rank f = len X :=
  ⟨fun _ => rank_of_mono f, fun h => Preadditive.mono_of_isZero_kernel f (isZero_of_len (by rw [len_kernel, h, sub_self]))⟩

theorem epi_iff_rank (f : X ⟶ Y) : Epi f ↔ rank f = len Y :=
  ⟨fun _ => rank_of_epi f, fun h => Preadditive.epi_of_isZero_cokernel f (isZero_of_len (by rw [len_cokernel, h, sub_self]))⟩

theorem isIso_iff_rank (f : X ⟶ Y) : IsIso f ↔ rank f = len X ∧ rank f = len Y := by
  rw [isIso_iff_mono_and_epi, mono_iff_rank, epi_iff_rank]

theorem isIso_of_mono_of_len_le (f : X ⟶ Y) [Mono f] (h : len Y ≤ len X) : IsIso f :=
  (isIso_iff_rank f).2 ⟨rank_of_mono f, (rank_of_mono f).trans ((len_le_of_mono f).antisymm h)⟩

theorem isIso_of_epi_of_len_le (f : X ⟶ Y) [Epi f] (h : len X ≤ len Y) : IsIso f :=
  (isIso_iff_rank f).2 ⟨(rank_of_epi f).trans ((len_le_of_epi f).antisymm h), rank_of_epi f⟩

theorem exact_iff_len (S : ShortComplex C) : S.Exact ↔ len S.X₂ = rank S.f + rank S.g :=
  ⟨len_of_exact, fun h => S.exact_iff_isZero_homology.2 (isZero_of_len (by rw [len_homology]; linarith))⟩

theorem exact_of_len_le {S : ShortComplex C} (h : len S.X₂ ≤ rank S.f + rank S.g) : S.Exact :=
  (exact_iff_len S).2 (h.antisymm (rank_add_rank_le S.zero))

theorem shortExact_of_mono {S : ShortComplex C} (h : S.Exact) (m : Mono S.f) (l : len S.X₂ = len S.X₁ + len S.X₃) : S.ShortExact :=
  .mk' h m ((epi_iff_rank _).2 (by linarith [len_of_exact h, rank_of_mono S.f]))

theorem shortExact_of_epi {S : ShortComplex C} (h : S.Exact) (e : Epi S.g) (l : len S.X₂ = len S.X₁ + len S.X₃) : S.ShortExact :=
  .mk' h ((mono_iff_rank _).2 (by linarith [len_of_exact h, rank_of_epi S.g])) e

theorem faithful_of_scales [SemiLength D] (F : C ⥤ D) [F.Additive] [F.PreservesMonomorphisms] [F.PreservesEpimorphisms] {c : ℝ}
    [Scales F c] (hc : c ≠ 0) : F.Faithful :=
  ⟨fun {_ _ f g} h => by simpa [h, hc, sub_eq_zero] using rank_map F (f - g)⟩

instance instFaithful_gaussianModel {K : Type*} [Semiring K] [SemiLength D] [Linear K C] [Linear K D] (F : LenFunctor K C D 1) : F.toFunctor.Faithful :=
  faithful_of_scales _ one_ne_zero

end
end RamanujanBound
