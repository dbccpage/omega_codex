import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.Defs
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.IdealSheafClearDenominators
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.ReducedOfSmooth

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian MvPolynomial HomogeneousLocalization
open VersalFamily (Framed sp PP IsCoords)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ProjectivePointsNullstellensatz
variable {S T : Type} [CommRing S] [CommRing T] {N : ℕ}

abbrev StandardChartRing (S : Type) [CommRing S] (N : ℕ) (i : Fin (N + 1)) : Type := Away (homogeneousSubmodule (Fin (N + 1)) S) (X i)

abbrev ch (S : Type) [CommRing S] (N : ℕ) (i : Fin (N + 1)) : Spec (.of (StandardChartRing S N i)) ⟶ PP S N :=
  Proj.awayι _ (X i) (ProjSpace.X_mem_one S N i) one_pos

abbrev ProjectiveStandardOpen (S : Type) [CommRing S] (N : ℕ) (i : Fin (N + 1)) : (PP S N).Opens :=
  Proj.basicOpen (homogeneousSubmodule (Fin (N + 1)) S) (X i)

abbrev frac (i : Fin (N + 1)) {e : ℕ} {F : MvPolynomial (Fin (N + 1)) S} (hF : F.IsHomogeneous e) : StandardChartRing S N i :=
  HomogeneousLocalization.mk
    { deg := e
      num := ⟨F, (mem_homogeneousSubmodule e F).mpr hF⟩
      den := ⟨X i ^ e, (mem_homogeneousSubmodule e _).mpr (isHomogeneous_X_pow i e)⟩
      den_mem := ⟨e, rfl⟩ }

theorem affine (i : Fin (N + 1)) : IsAffineOpen (ProjectiveStandardOpen S N i) :=
  Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one S N i) one_pos

theorem sp_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    sp g ≫ sp f = sp (g.comp f) := by
  rw [← Spec.map_comp]; rfl

theorem eq_of_specMap_eq₇ {f g : S →+* T} (h : sp f = sp g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem chart_π (i : Fin (N + 1)) (ψ : StandardChartRing S N i →+* T) :
    (sp ψ ≫ ch S N i) ≫ ProjSpace.π S N = sp (ψ.comp (algebraMap S (StandardChartRing S N i))) := by
  rw [Category.assoc, ProjSpace.awayι_comp_π]
  exact sp_comp _ _

theorem le_chart (i : Fin (N + 1)) (ψ : StandardChartRing S N i →+* T) : ⊤ ≤ (sp ψ ≫ ch S N i) ⁻¹ᵁ ProjectiveStandardOpen S N i := by
  intro z _
  have h : ch S N i (sp ψ z) ∈ (ch S N i).opensRange := ⟨_, rfl⟩
  rw [Proj.opensRange_awayι] at h
  exact h

theorem exists_chart (i : Fin (N + 1)) (y : Spec (.of T) ⟶ PP S N) (h : ⊤ ≤ y ⁻¹ᵁ ProjectiveStandardOpen S N i) :
    ∃ ψ : StandardChartRing S N i →+* T, y = sp ψ ≫ ch S N i := by
  have h2 : Set.range y ⊆ Set.range (ch S N i) := by
    rintro _ ⟨z, rfl⟩
    change y z ∈ (ch S N i).opensRange
    rw [Proj.opensRange_awayι]
    exact h (Set.mem_univ z)
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (IsOpenImmersion.lift (ch S N i) y h2)
  refine ⟨ψ.hom, ?_⟩
  change y = Spec.map ψ ≫ _
  rw [hψ]; exact (IsOpenImmersion.lift_fac _ _ _).symm

theorem specMap_awayToSection_ch_eq_fromSpec (i : Fin (N + 1)) :
    Spec.map (Proj.awayToSection (homogeneousSubmodule (Fin (N + 1)) S) (X i)) ≫ ch S N i = (affine i).fromSpec := by
  rw [← cancel_epi (affine (S := S) i).isoSpec.hom, IsAffineOpen.isoSpec_hom, IsAffineOpen.toSpecΓ_fromSpec, ← Category.assoc]
  exact (Proj.basicOpenIsoSpec _ (X i) (ProjSpace.X_mem_one S N i) one_pos).hom_inv_id_assoc _

theorem chart_app (i : Fin (N + 1)) (ψ : StandardChartRing S N i →+* T) (h : ⊤ ≤ (sp ψ ≫ ch S N i) ⁻¹ᵁ ProjectiveStandardOpen S N i) :
    Proj.awayToSection (homogeneousSubmodule (Fin (N + 1)) S) (X i) ≫ (sp ψ ≫ ch S N i).appLE (ProjectiveStandardOpen S N i) ⊤ h =
      CommRingCat.ofHom ψ ≫ (Scheme.ΓSpecIso (.of T)).inv := by
  apply Spec.map_injective
  rw [← cancel_mono (ch S N i), Spec.map_comp, Category.assoc, specMap_awayToSection_ch_eq_fromSpec,
    IsAffineOpen.SpecMap_appLE_fromSpec _ (affine i) (isAffineOpen_top _), IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv,
    Spec.map_comp, Category.assoc]

theorem chart_app_eq_zero (i : Fin (N + 1)) (ψ : StandardChartRing S N i →+* T) (h : ⊤ ≤ (sp ψ ≫ ch S N i) ⁻¹ᵁ ProjectiveStandardOpen S N i) (a : StandardChartRing S N i) :
    (sp ψ ≫ ch S N i).appLE (ProjectiveStandardOpen S N i) ⊤ h (Proj.awayToSection (homogeneousSubmodule (Fin (N + 1)) S) (X i) a) = 0 ↔ ψ a = 0 := by
  have h1 : (sp ψ ≫ ch S N i).appLE (ProjectiveStandardOpen S N i) ⊤ h (Proj.awayToSection (homogeneousSubmodule (Fin (N + 1)) S) (X i) a) =
      (Scheme.ΓSpecIso (.of T)).inv (ψ a) := congrArg (fun f => f.hom a) (chart_app i ψ h)
  rw [h1]
  exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of T)).inv).1

theorem eval₂_mul_const {e : ℕ} {F : MvPolynomial (Fin (N + 1)) S} (hF : F.IsHomogeneous e) (φ : S →+* T) (P : Fin (N + 1) → T) (c : T) :
    eval₂ φ (fun j => P j * c) F = eval₂ φ P F * c ^ e := by
  rw [eval₂_eq, eval₂_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : ∑ j ∈ d.support, d j = e := by
    have : d.degree = e := by rw [Finsupp.degree_eq_weight_one]; exact hF (mem_support_iff.mp hd)
    exact this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h, mul_assoc]

theorem frac_eq (i : Fin (N + 1)) {e : ℕ} {F : MvPolynomial (Fin (N + 1)) S} (hF : F.IsHomogeneous e) :
    frac i hF = eval₂ (algebraMap S (StandardChartRing S N i)) (ProjSpace.ratio S N i) F := by
  apply HomogeneousLocalization.val_injective
  let L := Localization.Away (X i : MvPolynomial (Fin (N + 1)) S)
  let a : MvPolynomial (Fin (N + 1)) S →+* L := algebraMap _ _
  let v : StandardChartRing S N i →+* L := algebraMap _ _
  have hu : IsUnit (a (X i) ^ e) := (IsLocalization.Away.algebraMap_isUnit (S := L) (X i)).pow e
  have h1 : v (frac i hF) * a (X i) ^ e = a F := by
    rw [← map_pow]
    change Localization.mk F (⟨X i ^ e, e, rfl⟩ : Submonoid.powers (X i : MvPolynomial (Fin (N + 1)) S)) * _ = _
    rw [Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec L F (⟨X i ^ e, e, rfl⟩ : Submonoid.powers (X i : MvPolynomial (Fin (N + 1)) S))
  have h2 (j) : v (ProjSpace.ratio S N i j) * a (X i) = a (X j) := by
    have := IsLocalization.mk'_spec L (X j) (⟨X i ^ 1, 1, rfl⟩ : Submonoid.powers (X i : MvPolynomial (Fin (N + 1)) S))
    rw [← Localization.mk_eq_mk'] at this
    exact (congrArg (fun t => v (ProjSpace.ratio S N i j) * a t) (pow_one (X i)).symm).trans this
  change v (frac i hF) = v (eval₂ (algebraMap S (StandardChartRing S N i)) (ProjSpace.ratio S N i) F)
  apply hu.mul_right_cancel
  rw [h1, eval₂_comp_left, ← eval₂_mul_const hF]
  simp only [Function.comp_apply, h2]
  exact (congrArg a (eval₂_eta F).symm).trans (eval₂_comp_left a C X F)

theorem map_frac (i : Fin (N + 1)) (ψ : StandardChartRing S N i →+* T) {P : Fin (N + 1) → T} (hψ : ∀ j, ψ (ProjSpace.ratio S N i j) * P i = P j)
    {e : ℕ} {F : MvPolynomial (Fin (N + 1)) S} (hF : F.IsHomogeneous e) :
    ψ (frac i hF) * P i ^ e = eval₂ (ψ.comp (algebraMap S (StandardChartRing S N i))) P F := by
  rw [frac_eq, eval₂_comp_left, ← eval₂_mul_const hF]
  simp only [Function.comp_apply, hψ]

theorem frac_surjective (i : Fin (N + 1)) (a : StandardChartRing S N i) :
    ∃ (e : ℕ) (F : MvPolynomial (Fin (N + 1)) S) (hF : F.IsHomogeneous e), a = frac i hF := by
  obtain ⟨e, F, hF, rfl⟩ := Away.mk_surjective _ (ProjSpace.X_mem_one S N i) a
  refine ⟨e, F, (mem_homogeneousSubmodule e F).mp (by simpa using hF), HomogeneousLocalization.val_injective _ ?_⟩
  rw [Away.val_mk, HomogeneousLocalization.val_mk]

theorem exists_lift {W Y Z : Scheme.{0}} [IsAffine Y] (ι : Z ⟶ W) [IsClosedImmersion ι] (y : Y ⟶ W) {U : W.Opens} (hU : IsAffineOpen U)
    (h : ⊤ ≤ y ⁻¹ᵁ U) (hk : ∀ s, ι.app U s = 0 → y.appLE U ⊤ h s = 0) : ∃ z, z ≫ ι = y := by
  have hs : Function.Surjective (ι.app U).hom := ι.app_surjective U hU
  let g := (ι.app U).hom.liftOfSurjective hs ⟨(y.appLE U ⊤ h).hom, hk⟩
  have hg : ι.appLE U (ι ⁻¹ᵁ U) le_rfl ≫ CommRingCat.ofHom g = y.appLE U ⊤ h := by
    rw [Scheme.Hom.appLE_eq_app]
    exact CommRingCat.hom_ext (RingHom.liftOfSurjective_comp _ hs _)
  refine ⟨Y.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom g) ≫ (hU.preimage ι).fromSpec, ?_⟩
  rw [Category.assoc, Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec ι hU (hU.preimage ι) le_rfl, ← Spec.map_comp_assoc, hg,
    IsAffineOpen.SpecMap_appLE_fromSpec _ hU (isAffineOpen_top _), IsAffineOpen.fromSpec_top, Iso.hom_inv_id_assoc]

theorem appLE_of_comp {W Y Z : Scheme.{0}} {z : Y ⟶ Z} {ι : Z ⟶ W} {y : Y ⟶ W} (e : z ≫ ι = y) {U : W.Opens} (h : ⊤ ≤ y ⁻¹ᵁ U)
    (h' : ⊤ ≤ z ⁻¹ᵁ ι ⁻¹ᵁ U) (s : Γ(W, U)) : y.appLE U ⊤ h s = z.appLE (ι ⁻¹ᵁ U) ⊤ h' (ι.app U s) := by
  subst e
  rw [Scheme.Hom.comp_appLE]
  rfl

theorem points (D : ℕ) {Z : Scheme.{0}} (ι : Z ⟶ PP S N) [IsClosedImmersion ι] (φ : S →+* T) (y : Spec (.of T) ⟶ PP S N) (P)
    (hy : y ≫ ProjSpace.π S N = sp φ) (hP : IsCoords y P) :
    (∃ z, z ≫ ι = y) ↔ ∀ e, D ≤ e → ∀ F ∈ vanishingForms ι e, eval₂ φ P F = 0 := by
  obtain ⟨i, ψ, rfl, hu, hψ⟩ := hP
  obtain rfl := eq_of_specMap_eq₇ ((chart_π i ψ).symm.trans hy)
  constructor
  · rintro ⟨z, hz⟩ e - F ⟨hF, h0⟩
    have h1 := appLE_of_comp hz (le_chart i ψ) (by have := le_chart i ψ; rwa [← hz] at this)
      (Proj.awayToSection (homogeneousSubmodule (Fin (N + 1)) S) (X i) (frac i hF))
    rw [h0 i, map_zero, chart_app_eq_zero] at h1
    rw [← map_frac i ψ hψ hF, h1, zero_mul]
  · intro H
    refine exists_lift ι _ (affine i) (le_chart i ψ) fun s hs => ?_
    obtain ⟨a, rfl⟩ : ∃ a, Proj.awayToSection (homogeneousSubmodule (Fin (N + 1)) S) (X i) a = s :=
      (ConcreteCategory.bijective_of_isIso (Proj.basicOpenIsoAway _ (X i) (ProjSpace.X_mem_one S N i) one_pos).hom).2 s
    obtain ⟨e, F, hF, rfl⟩ := frac_surjective i a
    rw [chart_app_eq_zero]
    obtain ⟨n, hn, h⟩ := ProjSpace.exists_forall_awayToSection_mk_X_pow_mul_mem_ideal_of_mem_ideal N S ι.ker i e F hF
      (by rw [Scheme.Hom.ker_apply]; exact hs) D
    have h1 := H (n + e) (hn.trans (Nat.le_add_right _ _)) (X i ^ n * F) ⟨(isHomogeneous_X_pow i n).mul hF, fun j => by
      have := h j
      rw [Scheme.Hom.ker_apply] at this
      exact this⟩
    rw [eval₂_mul, eval₂_pow, eval₂_X, ← map_frac i ψ hψ hF, (hu.pow n).mul_right_eq_zero, (hu.pow e).mul_left_eq_zero] at h1
    exact h1

theorem exists_chart_map (h : S →+* T) (i : Fin (N + 1)) : ∃ ρ : StandardChartRing S N i →+* StandardChartRing T N i,
    ch T N i ≫ pmap h N = sp ρ ≫ ch S N i ∧ ∀ j, ρ (ProjSpace.ratio S N i j) = ProjSpace.ratio T N i j := by
  let _ := h.toAlgebra
  have aux : ∀ (x : MvPolynomial (Fin (N + 1)) T) (_ : ProjSpace.mvMapGraded S T N (X i) = x)
      (hx : x ∈ homogeneousSubmodule (Fin (N + 1)) T 1), ∃ ρ : StandardChartRing S N i →+* Away (homogeneousSubmodule (Fin (N + 1)) T) x,
      Proj.awayι _ x hx one_pos ≫ pmap h N = sp ρ ≫ ch S N i ∧ ∀ j, ρ (ProjSpace.ratio S N i j) =
        Away.mk _ hx 1 (X j) (by simpa using ProjSpace.X_mem_one T N j) := by
    rintro _ rfl hx
    refine ⟨Away.map (ProjSpace.mvMapGraded S T N) (X i), Proj.awayι_comp_map (ProjSpace.mvMapGraded S T N)
      (ProjSpace.irrelevant_le_map_mvMapGraded S T N) one_pos (X i) (ProjSpace.X_mem_one S N i), fun j => ?_⟩
    rw [ProjSpace.ratio, Away.map_mk]
    congr 1
    exact ProjSpace.mvMapGraded_X S T N j
  exact aux _ (ProjSpace.mvMapGraded_X S T N i) (ProjSpace.X_mem_one T N i)

theorem pmap_preimage (h : S →+* T) (i : Fin (N + 1)) : pmap h N ⁻¹ᵁ ProjectiveStandardOpen S N i = ProjectiveStandardOpen T N i := by
  let _ := h.toAlgebra
  change ProjSpace.map S T N ⁻¹ᵁ _ = _
  rw [ProjSpace.map_eq, Proj.map_preimage_basicOpen]
  exact congrArg (Proj.basicOpen _) (map_X _ i)

theorem coords_pmap {O : Type} [CommRing O] (h : S →+* T) (y : Spec (.of O) ⟶ PP T N) (P) :
    IsCoords y P ↔ IsCoords (y ≫ pmap h N) P := by
  constructor
  · rintro ⟨i, ψ, rfl, hu, hψ⟩
    obtain ⟨ρ, h1, h2⟩ := exists_chart_map h i
    refine ⟨i, ψ.comp ρ, ?_, hu, fun j => ?_⟩
    · rw [Category.assoc, h1, ← Category.assoc, sp_comp]
    · rw [RingHom.comp_apply, h2, hψ]
  · rintro ⟨i, ψ, e, hu, hψ⟩
    obtain ⟨ρ, h1, h2⟩ := exists_chart_map h i
    obtain ⟨ψ', rfl⟩ := exists_chart i y (by
      have := le_chart i ψ
      rwa [← e, Scheme.Hom.comp_preimage, pmap_preimage] at this)
    rw [Category.assoc, h1, ← Category.assoc, sp_comp, cancel_mono] at e
    obtain rfl := eq_of_specMap_eq₇ e
    exact ⟨i, ψ', rfl, hu, fun j => by rw [← h2]; exact hψ j⟩

theorem nullstellensatz (hc : VersalFamily.LCoords) {k : Type} [Field k] [IsAlgClosed k] {Z : Scheme.{0}} [IsReduced Z] (ι : Z ⟶ PP k N)
    (f : Z ⟶ Spec (.of k)) [LocallyOfFiniteType f] (hf : ι ≫ ProjSpace.π k N = f) {e : ℕ} {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous e) (H : ∀ p : Spec (.of k) ⟶ Z, p ≫ f = 𝟙 _ → ∃ P, IsCoords (p ≫ ι) P ∧ eval P F = 0) : F ∈ vanishingForms ι e := by
  refine ⟨hF, fun i => eq_zero_of_basicOpen_eq_bot _ ?_⟩
  set s := ι.app (ProjectiveStandardOpen k N i) (Proj.awayToSection (homogeneousSubmodule (Fin (N + 1)) k) (X i) (frac i hF)) with hs
  by_contra hne
  have : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨x, hx, hx'⟩ := nonempty_inter_closedPoints ((TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp hne)
    (Z.basicOpen s).isOpen.isLocallyClosed
  obtain ⟨p, hp, hpx⟩ : ∃ p : Spec (.of k) ⟶ Z, p ≫ f = 𝟙 _ ∧ ∀ a, p a = x :=
    ⟨pointOfClosedPoint f x hx', pointOfClosedPoint_comp f x hx', pointOfClosedPoint_apply f x hx'⟩
  have h1 : ⊤ ≤ p ⁻¹ᵁ Z.basicOpen s := fun a _ => by
    change p a ∈ Z.basicOpen s
    rw [hpx]; exact hx
  have h2 : ⊤ ≤ p ⁻¹ᵁ ι ⁻¹ᵁ ProjectiveStandardOpen k N i := h1.trans fun a ha => Z.basicOpen_le s ha
  obtain ⟨ψ, hψ⟩ := exists_chart i (p ≫ ι) h2
  obtain ⟨P, hP, h0⟩ := H p hp
  have hr (j) : ψ (ProjSpace.ratio k N i j) * ψ (ProjSpace.ratio k N i i) = ψ (ProjSpace.ratio k N i j) := by
    rw [ProjSpace.ratio_self, map_one, mul_one]
  have hP' : IsCoords (p ≫ ι) fun j => ψ (ProjSpace.ratio k N i j) :=
    ⟨i, ψ, hψ, by simp only [ProjSpace.ratio_self, map_one, isUnit_one], hr⟩
  obtain ⟨c, hc⟩ := ((hc k k N).2.2.2 _ _ _ _ hP' hP rfl).mp rfl
  have hid : ψ.comp (algebraMap k (StandardChartRing k N i)) = RingHom.id k := by
    apply eq_of_specMap_eq₇
    rw [← chart_π, ← hψ, Category.assoc, hf, hp]
    exact (Spec.map_id _).symm
  have h3 : ψ (frac i hF) = 0 := by
    have h4 := map_frac i ψ (P := fun j => ψ (ProjSpace.ratio k N i j)) hr hF
    have h5 : (c : k) • P = fun j => P j * c := funext fun j => mul_comm _ _
    have h6 : eval₂ (RingHom.id k) P F = 0 := h0
    rwa [ProjSpace.ratio_self, map_one, one_pow, mul_one, hid, hc, h5, eval₂_mul_const hF, h6, zero_mul] at h4
  have h7 : p.appLE (ι ⁻¹ᵁ ProjectiveStandardOpen k N i) ⊤ h2 s = 0 :=
    (appLE_of_comp hψ (le_chart i ψ) h2 _).symm.trans ((chart_app_eq_zero i ψ _ _).mpr h3)
  have h8 := Scheme.basicOpen_appLE p ⊤ (ι ⁻¹ᵁ ProjectiveStandardOpen k N i) h2 s
  rw [h7, Scheme.basicOpen_zero] at h8
  exact (h8.ge ⟨Set.mem_univ (IsLocalRing.closedPoint k), h1 (Set.mem_univ _)⟩ :)

end ProjectivePointsNullstellensatz

open ProjectivePointsNullstellensatz in
theorem sPoints : VersalFamilyInputs → SPoints := fun hW =>
  ⟨fun _ _ _ _ _ D _ ι φ y P _ hy hP => points D ι φ y P hy hP, fun _ _ _ _ _ _ _ h y P => coords_pmap h y P,
    fun _ _ _ _ _ _ Y _ hF H => by
      have := Y.bundle.smooth
      have : IsReduced Y.A := isReduced_of_smooth_of_field Y.f
      exact nullstellensatz hW.1 Y.frame.toProj Y.f Y.frame.toProj_π hF fun p hp => H ⟨p, hp⟩⟩

end AbelianMotives.ClassicalResults₂.SiegelFamily
