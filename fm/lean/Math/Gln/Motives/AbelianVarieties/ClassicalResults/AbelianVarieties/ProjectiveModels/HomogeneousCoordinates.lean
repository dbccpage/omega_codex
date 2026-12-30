import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ProjectiveModels.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian MvPolynomial
open VersalFamily (Framed sp PP IsCoords LCoords)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace WCoords
variable {n : ℕ} {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

theorem exists_unit [IsLocalRing T] {p : V n S} (hp : Ideal.span (Set.range p) = ⊤) (ψ : S →+* T) : ∃ i, IsUnit (ψ (p i)) := by
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hp.ge (Submodule.mem_top (x := (1 : S))))
  have : IsUnit (∑ i, ψ (a i) * ψ (p i)) := by
    simp only [← map_mul, ← map_sum, ha, map_one, isUnit_one]
  obtain ⟨i, -, hi⟩ := IsLocalRing.exists_of_isUnit_sum this
  exact ⟨i, (IsUnit.mul_iff.mp hi).2⟩

theorem span_map {p : V n S} (hp : Ideal.span (Set.range p) = ⊤) (α : S →+* T) : Ideal.span (Set.range (α ∘ p)) = ⊤ := by
  rw [Set.range_comp, ← Ideal.map_span, hp, Ideal.map_top]

theorem unit_of_minors {p p' : V n S} (hp : Ideal.span (Set.range p) = ⊤) (hp' : Ideal.span (Set.range p') = ⊤)
    (h : ∀ a b, p a * p' b = p' a * p b) : ∃ c : Sˣ, p' = c • p := by
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hp.ge (Submodule.mem_top (x := (1 : S))))
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hp'.ge (Submodule.mem_top (x := (1 : S))))
  have h1 (l) : p' l = (∑ i, a i * p' i) * p l := by
    rw [← one_mul (p' l), ← ha, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, h, mul_assoc]
  generalize ∑ i, a i * p' i = c at h1
  have h2 : c * ∑ i, b i * p i = 1 := by
    rw [← hb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [h1, mul_left_comm]
  exact ⟨Units.mkOfMulEqOne c _ h2, funext h1⟩

theorem hom_ext {Y : Scheme.{0}} {p : V n S} (hp : Ideal.span (Set.range p) = ⊤) (x y : Spec (.of S) ⟶ Y)
    (h : ∀ i, sp (algebraMap S (Localization.Away (p i))) ≫ x = sp (algebraMap S (Localization.Away (p i))) ≫ y) : x = y :=
  (Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of S) p hp).openCover.hom_ext x y h

theorem glue {Y : Scheme.{0}} {p : V n S} (hp : Ideal.span (Set.range p) = ⊤)
    (x : ∀ i, Spec (.of (Localization.Away (p i))) ⟶ Y)
    (h : ∀ (i k) (T : Type) [CommRing T] (a : Localization.Away (p i) →+* T) (b : Localization.Away (p k) →+* T),
      a.comp (algebraMap S _) = b.comp (algebraMap S _) → sp a ≫ x i = sp b ≫ x k) :
    ∃ y : Spec (.of S) ⟶ Y, ∀ i, sp (algebraMap S (Localization.Away (p i))) ≫ y = x i := by
  have h2 (i k : Fin (n + 1)) :
      pullback.fst (sp (algebraMap S (Localization.Away (p i)))) (sp (algebraMap S (Localization.Away (p k)))) ≫ x i =
        pullback.snd _ _ ≫ x k := by
    rw [← cancel_epi (pullbackSpecIso S (Localization.Away (p i)) (Localization.Away (p k))).inv,
      pullbackSpecIso_inv_fst_assoc, pullbackSpecIso_inv_snd_assoc]
    exact h i k _ _ _ Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
  let 𝒰 := (Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of S) p hp).openCover
  exact ⟨𝒰.glueMorphisms x h2, fun i => 𝒰.ι_glueMorphisms x h2 i⟩

theorem exists_chart (y : Spec (.of S) ⟶ PP R n) (𝔭 : Ideal S) (h𝔭 : 𝔭.IsPrime) :
    ∃ h ∉ 𝔭, ∀ (T : Type) [CommRing T] (α : S →+* T), IsUnit (α h) → ∃ p, IsCoords (sp α ≫ y) p := by
  have htop := Proj.iSup_basicOpen_eq_top (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) _ (ProjSpace.irrelevant_le_span_X R n)
  let z : PrimeSpectrum S := ⟨𝔭, h𝔭⟩
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (htop.ge (Set.mem_univ (y z)))
  obtain ⟨_, ⟨h, rfl⟩, hz, hU⟩ := (PrimeSpectrum.isTopologicalBasis_basic_opens (R := S)).exists_subset_of_mem_open (a := z)
    (u := (y ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (X i)).1) hi (TopologicalSpace.Opens.is_open' _)
  refine ⟨h, hz, fun T _ α hα => ?_⟩
  have h2 : Set.range (sp α ≫ y) ⊆ Set.range (Proj.awayι _ (X i) (ProjSpace.X_mem_one R n i) one_pos) := by
    rintro _ ⟨w, rfl⟩
    change (sp α ≫ y) w ∈ (Proj.awayι _ (X i) (ProjSpace.X_mem_one R n i) one_pos).opensRange
    rw [Proj.opensRange_awayι]
    exact hU (a := PrimeSpectrum.comap α w) fun hw => w.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hw hα)
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (IsOpenImmersion.lift _ _ h2)
  refine ⟨fun k => ψ.hom (ProjSpace.ratio R n i k), i, ψ.hom, ?_, ?_, fun k => ?_⟩
  · change _ = Spec.map ψ ≫ _
    rw [hψ]; exact (IsOpenImmersion.lift_fac _ _ _).symm
  · simp only [ProjSpace.ratio_self, map_one, isUnit_one]
  · simp only [ProjSpace.ratio_self, map_one, mul_one]

end WCoords

open WCoords

variable {g N n k : ℕ} {R : Type} [CommRing R] {X : Framed g N R} {j : X.A ⟶ PP R n} {G : Fin k → MvPolynomial (Fin (n + 1)) R}
  {S T : Type} [CommRing S] [CommRing T]

def Pre.Pt.hom {φ : R →+* S} (P : (pre X j G).Pt φ) : Spec (.of S) ⟶ X.A := P.1

theorem pre_hom_f {φ : R →+* S} (P : (pre X j G).Pt φ) : P.hom ≫ X.f = sp φ := P.2

theorem pre_ext {φ : R →+* S} {P P' : (pre X j G).Pt φ} (h : P.hom = P'.hom) : P = P' := Subtype.ext h

theorem pre_has {φ : R →+* S} {P : (pre X j G).Pt φ} {p : V n S} : (pre X j G).Has P p ↔ Ideal.span (Set.range p) = ⊤ ∧
    ∀ (T : Type) [CommRing T] (ψ : S →+* T), (∃ i, IsUnit (ψ (p i))) → IsCoords (sp ψ ≫ P.hom ≫ j) (ψ ∘ p) := Iff.rfl

theorem pre_maps {α : S →+* T} {φ : R →+* S} {χ : R →+* T} {P : (pre X j G).Pt φ} {P' : (pre X j G).Pt χ}
    (h : (pre X j G).Maps α P P') : P'.hom = sp α ≫ P.hom := by
  obtain ⟨h, rfl⟩ := h
  rfl

theorem pre_π (hj : Cuts X j G) {φ : R →+* S} (P : (pre X j G).Pt φ) (ψ : S →+* T) :
    (sp ψ ≫ P.hom ≫ j) ≫ ProjSpace.π R n = sp (ψ.comp φ) := by
  rw [Category.assoc, Category.assoc, hj.comp_π, pre_hom_f, sp_comp]

theorem pre_has_of_isCoords (hc : LCoords) {φ : R →+* S} {P : (pre X j G).Pt φ} {p : V n S} (h : IsCoords (P.hom ≫ j) p) :
    (pre X j G).Has P p := by
  refine pre_has.2 ⟨?_, fun T _ ψ _ => (hc R S n).2.1 T ψ _ _ h⟩
  obtain ⟨i, -, -, hi, -⟩ := h
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩) hi

theorem wHasOn_of (hj : Cuts X j G) {φ : R →+* S} {P : (pre X j G).Pt φ} {p : V n S} (h : (pre X j G).Has P p) :
    Ideal.span (Set.range p) = ⊤ ∧ (pre X j G).IsOnCone φ p := by
  obtain ⟨hp, h⟩ := pre_has.1 h
  refine ⟨hp, fun a => eq_zero_of_localization _ fun J _ => ?_⟩
  rw [eval₂_comp_left]
  exact (hj.factor _ _ _ _ (pre_π hj P _) (h _ _ (exists_unit hp _))).1 ⟨_, Category.assoc _ _ _⟩ a

theorem wExistsHas_of (hc : LCoords) (hj : Cuts X j G) (φ : R →+* S) {p : V n S} (hp : Ideal.span (Set.range p) = ⊤)
    (h : (pre X j G).IsOnCone φ p) : ∃ P : (pre X j G).Pt φ, (pre X j G).Has P p := by
  have := hj.closed
  have h1 (i : Fin (n + 1)) : ∃ x : Spec (.of (Localization.Away (p i))) ⟶ X.A,
      x ≫ X.f = sp ((algebraMap S _).comp φ) ∧ IsCoords (x ≫ j) (algebraMap S (Localization.Away (p i)) ∘ p) := by
    obtain ⟨y, hπ, hy⟩ := (hc R (Localization.Away (p i)) n).2.2.1 ((algebraMap S _).comp φ) (algebraMap S _ ∘ p)
      ⟨i, IsLocalization.Away.algebraMap_isUnit (p i)⟩
    obtain ⟨x, rfl⟩ := (hj.factor _ _ y _ hπ hy).2 fun a => by
      rw [← eval₂_comp_left, show eval₂ φ p (G a) = 0 from h a, map_zero]
    exact ⟨x, by rw [← hπ, Category.assoc, hj.comp_π], hy⟩
  choose x hf hx using h1
  obtain ⟨y, hy⟩ := glue hp x fun i l T _ a b hab => by
    rw [← cancel_mono j, Category.assoc, Category.assoc]
    refine ((hc R T n).2.2.2 _ _ _ _ ((hc R _ n).2.1 _ a _ _ (hx i)) ((hc R _ n).2.1 _ b _ _ (hx l)) ?_).2
      ⟨1, funext fun m => ?_⟩
    · simp only [Category.assoc]
      rw [hj.comp_π, hf, hf, sp_comp, sp_comp, ← RingHom.comp_assoc, hab, RingHom.comp_assoc]
    · rw [Units.val_one, one_smul]
      exact RingHom.congr_fun hab (p m)
  have hyf : y ≫ X.f = sp φ := hom_ext hp _ _ fun i => by rw [← Category.assoc, hy, hf, sp_comp]
  refine ⟨(⟨y, hyf⟩ : SchemeHomOver (sp φ) X.f), pre_has.2 ⟨hp, fun T _ ψ ⟨i, hi⟩ => ?_⟩⟩
  obtain ⟨χ, rfl⟩ : ∃ χ : Localization.Away (p i) →+* T, χ.comp (algebraMap S _) = ψ :=
    ⟨IsLocalization.Away.lift (p i) hi, IsLocalization.Away.lift_comp (p i) hi⟩
  change IsCoords (_ ≫ y ≫ j) _
  rw [← sp_comp, Category.assoc, ← Category.assoc _ y, hy]
  exact (hc R _ n).2.1 _ χ _ _ (hx i)

theorem wHasIff_of (hc : LCoords) (hj : Cuts X j G) {φ : R →+* S} {P P' : (pre X j G).Pt φ} {p p' : V n S}
    (h : (pre X j G).Has P p) (h' : (pre X j G).Has P' p') : P = P' ↔ ∃ c : Sˣ, p' = c • p := by
  have := hj.closed
  obtain ⟨hp, h⟩ := pre_has.1 h
  obtain ⟨hp', h'⟩ := pre_has.1 h'
  constructor
  · rintro rfl
    refine unit_of_minors hp hp' fun a b => sub_eq_zero.1 (eq_zero_of_localization _ fun J _ => ?_)
    obtain ⟨c, hc⟩ := ((hc R (Localization.AtPrime J) n).2.2.2 _ _ _ _ (h _ (algebraMap S _) (exists_unit hp _))
      (h' _ (algebraMap S _) (exists_unit hp' _)) rfl).1 rfl
    have e (l) : algebraMap S (Localization.AtPrime J) (p l) = c * algebraMap S (Localization.AtPrime J) (p' l) := congrFun hc l
    rw [map_sub, map_mul, map_mul, e, e]
    ring
  · rintro ⟨c, rfl⟩
    refine pre_ext (hom_ext hp _ _ fun i => ?_)
    have hu : IsUnit (algebraMap S (Localization.Away (p i)) (p i)) := IsLocalization.Away.algebraMap_isUnit (p i)
    rw [← cancel_mono j, Category.assoc, Category.assoc]
    refine (((hc R _ n).2.2.2 _ _ _ _ (h' _ _ ⟨i, ?_⟩) (h _ _ ⟨i, hu⟩) ?_).2
      ⟨Units.map (algebraMap S (Localization.Away (p i))).toMonoidHom c, funext fun m => map_mul (algebraMap S _) (c : S) (p m)⟩).symm
    · exact (map_mul (algebraMap S (Localization.Away (p i))) (c : S) (p i)).symm ▸ (c.isUnit.map _).mul hu
    · rw [pre_π hj, pre_π hj]

theorem wHasMap_of {α : S →+* T} {φ : R →+* S} {χ : R →+* T} {P : (pre X j G).Pt φ} {P' : (pre X j G).Pt χ} {p : V n S}
    (hm : (pre X j G).Maps α P P') (h : (pre X j G).Has P p) : (pre X j G).Has P' (α ∘ p) := by
  obtain ⟨hp, h⟩ := pre_has.1 h
  refine pre_has.2 ⟨span_map hp α, fun U _ ψ hψ => ?_⟩
  rw [pre_maps hm, Category.assoc, ← Category.assoc (sp ψ), sp_comp]
  exact h U (ψ.comp α) hψ

theorem wCover_of (hc : LCoords) {φ : R →+* S} (P : (pre X j G).Pt φ) (𝔭 : Ideal S) (h𝔭 : 𝔭.IsPrime) :
    ∃ h ∉ 𝔭, ∀ (T : Type) [CommRing T] (α : S →+* T) (χ : R →+* T) (P' : (pre X j G).Pt χ), IsUnit (α h) →
      (pre X j G).Maps α P P' → ∃ p, (pre X j G).Has P' p := by
  obtain ⟨h, hh, H⟩ := exists_chart (P.hom ≫ j) 𝔭 h𝔭
  refine ⟨h, hh, fun T _ α χ P' hu hm => ?_⟩
  obtain ⟨p, hp⟩ := H T α hu
  exact ⟨p, pre_has_of_isCoords hc (by rwa [pre_maps hm, Category.assoc])⟩

end AbelianMotives.ClassicalResults₂.Cv
