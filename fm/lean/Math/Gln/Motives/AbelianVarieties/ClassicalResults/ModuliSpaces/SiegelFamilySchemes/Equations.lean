import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.PullbackExists
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.BaseChange

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian MvPolynomial
open ShtukaTheory.Abelian (HomologyBasisIndex Qbar Family Same)
open VersalFamily (Framed sp PP IsCoords Univ Versal Data)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace FamilyEquationsHilbertScheme

theorem mem_mul_span {σ R : Type} [CommRing R] {D k : ℕ} {S : Set (MvPolynomial σ R)} (hS : ∀ p ∈ S, p.IsHomogeneous D)
    {F : MvPolynomial σ R} (hF : F ∈ Ideal.span S) (hh : F.IsHomogeneous (k + D)) :
    F ∈ homogeneousSubmodule σ R k * Submodule.span R S := by
  have key : ∀ c, (DirectSum.decompose (homogeneousSubmodule σ R) (c * F) (k + D) : MvPolynomial σ R) ∈
      homogeneousSubmodule σ R k * Submodule.span R S := by
    clear hh
    induction hF using Submodule.span_induction with
    | mem s hs =>
      intro c
      rw [DirectSum.coe_decompose_mul_add_of_right_mem (homogeneousSubmodule σ R) (show s ∈ homogeneousSubmodule σ R D from hS s hs)]
      exact Submodule.mul_mem_mul (Subtype.property _) (Submodule.subset_span hs)
    | zero => intro c; simp
    | add a b _ _ ha hb =>
      intro c
      rw [mul_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
      exact add_mem (ha c) (hb c)
    | smul a b _ hb =>
      intro c
      rw [smul_eq_mul, ← mul_assoc]
      exact hb _
  have h := key 1
  rwa [one_mul, DirectSum.decompose_of_mem_same _ (show F ∈ homogeneousSubmodule σ R (k + D) from hh)] at h

theorem mem_span {σ R : Type} [CommRing R] {D : ℕ} {S : Set (MvPolynomial σ R)} (hS : ∀ p ∈ S, p.IsHomogeneous D)
    {F : MvPolynomial σ R} (hF : F ∈ Ideal.span S) (hh : F.IsHomogeneous D) : F ∈ Submodule.span R S := by
  have h := mem_mul_span (k := 0) hS hF (by rwa [zero_add])
  rwa [homogeneousSubmodule_zero, one_mul] at h

theorem eval_span {σ R : Type} [CommRing R] {S : Set (MvPolynomial σ R)} {P : σ → R} (hS : ∀ p ∈ S, eval P p = 0)
    {F : MvPolynomial σ R} (hF : F ∈ Ideal.span S) : eval P F = 0 :=
  (Ideal.span_le (I := RingHom.ker (eval P))).2 hS hF

theorem eval_co {g d : ℕ} (U : Univ g d) {O : Type} [CommRing O] [Algebra ℚ O] (φ : U.R →+* O) :
    (aeval (U.co φ) : MvPolynomial (Fin U.m) ℚ →ₐ[ℚ] O).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℚ)) =
      φ.comp (Ideal.Quotient.mk _) :=
  MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [Univ.co]

theorem co_base {g d : ℕ} (U : Univ g d) {O : Type} [CommRing O] [IsDomain O] [Algebra ℚ O] (φ : U.R →+* O) :
    ∀ f ∈ U.base, aeval (U.co φ) f = 0 := by
  rintro f ⟨n, hn⟩
  have hle : U.I.map (MvPolynomial.map (Int.castRingHom ℚ)) ≤
      RingHom.ker (aeval (U.co φ) : MvPolynomial (Fin U.m) ℚ →ₐ[ℚ] O) := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    have h := RingHom.congr_fun (eval_co U φ) p
    rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hp, map_zero] at h
    exact h
  have h0 := RingHom.mem_ker.1 (hle hn)
  rw [map_pow] at h0
  exact eq_zero_of_pow_eq_zero h0

theorem map_component {σ R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (D : ℕ) (G : MvPolynomial σ R) :
    MvPolynomial.map f (homogeneousComponent D G) = homogeneousComponent D (MvPolynomial.map f G) := by
  refine MvPolynomial.ext _ _ fun a => ?_
  rw [coeff_map, coeff_homogeneousComponent, coeff_homogeneousComponent, coeff_map]
  split_ifs <;> simp

theorem exists_lift {g d n D : ℕ} (U : Univ g d) (G : MvPolynomial (Fin (n + 1)) U.R) (hG : G.IsHomogeneous D) :
    ∃ G' : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin U.m) ℚ), G'.IsHomogeneous D ∧
      ∀ (O : Type) [CommRing O] [Algebra ℚ O] (φ : U.R →+* O), spec (U.co φ) G' = MvPolynomial.map φ G := by
  obtain ⟨G₀, h₀⟩ := MvPolynomial.map_surjective (Ideal.Quotient.mk U.I) Ideal.Quotient.mk_surjective G
  refine ⟨MvPolynomial.map (MvPolynomial.map (Int.castRingHom ℚ)) (homogeneousComponent D G₀),
    (homogeneousComponent_isHomogeneous D G₀).map _, fun O _ _ φ => ?_⟩
  rw [spec, map_map, eval_co, ← map_map, map_component, h₀, homogeneousComponent_eq_self hG]

def minor {R ι κ : Type} [CommRing R] (o : κ → ι → R) (q : κ × ι × ι) : MvPolynomial ι R :=
  C (o q.1 q.2.1) * X q.2.2 - C (o q.1 q.2.2) * X q.2.1

theorem minor_homog {R ι κ : Type} [CommRing R] (o : κ → ι → R) (q : κ × ι × ι) : (minor o q).IsHomogeneous 1 :=
  (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)

theorem eval_minor {R T ι κ : Type} [CommRing R] [CommRing T] (φ : R →+* T) (o : κ → ι → R) (q : κ × ι × ι) (P : ι → T) :
    eval P (MvPolynomial.map φ (minor o q)) = φ (o q.1 q.2.1) * P q.2.2 - φ (o q.1 q.2.2) * P q.2.1 := by
  simp [minor]

theorem minor_zero {R T ι κ : Type} [CommRing R] [CommRing T] {φ : R →+* T} {o : κ → ι → R} {Q : ι → T}
    (h : ∀ j, ∃ c : T, φ ∘ o j = c • Q) (a : T) (q : κ × ι × ι) : eval (a • Q) (MvPolynomial.map φ (minor o q)) = 0 := by
  obtain ⟨c, hc⟩ := h q.1
  have h' : ∀ i, φ (o q.1 i) = c * Q i := congrFun hc
  rw [eval_minor, h', h', Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem of_minor_zero {R T ι κ : Type} [CommRing R] [CommRing T] {φ : R →+* T} {o : κ → ι → R} {Q P : ι → T}
    (h : ∀ j, ∃ c : T, φ ∘ o j = c • Q) (hu : ∃ j i, IsUnit (φ (o j i)))
    (hP : ∀ q, eval P (MvPolynomial.map φ (minor o q)) = 0) : ∃ a : T, P = a • Q := by
  obtain ⟨j, i, u, hu⟩ := hu
  obtain ⟨c, hc⟩ := h j
  have h' : ∀ i, φ (o j i) = c * Q i := congrFun hc
  refine ⟨(u⁻¹ : Tˣ) * c * P i, funext fun k => ?_⟩
  have h1 : φ (o j i) * P k - φ (o j k) * P i = 0 := (eval_minor φ o (j, i, k) P).symm.trans (hP _)
  rw [← hu, h'] at h1
  rw [Pi.smul_apply, smul_eq_mul]
  linear_combination (↑(u⁻¹ : Tˣ) : T) * h1 - P k * u.inv_mul

theorem specMap_id_eq₅ (R : Type) [CommRing R] : sp (RingHom.id R) = 𝟙 _ := Spec.map_id (.of R)

theorem pmap_π {S T : Type} [CommRing S] [CommRing T] (h : S →+* T) (N : ℕ) :
    pmap h N ≫ ProjSpace.π S N = ProjSpace.π T N ≫ sp h :=
  letI := h.toAlgebra
  (ProjSpace.isPullback_map S T N).w

theorem isHomogeneous_of_mem_vanishingForms {S : Type} [CommRing S] {N e : ℕ} {Z : Scheme.{0}} (ι : Z ⟶ PP S N) : ∀ F ∈ vanishingForms ι e, F.IsHomogeneous e :=
  fun _ hF => hF.1

theorem vanishingForms_subset_comp {S : Type} [CommRing S] {N e : ℕ} {Z Z' : Scheme.{0}} (a : Z' ⟶ Z) (ι : Z ⟶ PP S N) : vanishingForms ι e ⊆ vanishingForms (a ≫ ι) e := by
  rintro F ⟨hF, h⟩
  refine ⟨hF, fun i => ?_⟩
  exact (congrArg (a.app _) (h i)).trans (map_zero _)

theorem eq_one {S : Type} [CommRing S] {A T : Scheme.{0}} {f : A ⟶ Spec (.of S)} (L : RelativeGroupLaw S f) {t : T ⟶ Spec (.of S)}
    {x : SchemeHomOver t f} (h : x = L.mul t x x) : x.1 = t ≫ (L.one (𝟙 _)).1 := by
  have h1 : x = L.one t := by
    have h2 := L.mul_assoc t (L.inv t x) x x
    rwa [← h, L.inv_mul_cancel, L.one_mul] at h2
  rw [h1, ← L.one_natural (𝟙 _) t t (Category.comp_id t)]
  rfl

variable {g N d : ℕ}

theorem origin_π {S : Type} [CommRing S] (Y : Framed g N S) : origin Y ≫ ProjSpace.π S N = 𝟙 _ := by
  rw [origin, Category.assoc, Y.frame.toProj_π]
  exact (Y.L.one _).2

theorem origin_pmap {S T : Type} [CommRing S] [CommRing T] {h : S →+* T} {Y : Framed g N S} {Y' : Framed g N T}
    (hY : FramedPolarisedAbelianScheme.IsPullback h Y Y') : origin Y' ≫ pmap h N = sp h ≫ origin Y := by
  obtain ⟨e, he, hm, -, -, hp⟩ := hY
  have h1 := hm (𝟙 _) (Y'.L.one _) (Y'.L.one _)
  rw [Y'.L.one_mul] at h1
  have h2 : (Y'.L.one (𝟙 _)).1 ≫ e = (𝟙 _ ≫ sp h) ≫ (Y.L.one (𝟙 _)).1 :=
    eq_one Y.L (x := ⟨_, _⟩) (Subtype.ext h1)
  have h3 : Y'.frame.toProj ≫ pmap h N = e ≫ Y.frame.toProj := hp
  rw [origin, origin, Category.assoc, h3, ← Category.assoc, h2, Category.id_comp, Category.assoc]

structure Param (Y : Framed g N ℂ) (F : Frame g N d) : Prop where
  pt (w) : ∃ y : SchemeHomOver (𝟙 _) Y.f, IsCoords (y.1 ≫ Y.frame.toProj) (F.θ w)
  surj (y : SchemeHomOver (𝟙 _) Y.f) : ∃ w, IsCoords (y.1 ≫ Y.frame.toProj) (F.θ w)
  zero : IsCoords (origin Y) (F.θ 0)

theorem param (hP : SPoints) {S : Type} [CommRing S] {φ : S →+* ℂ} {𝒜 : Framed g N S} {Y : Framed g N ℂ} {F : Frame g N d}
    (hY : FramedPolarisedAbelianScheme.IsPullback φ 𝒜 Y) (pt : AppellHumbert₂.E g → SchemeHomOver (sp φ) 𝒜.f) (hs : Function.Surjective pt)
    (ha : ∀ v w, pt (v + w) = 𝒜.L.mul _ (pt v) (pt w)) (hc : ∀ w, IsCoords ((pt w).1 ≫ 𝒜.frame.toProj) (F.θ w)) : Param Y F := by
  have ho := origin_pmap hY
  obtain ⟨e, he, -, -, -, hp⟩ := hY
  have h3 : Y.frame.toProj ≫ pmap φ N = e ≫ 𝒜.frame.toProj := hp
  have key : ∀ (y : Spec (.of ℂ) ⟶ Y.A) w, y ≫ e = (pt w).1 → IsCoords (y ≫ Y.frame.toProj) (F.θ w) := fun y w hy => by
    rw [hP.2.1 S ℂ ℂ N φ, Category.assoc, h3, ← Category.assoc, hy]
    exact hc w
  refine ⟨fun w => ?_, fun y => ?_, ?_⟩
  · exact ⟨⟨he.lift (pt w).1 (𝟙 _) ((pt w).2.trans (Category.id_comp _).symm), he.lift_snd _ _ _⟩, key _ w (he.lift_fst _ _ _)⟩
  · obtain ⟨w, hw⟩ := hs ⟨y.1 ≫ e, by rw [Category.assoc, he.w, ← Category.assoc, y.2, Category.id_comp]⟩
    exact ⟨w, key _ w (congrArg Subtype.val hw).symm⟩
  · have h0 := ha 0 0
    rw [add_zero] at h0
    rw [hP.2.1 S ℂ ℂ N φ, ho, origin, ← Category.assoc, ← eq_one 𝒜.L h0]
    exact hc 0

namespace Param
variable {Y : Framed g N ℂ} {F : Frame g N d} (h : Param Y F) (hP : SPoints)
include h hP

theorem van_eq (e : ℕ) : (F.van e : Set (MvPolynomial (Fin (N + 1)) ℂ)) = vanishingForms Y.frame.toProj e := by
  ext G
  refine ⟨fun hG => hP.2.2 g N e ℂ Y G hG.1 fun y => ?_, fun hG => ⟨isHomogeneous_of_mem_vanishingForms _ G hG, ?_⟩⟩
  · obtain ⟨w, hw⟩ := h.surj y
    exact ⟨_, hw, hG.2 _ ⟨w, rfl⟩⟩
  · rintro _ ⟨w, rfl⟩
    obtain ⟨y, hy⟩ := h.pt w
    exact (hP.1 ℂ ℂ N e Y.A Y.frame.toProj (RingHom.id ℂ) _ _ Y.frame_isClosedImmersion
      (by rw [Category.assoc, Y.frame.toProj_π, y.2, specMap_id_eq₅]) hy).1 ⟨_, rfl⟩ e le_rfl G hG

variable {D : ℕ} (hG : GotzmannDegree g N D)
include hG

theorem mem_van {e : ℕ} (he : D ≤ e) {G : MvPolynomial (Fin (N + 1)) ℂ} (hh : G.IsHomogeneous e) :
    G ∈ F.van e ↔ G ∈ Ideal.span (vanishingForms Y.frame.toProj D) := by
  rw [← hG.gen Y e G he hh, ← h.van_eq hP]
  rfl

theorem span {S : Set (MvPolynomial (Fin (N + 1)) ℂ)} (hS : ∀ p ∈ S, p.IsHomogeneous D)
    (h' : Ideal.span (vanishingForms Y.frame.toProj D) = Ideal.span S) : F.van D = .span ℂ S := by
  refine le_antisymm (fun G hG' => mem_span hS (h' ▸ (h.mem_van hP hG le_rfl hG'.1).1 hG') hG'.1) (Submodule.span_le.2 fun p hp => ?_)
  exact (h.mem_van hP hG le_rfl (hS p hp)).2 (h' ▸ Ideal.subset_span hp)

theorem points (hC : VersalFamily.LCoords) {P : Fin (N + 1) → ℂ} (h0 : P ≠ 0) (hz : ∀ G ∈ Ideal.span (vanishingForms Y.frame.toProj D), eval P G = 0) :
    ∃ w, Same P (F.θ w) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  obtain ⟨y, hy, hc⟩ := (hC ℂ ℂ N).2.2.1 (RingHom.id ℂ) P ⟨i, Ne.isUnit hi⟩
  obtain ⟨x, rfl⟩ := (hP.1 ℂ ℂ N D Y.A Y.frame.toProj (RingHom.id ℂ) y P Y.frame_isClosedImmersion hy hc).2 fun e he G hG' =>
    hz G ((hG.gen Y e G he (isHomogeneous_of_mem_vanishingForms _ G hG')).1 hG')
  rw [Category.assoc, Y.frame.toProj_π, specMap_id_eq₅] at hy
  obtain ⟨w, hw⟩ := h.surj ⟨x, hy⟩
  obtain ⟨c, hc'⟩ := ((hC ℂ ℂ N).2.2.2 _ _ _ _ hc hw rfl).1 rfl
  exact ⟨w, h0, c, hc'⟩

theorem hilb (hN : N + 1 = d ^ g) {e : ℕ} (he : D ≤ e) : F.Hilb e := by
  obtain ⟨ev, hs, hk⟩ := hG.rank Y e he
  have : Module.Finite ℂ (homogeneousSubmodule (Fin (N + 1)) ℂ e) := .of_fg (homogeneousSubmodule_fg _ _ e)
  have h1 := ev.finrank_range_add_finrank_ker
  have h2 : LinearMap.ker ev = (F.van e).comap (homogeneousSubmodule (Fin (N + 1)) ℂ e).subtype := by
    ext p
    exact (hk p).trans (h.mem_van hP hG he p.2).symm
  have h3 : F.van e ≤ homogeneousSubmodule (Fin (N + 1)) ℂ e := inf_le_left
  rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_fin_fun, h2, (Submodule.comapSubtypeEquivOfLe h3).finrank_eq] at h1
  rw [Frame.Hilb, ← h1, mul_pow, ← hN]
  ring

theorem gen : F.van (D + 1) ≤ homogeneousSubmodule _ ℂ 1 * F.van D := by
  intro G hG'
  have h1 := mem_mul_span (k := 1) (isHomogeneous_of_mem_vanishingForms _) ((h.mem_van hP hG (Nat.le_succ D) hG'.1).1 hG') (by rw [add_comm 1 D]; exact hG'.1)
  rwa [← h.van_eq hP, Submodule.span_eq] at h1

theorem deform (hC : VersalFamily.LCoords) (hO : AbelianClosedFibreOpenness) {O : Type} [CommRing O] [IsLocalRing O] (ρ : O →+* ℂ) [IsLocalHom ρ]
    (S : Set (MvPolynomial (Fin (N + 1)) O)) (ε : Fin (N + 1) → O) (hρ : Function.Surjective ρ)
    (hS : ∀ p ∈ S, p.IsHomogeneous D ∧ eval ε p = 0) (h₁ : FreePiece (.span S) D ((N + 1) * D ^ g))
    (h₂ : FreePiece (.span S) (D + 1) ((N + 1) * (D + 1) ^ g)) (hv : F.van D = .span ℂ (MvPolynomial.map ρ '' S))
    (hε : Same (ρ ∘ ε) (F.θ 0)) : ∃ 𝒴 : Framed g N O, FramedPolarisedAbelianScheme.IsPullback ρ 𝒴 Y ∧
      Ideal.span (vanishingForms 𝒴.frame.toProj D) ≤ Ideal.span S ∧ IsCoords (origin 𝒴) ε := by
  obtain ⟨Z, ι, e, hι, hf, hl, he, hZ⟩ := hG.flat ρ S Y (fun p hp => (hS p hp).1) h₁ h₂ (by
    rw [← h.van_eq hP, hv, Ideal.map_span]
    exact Submodule.span_span_of_tower _ _ _)
  obtain ⟨h0, c, hc⟩ := hε
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  obtain ⟨y, hy, hε⟩ := (hC O O N).2.2.1 (RingHom.id O) ε ⟨i, IsUnit.of_map ρ _ (Ne.isUnit hi)⟩
  obtain ⟨s, rfl⟩ := (hP.1 O O N D Z ι (RingHom.id O) y ε hι hy hε).2 fun n hn G hG' =>
    eval_span (fun p hp => (hS p hp).2) ((hZ n G hn (isHomogeneous_of_mem_vanishingForms _ G hG')).1 hG')
  rw [specMap_id_eq₅] at hy
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact h0 (hc.trans (zero_smul _ _))
  have hs : sp ρ ≫ s ≫ ι = origin Y ≫ pmap ρ N := by
    refine ((hC O ℂ N).2.2.2 _ _ _ _ ((hC O O N).2.1 ℂ ρ _ _ hε) ((hP.2.1 O ℂ ℂ N ρ _ _).1 h.zero) ?_).2 ⟨Units.mk0 c hc0, hc⟩
    rw [Category.assoc, hy, Category.assoc, pmap_π, ← Category.assoc, origin_π, Category.id_comp, Category.comp_id]
  obtain ⟨𝒴, j, hj, ho, hY⟩ := hO g N O ℂ ρ Z ι s Y e hρ hι hf hl he ((Category.assoc _ _ _).symm.trans hy) (by
    rw [← cancel_mono ι, Category.assoc, Category.assoc, hs, he.2, origin, Category.assoc])
  refine ⟨𝒴, hY, Ideal.span_le.2 fun G hG' => ?_, ho ▸ hε⟩
  have h3 := vanishingForms_subset_comp j.inv _ hG'
  rw [← hj, j.inv_hom_id_assoc] at h3
  exact (hZ D G le_rfl (isHomogeneous_of_mem_vanishingForms _ G h3)).1 h3

end Param
end FamilyEquationsHilbertScheme
open FamilyEquationsHilbertScheme

theorem sEquations : VersalFamilyInputs → HilbertDegreeExists → SPoints → AbelianClosedFibreOpenness → SLocal → SEquations := by
  rintro ⟨hC, -, -, -, hV, -⟩ hH hP hO hL ℓ _ g d U ζ ε Da Φ W L
  obtain ⟨D, hD, hG⟩ := hH g U.N
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial (Fin (U.N + 1)) U.R)
    (vanishingForms U.𝒜.frame.toProj D)).1 (IsNoetherian.noetherian _)
  obtain ⟨G, hGs⟩ : ∃ G : Fin s.card → MvPolynomial (Fin (U.N + 1)) U.R, Set.range G = s :=
    ⟨Subtype.val ∘ s.equivFin.symm, by rw [EquivLike.range_comp]; exact Subtype.range_coe⟩
  have hGh : ∀ j, (G j).IsHomogeneous D := fun j => isHomogeneous_of_mem_vanishingForms _ _ (hs (hGs ▸ Set.mem_range_self j))
  have hbase : ∀ {T : Type} [CommRing T] {φ : U.R →+* T} {Y : Framed g U.N T}, FramedPolarisedAbelianScheme.IsPullback φ U.𝒜 Y →
      Ideal.span (vanishingForms Y.frame.toProj D) = Ideal.span (Set.range fun j => MvPolynomial.map φ (G j)) := fun {T _ φ Y} hY => by
    have h1 : Ideal.span (vanishingForms U.𝒜.frame.toProj D) = Ideal.span (Set.range G) := hGs ▸ hspan
    rw [hG.base φ _ _ hY, h1, Ideal.map_span, ← Set.range_comp]
    rfl
  choose G' hG'h hG' using fun j => exists_lift U (G j) (hGh j)
  obtain ⟨r, o, ho⟩ := (hL U.R U.R U.N (RingHom.id _) (origin U.𝒜) ((origin_π _).trans (specMap_id_eq₅ _).symm)).1
  have ho' : ∀ {T : Type} [CommRing T] [IsLocalRing T] {φ : U.R →+* T} {Y : Framed g U.N T} {Q},
      FramedPolarisedAbelianScheme.IsPullback φ U.𝒜 Y → IsCoords (origin Y) Q →
      (∀ j, ∃ c : T, φ ∘ o j = c • Q) ∧ ∃ j i, IsUnit (φ (o j i)) := fun {T _ _ φ Y Q} hY hQ =>
    ho T φ Q (origin_pmap hY ▸ (hP.2.1 _ T T _ φ _ _).1 hQ)
  choose M hMh hM using fun q => exists_lift U (minor o q) (minor_homog o q)
  obtain ⟨t, ⟨τ⟩⟩ := Finite.exists_equiv_fin (Fin r × Fin (U.N + 1) × Fin (U.N + 1))
  choose Y hY using fun z => FramedPolarisedAbelianScheme.exists_framedPolarised_isPullback (L.φ z) U.𝒜
  have hp : ∀ z, Param (N := U.N) (Y z) (Φ.fr z) := fun z => param hP (hY z) (L.pt z) (L.surj z) (L.add z) (L.coords z)
  have hGz : ∀ (z : Pts Da.family) j, spec (m := U.m) z.1 (G' j) = MvPolynomial.map (L.φ z) (G j) := fun z j =>
    (congrArg (fun x => spec (m := U.m) x (G' j)) (L.co z)).symm.trans (hG' j ℂ _)
  have hMz : ∀ (z : Pts Da.family) q, spec (m := U.m) z.1 (M q) = MvPolynomial.map (L.φ z) (minor o q) := fun z q =>
    (congrArg (fun x => spec (m := U.m) x (M q)) (L.co z)).symm.trans (hM q ℂ _)
  have hn : ∀ e : ℕ, (e * d) ^ g = (U.N + 1) * e ^ g := fun e => by rw [U.hN, mul_pow, mul_comm]
  refine ⟨{ D := D, two := hD, s := s.card, eqs := G', homog := hG'h, span := fun z => ?_, points := fun z P h0 hz => ?_
            hilb := fun z e he => (hp z).hilb hP hG U.hN he, gen := fun z => (hp z).gen hP hG
            t := t, org := fun k => M (τ.symm k), origin := fun z P h0 => ?_, deform := ?_ }⟩
  · refine ((hp z).span hP hG ?_ (hbase (hY z))).trans (congrArg (fun f => Submodule.span ℂ (Set.range f)) (funext (hGz z)).symm)
    rintro _ ⟨j, rfl⟩
    exact (hGh j).map _
  · refine (hp z).points hP hG hC h0 fun F hF => eval_span ?_ (hbase (hY z) ▸ hF)
    rintro _ ⟨j, rfl⟩
    exact (congrArg (eval P) (hGz z j)).symm.trans (hz j)
  · obtain ⟨h1, h2⟩ := ho' (hY z) (hp z).zero
    refine ⟨fun hz => ⟨h0, of_minor_zero h1 h2 fun q => ?_⟩, ?_⟩
    · obtain ⟨k, rfl⟩ := τ.symm.surjective q
      exact (congrArg (eval P) (hMz z _)).symm.trans (hz k)
    · rintro ⟨-, c, rfl⟩ k
      exact (congrArg (eval _) (hMz z _)).trans (minor_zero h1 c _)
  · intro O _ _ _ _ ρ _ S e z hρ hS h₁ h₂ hv he
    rw [hn] at h₁ h₂
    obtain ⟨𝒴, h𝒴, hI, hc⟩ := (hp z).deform hP hG hC hO ρ S e hρ hS h₁ h₂ hv he
    obtain ⟨φ, hφ, hφ'⟩ := ((hV g d U W O 𝒴).2 ℂ ρ (Y z) hρ h𝒴).2 _ (hY z)
    refine ⟨U.co φ, co_base U φ, ?_, fun j => ?_, fun k => ?_⟩
    · exact (congrArg U.co hφ).trans (L.co z)
    · have h1 : MvPolynomial.map φ (G j) ∈ Ideal.span (vanishingForms 𝒴.frame.toProj D) := by
        rw [hbase hφ']
        exact Ideal.subset_span ⟨j, rfl⟩
      rw [← hG' j O φ] at h1
      exact hI h1
    · have h1 := minor_zero (ho' hφ' hc).1 1 (τ.symm k)
      rw [← hM _ O φ] at h1
      exact (congrArg (fun P => eval P _) (one_smul O e)).symm.trans h1

end AbelianMotives.ClassicalResults₂.SiegelFamily
