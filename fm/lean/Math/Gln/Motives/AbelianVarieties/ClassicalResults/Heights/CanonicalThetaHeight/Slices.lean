import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.FibresOverModuli
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.Nullstellensatz
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.GotzmannNumber
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.HomogeneousCoordinates
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.GoodLocusInvariant
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.ReframeExists
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.LinearChangeOfSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.StabilizerIffSliceTrivialCommRing

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian MvPolynomial HomogeneousLocalization Matrix
open ShtukaTheory.Abelian (HomologyBasisIndex Qbar Family Same)
open VersalFamily (Framed sp PP IsCoords Univ Versal Data Good GoodAt)
open SiegelFamily (SPoints pmap)
open SiegelFamily.BaseFibresOverModuli SiegelFamily.ProjectivePointsNullstellensatz

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ModuliBaseSlices

theorem coords_linMap {S T : Type} [CommRing S] [CommRing T] {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) S) (hM : IsUnit M)
    (φ : S →+* T) (y : Spec (.of T) ⟶ PP S N) (P : Fin (N + 1) → T) (hy : y ≫ ProjSpace.π S N = sp φ) (hP : IsCoords y P)
    (j : Fin (N + 1)) (hj : IsUnit ((M.map φ *ᵥ P) j)) : IsCoords (y ≫ ProjSpace.linMap S N M hM) (M.map φ *ᵥ P) := by
  obtain ⟨i, ψ, rfl, hu, hψ⟩ := hP
  obtain rfl := eq_of_specMap_eq₇ ((chart_π i ψ).symm.trans hy)
  have hm (l) : ProjSpace.linSubst S N M (X l) ∈ homogeneousSubmodule (Fin (N + 1)) S 1 :=
    (ProjSpace.linSubst S N M).map_mem (ProjSpace.X_mem_one S N l)
  have he (l) : ψ (frac i ((mem_homogeneousSubmodule _ _).1 (hm l))) * P i = (M.map (ψ.comp (algebraMap S (StandardChartRing S N i))) *ᵥ P) l := by
    have := map_frac i ψ hψ ((mem_homogeneousSubmodule _ _).1 (hm l))
    rw [pow_one] at this
    rw [this, ProjSpace.linSubst_X, ProjSpace.linForm, eval₂_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [eval₂_mul, eval₂_C, eval₂_X]; rfl
  let a := awayMap (homogeneousSubmodule (Fin (N + 1)) S) (hm j) (rfl : X i * ProjSpace.linSubst S N M (X j) = _)
  let b := awayMap (homogeneousSubmodule (Fin (N + 1)) S) (ProjSpace.X_mem_one S N i) (mul_comm (X i) (ProjSpace.linSubst S N M (X j)))
  obtain ⟨χ, hχ⟩ : ∃ χ : Away (homogeneousSubmodule (Fin (N + 1)) S) (X i * ProjSpace.linSubst S N M (X j)) →+* T, χ.comp a = ψ := by
    let _ := a.toAlgebra
    let _ := Away.isLocalization_mul (ProjSpace.X_mem_one S N i) (hm j) rfl one_ne_zero
    have e : Away.isLocalizationElem (ProjSpace.X_mem_one S N i) (hm j) = frac i ((mem_homogeneousSubmodule _ _).1 (hm j)) := by
      apply HomogeneousLocalization.val_injective
      simp [Away.val_mk]
    have u : IsUnit (ψ (Away.isLocalizationElem (ProjSpace.X_mem_one S N i) (hm j))) := by
      rw [e]
      exact (IsUnit.mul_iff.1 (he j ▸ hj)).1
    exact ⟨IsLocalization.Away.lift _ u, IsLocalization.Away.lift_comp _ u⟩
  have hr (l) : b (Away.map (ProjSpace.linSubst S N M) (X j) (ProjSpace.ratio S N j l)) * a (frac i ((mem_homogeneousSubmodule _ _).1 (hm j))) =
      a (frac i ((mem_homogeneousSubmodule _ _).1 (hm l))) := by
    have e (k) : frac i ((mem_homogeneousSubmodule _ _).1 (hm k)) = Away.mk _ (ProjSpace.X_mem_one S N i) 1 _ (hm k) := rfl
    apply HomogeneousLocalization.val_injective
    rw [e, e, ProjSpace.ratio, Away.map_mk]
    simp only [a, b, val_mul, awayMap_mk, Away.val_mk, Localization.mk_mul]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
    ring
  refine ⟨j, (χ.comp b).comp (Away.map (ProjSpace.linSubst S N M) (X j)), ?_, hj, fun l => ?_⟩
  · have h1 : sp a ≫ ch S N i = sp b ≫ Proj.awayι _ _ (hm j) one_pos :=
      (Proj.SpecMap_awayMap_awayι _ (ProjSpace.X_mem_one S N i) one_pos (hm j) rfl).trans
        (Proj.SpecMap_awayMap_awayι _ (hm j) one_pos (ProjSpace.X_mem_one S N i) (mul_comm _ _)).symm
    have h2 : Proj.awayι _ _ (hm j) one_pos ≫ ProjSpace.linMap S N M hM = sp (Away.map (ProjSpace.linSubst S N M) (X j)) ≫ ch S N j :=
      Proj.awayι_comp_map (ProjSpace.linSubst S N M) (ProjSpace.irrelevant_le_map_linSubst S N M hM) one_pos (X j) (ProjSpace.X_mem_one S N j)
    rw [← hχ, ← sp_comp, ← sp_comp, ← sp_comp, Category.assoc (sp χ), h1]
    simp only [Category.assoc, h2]
  · rw [← he, ← he, ← mul_assoc, ← RingHom.congr_fun hχ, ← RingHom.congr_fun hχ]
    simp only [RingHom.comp_apply]
    rw [← map_mul, hr]

section Law
variable {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (.of S)} (L : RelativeGroupLaw S f) (s : SchemeHomOver (𝟙 _) f)

abbrev sec {T : Scheme.{0}} (t : T ⟶ Spec (.of S)) : SchemeHomOver t f := schemeHomOverComp t (Category.comp_id t) s

theorem sec_inv {T : Scheme.{0}} (t : T ⟶ Spec (.of S)) : sec (L.inv _ s) t = L.inv t (sec s t) := by
  let _ := L.pointGroup t
  refine eq_inv_of_mul_eq_one_left (?_ : L.mul t _ _ = L.one t)
  rw [← L.mul_natural, L.inv_mul_cancel, L.one_natural]

theorem sec_natural {T T' : Scheme.{0}} {t : T ⟶ Spec (.of S)} {t' : T' ⟶ Spec (.of S)} (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') :
    schemeHomOverComp ψ hψ (sec s t) = sec s t' :=
  Subtype.ext ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ s.1) hψ))

def recentre : RelativeGroupLaw S f where
  mul t x y := L.mul t x (L.mul t (L.inv t (sec s t)) y)
  one t := sec s t
  inv t x := L.mul t (sec s t) (L.mul t (L.inv t x) (sec s t))
  mul_assoc t x y z := by simp only [L.mul_assoc]
  one_mul t x := by rw [← L.mul_assoc, L.mul_inv_cancel, L.one_mul]
  mul_one t x := by rw [L.inv_mul_cancel, L.mul_one]
  inv_mul_cancel t x := by
    rw [L.mul_assoc, L.mul_assoc, ← L.mul_assoc t (sec s t) _ x, L.mul_inv_cancel, L.one_mul, L.inv_mul_cancel, L.mul_one]
  mul_natural t t' ψ hψ x y := by rw [L.mul_natural, L.mul_natural, ← sec_inv, ← sec_inv, sec_natural]

theorem recentre_mulRight {T : Scheme.{0}} (t : T ⟶ Spec (.of S)) (y : SchemeHomOver t f) :
    (recentre L s).mulRight t y = L.mulRight t (L.mul t (L.inv t (sec s t)) y) := by
  have h := L.mul_natural t (pullback.snd f t ≫ t) (pullback.snd f t) rfl (L.inv t (sec s t)) y
  rw [← sec_inv, sec_natural, sec_inv, sec_inv] at h
  exact congrArg (fun u => (L.mul (pullback.snd f t ≫ t) (L.fstPoint t) u).1) h.symm
end Law

section Framed
variable {g N : ℕ} {S : Type} [CommRing S] (X : Framed g N S) (s : SchemeHomOver (𝟙 _) X.f)

def recentred : Framed g N S where
  A := X.A
  f := X.f
  L := recentre X.L s
  comm t x y := by
    change X.L.mul t x (X.L.mul t _ y) = X.L.mul t y (X.L.mul t _ x)
    rw [X.comm t _ y, X.comm t _ x, ← X.L.mul_assoc, ← X.L.mul_assoc, X.comm t x y]
  bundle := X.bundle
  dim_fibre := X.dim_fibre
  P _ := (recentre X.L s).one _
  P_torsion _ := (recentre X.L s).nsmul_unit _ _
  P_indep _ _ _ _ _ _ _ := Subsingleton.elim _ _
  P_span k _ _ sk Q hQ := by
    rw [RelativeGroupLaw.nsmul_one_apply] at hQ
    refine ⟨0, ?_⟩
    let _ := (recentre X.L s).pointGroup (sp sk)
    refine Eq.trans (List.prod_eq_one fun x hx => ?_) hQ.symm
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact pow_zero _
  pol := X.pol
  pol_isInvertible := X.pol_isInvertible
  pol_veryAmple := X.pol_veryAmple
  pol_finrank := X.pol_finrank
  frame := X.frame
  frame_isClosedImmersion := X.frame_isClosedImmersion
  frame_basis := X.frame_basis

theorem good_recentred {d : ℕ} (hX : Good d X) : Good d (recentred X s) := by
  refine ⟨hX.1, fun k _ _ φ (y : SchemeHomOver (sp φ) X.f) hy => ?_⟩
  have h1 : (recentre X.L s).IsInStabilizer X.pol (sp φ) y :=
    (Polarisation.isInStabilizer_iff_locIsoOnBase_pullback_sliceAt_mumfordBundle_unit_of_commRing S X.f (recentre X.L s) X.pol
      X.pol_isInvertible k (sp φ) y).2 hy
  have h2 : X.L.IsInStabilizer X.pol (sp φ) (X.L.mul _ (X.L.inv _ (sec s (sp φ))) y) := by
    rw [RelativeGroupLaw.IsInStabilizer, ← recentre_mulRight]
    exact h1
  have h3 := hX.2 k φ _ ((Polarisation.isInStabilizer_iff_locIsoOnBase_pullback_sliceAt_mumfordBundle_unit_of_commRing S X.f X.L X.pol
      X.pol_isInvertible k (sp φ) _).1 h2)
  let _ := X.L.pointGroup (sp φ)
  exact (VersalFamily.GoodnessInvariance.nsmul_eq_one_iff X.L (recentre X.L s) (sp φ) (sp φ) (X.L.mul _ (X.L.inv _ (sec s (sp φ))))
    (fun a b => (X.L.mul_assoc _ _ _ _).symm) (mul_right_injective (X.L.inv _ (sec s (sp φ)))) d y).2 h3

def Par (h : S →+* ℂ) (θ : AppellHumbert₂.E g → Fin (N + 1) → ℂ) (y : AppellHumbert₂.E g) : Prop :=
  ∃ q : AppellHumbert₂.E g → SchemeHomOver (sp h) X.f, Function.Surjective q ∧ q y = X.L.one _ ∧ ∀ w, IsCoords ((q w).1 ≫ X.frame.toProj) (θ w)

variable {X}

theorem par_of_isPullback (hP : SPoints) {R : Type} [CommRing R] {𝒜 : Framed g N R} {φ : R →+* S}
    (hX : FramedPolarisedAbelianScheme.IsPullback φ 𝒜 X) (h : S →+* ℂ) {θ : AppellHumbert₂.E g → Fin (N + 1) → ℂ} {ψ : R →+* ℂ} (hψ : h.comp φ = ψ)
    (p : AppellHumbert₂.E g → SchemeHomOver (sp ψ) 𝒜.f) (hs : Function.Surjective p) (h0 : 𝒜.L.mul _ (p 0) (p 0) = p 0)
    (hc : ∀ w, IsCoords ((p w).1 ≫ 𝒜.frame.toProj) (θ w)) : Par X h θ 0 := by
  subst hψ
  obtain ⟨G, hG, hmul, -, -, hfr⟩ := hX
  have hw (w) : (p w).1 ≫ 𝒜.f = sp h ≫ sp φ := (p w).2.trans (sp_comp _ _).symm
  obtain ⟨q, hq⟩ : ∃ q : AppellHumbert₂.E g → SchemeHomOver (sp h) X.f, ∀ w, (q w).1 ≫ G = (p w).1 :=
    ⟨fun w => ⟨hG.lift (p w).1 (sp h) (hw w), hG.lift_snd _ _ _⟩, fun w => hG.lift_fst _ _ _⟩
  have hinj (x y : SchemeHomOver (sp h) X.f) (h : x.1 ≫ G = y.1 ≫ G) : x = y :=
    Subtype.ext (hG.hom_ext h (x.2.trans y.2.symm))
  refine ⟨q, fun x => ?_, eq_one_of_mul_self _ _ (hinj _ _ ?_), fun w => ?_⟩
  · obtain ⟨w, hw⟩ := hs ⟨x.1 ≫ G, by rw [Category.assoc, hG.w, ← Category.assoc, x.2, sp_comp]⟩
    exact ⟨w, hinj _ _ ((hq w).trans (congrArg Subtype.val hw))⟩
  · exact (hmul _ _ _).trans ((mul_congr 𝒜.L _ _ (p 0) (p 0) (hq 0) (hq 0)).trans ((congrArg Subtype.val h0).trans (hq 0).symm))
  · have hfr' : X.frame.toProj ≫ pmap φ N = G ≫ 𝒜.frame.toProj := hfr
    rw [hP.2.1 R S ℂ N φ, Category.assoc, hfr', ← Category.assoc, hq]
    exact hc w

theorem over_π {h : S →+* ℂ} (x : SchemeHomOver (sp h) X.f) : (x.1 ≫ X.frame.toProj) ≫ ProjSpace.π S N = sp h := by
  rw [Category.assoc, X.frame.toProj_π, x.2]

theorem par_recentred (hC : VersalFamily.LCoords) (hP : SPoints) {h : S →+* ℂ} {θ y₀} (hX : Par X h θ y₀) (hi : Function.Injective h) (y)
    (P : Fin (N + 1) → S) (hu : ∃ i, IsUnit (P i)) (hy : Same (h ∘ P) (θ y)) : ∃ s, Par (recentred X s) h θ y := by
  obtain ⟨q, hs, -, hc⟩ := hX
  obtain ⟨u, hu₁, hu₂⟩ := (hC S S N).2.2.1 (RingHom.id S) P hu
  have c := (hC S S N).2.1 ℂ h u P hu₂
  have o : (sp h ≫ u) ≫ ProjSpace.π S N = sp h := by rw [Category.assoc, hu₁, sp_comp, RingHom.comp_id]
  have e := (eq_iff_same hC c (hc y) (o.trans (over_π _).symm)).2 hy
  obtain ⟨s, rfl⟩ := (hP.1 S S N 0 X.A X.frame.toProj (RingHom.id S) u P X.frame_isClosedImmersion hu₁ hu₂).2 fun n hn F hF => hi <| by
    rw [eval₂_comp_left, RingHom.comp_id, map_zero]
    exact (hP.1 S ℂ N 0 X.A X.frame.toProj h _ _ X.frame_isClosedImmersion o c).1 ⟨_, e.symm⟩ n hn F hF
  rw [Category.assoc, X.frame.toProj_π] at hu₁
  have := X.frame_isClosedImmersion
  rw [← Category.assoc, cancel_mono] at e
  exact ⟨⟨s, hu₁.trans (Spec.map_id _)⟩, q, hs, Subtype.ext e.symm, hc⟩

theorem par_reframe {h : S →+* ℂ} {θ y} {d : ℕ} (hX : Par X h θ y) (hg : Good d X) (γ : Matrix (Fin (N + 1)) (Fin (N + 1)) S) (hγ : IsUnit γ) :
    ∃ X' : Framed g N S, Good d X' ∧ Par X' h (fun w => γ.map h *ᵥ θ w) y := by
  obtain ⟨q, hs, h0, hc⟩ := hX
  obtain ⟨_, F, h₁, h₂, rfl, hF⟩ := FramedPolarisedAbelianScheme.exists_isChangeOfFrame X γ hγ
  refine ⟨⟨X.toPolarisedAbelianScheme, F, h₁, h₂⟩, hg, q, hs, h0, fun w => ?_⟩
  have e := Scheme.Modules.ProjPresentation.toProj_eq_comp_linMap_of_sigma_eq_sum_smul X.frame F γ hγ hF
  have hne : γ.map h *ᵥ θ w ≠ 0 := fun h0 =>
    ne_zero (hc w) (Matrix.mulVec_injective_of_isUnit (hγ.map h.mapMatrix) (h0.trans (Matrix.mulVec_zero _).symm))
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  change IsCoords ((q w).1 ≫ F.toProj) _
  rw [e, ← Category.assoc]
  exact coords_linMap γ hγ h _ _ (over_π _) (hc w) j (IsUnit.mk0 _ hj)

theorem same_of_par (hC : VersalFamily.LCoords) {h : S →+* ℂ} {θ θ' y y'} (p : Par X h θ y) (p' : Par X h θ' y') :
    (∀ w, ∃ w', Same (θ w) (θ' w')) ∧ Same (θ y) (θ' y') := by
  obtain ⟨q, -, h0, hc⟩ := p
  obtain ⟨q', hs, h0', hc'⟩ := p'
  have key (w w') (e : q w = q' w') : Same (θ w) (θ' w') :=
    (eq_iff_same hC (hc w) (hc' w') (by rw [e])).1 (by rw [e])
  refine ⟨fun w => ?_, key y y' (h0.trans h0'.symm)⟩
  obtain ⟨w', e⟩ := hs (q w)
  exact ⟨w', key w w' e.symm⟩
end Framed

section Cover
variable {g d : ℕ} {U : Univ g d} (W : Versal U)

def Slice {S : Type} [CommRing S] (k : Fin (W.n + 1) × Fin W.r) (x : Fin U.m → S) : Prop :=
  x (W.e (.inl k.1)) = 1 ∧ ∀ i, i ≠ k.2 → x (W.e (.inr i)) = 0

theorem slice_iff (k) (x : Fin U.m → ℂ) : (∀ f ∈ vanishingIdeal ℚ {x : Fin U.m → ℂ | Slice W k x}, aeval x f = 0) ↔ Slice W k x := by
  refine ⟨fun h => ⟨?_, fun i hi => ?_⟩, fun h f hf => mem_vanishingIdeal_iff.1 hf x h⟩
  · have := h (X (W.e (.inl k.1)) - 1) (mem_vanishingIdeal_iff.2 fun y hy => by rw [map_sub, aeval_X, map_one, hy.1, sub_self])
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at this
  · have := h (X (W.e (.inr i))) (mem_vanishingIdeal_iff.2 fun y hy => by rw [aeval_X, hy.2 i hi])
    rwa [aeval_X] at this

theorem exists_slice (hC : VersalFamily.LCoords) (hI : VersalFamily.LInvariant) {S : Type} [CommRing S] [IsLocalRing S] (Y : Framed g U.N S) (hY : Good d Y) :
    ∃ (φ : U.R →+* S) (k : _), Slice W k (U.co φ) ∧ FramedPolarisedAbelianScheme.IsPullback φ U.𝒜 Y := by
  obtain ⟨P₀, hP₀⟩ := (hC ℤ S W.n).1 (W.pt.cl Y ≫ W.em) ‹_›
  obtain ⟨j, u, hu⟩ : ∃ j, IsUnit (P₀ j) := by
    obtain ⟨j, -, -, h, -⟩ := hP₀
    exact ⟨j, h⟩
  have hP := isCoords_smul hP₀ u⁻¹.isUnit
  have hV := (W.mem S Y).2 hY
  obtain ⟨i, c, hc⟩ := W.cover.unit S _ _ hV hP
  obtain ⟨φ, hφ, hφ'⟩ := (W.cover.points S _ _ (Pi.single i (c⁻¹ : Sˣ))).2 ⟨hV, hP, by
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul]) (fun hi => absurd (Finset.mem_univ i) hi),
      Pi.single_eq_same, ← hc, Units.inv_mul]⟩
  refine ⟨φ, (j, i), ⟨(hφ' _).trans ?_, fun i' hi => (hφ' _).trans (Pi.single_eq_of_ne hi _)⟩, isPullback_of_cl W hI φ hφ⟩
  rw [Sum.elim_inl, Pi.smul_apply, ← hu, smul_eq_mul, Units.inv_mul]

theorem slice_unique (k) (x x' : Fin U.m → ℂ) (h : Slice W k x) (h' : Slice W k x') (e : Same (x ∘ W.e ∘ .inl) (x' ∘ W.e ∘ .inl))
    (r : ∑ i, x (W.e (.inr i)) * aeval (x ∘ W.e ∘ .inl) (W.f i) = 1) (r' : ∑ i, x' (W.e (.inr i)) * aeval (x' ∘ W.e ∘ .inl) (W.f i) = 1) :
    x = x' := by
  obtain ⟨-, c, e⟩ := e
  have hc : x (W.e (.inl k.1)) = c * x' (W.e (.inl k.1)) := congrFun e k.1
  rw [h.1, h'.1, mul_one] at hc
  rw [← hc, one_smul] at e
  rw [Fintype.sum_eq_single k.2 fun i hi => by rw [h.2 i hi, zero_mul], e] at r
  rw [Fintype.sum_eq_single k.2 fun i hi => by rw [h'.2 i hi, zero_mul]] at r'
  funext a
  obtain ⟨a | a, rfl⟩ := W.e.surjective a
  · exact congrFun e a
  · obtain rfl | hi := eq_or_ne a k.2
    · exact (eq_inv_of_mul_eq_one_left r).trans (eq_inv_of_mul_eq_one_left r').symm
    · rw [h.2 a hi, h'.2 a hi]

theorem exists_descent {S T : Type} [CommRing S] [CommRing T] (h : S →+* T) (hi : Function.Injective h) (ψ : U.R →+* T) (x : Fin U.m → S)
    (hx : U.co ψ = h ∘ x) : ∃ φ : U.R →+* S, h.comp φ = ψ := by
  have e : h.comp (eval₂Hom (Int.castRingHom S) x) = ψ.comp (Ideal.Quotient.mk _) :=
    MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => by
      rw [RingHom.comp_apply, eval₂Hom_X']
      exact (congrFun hx i).symm
  refine ⟨Ideal.Quotient.lift U.I (eval₂Hom (Int.castRingHom S) x) fun p hp => hi ?_, Ideal.Quotient.ringHom_ext e⟩
  rw [map_zero, ← RingHom.comp_apply, e, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hp, map_zero]
end Cover

end ModuliBaseSlices
open ModuliBaseSlices

theorem sSlices : SSlices := by
  intro ℓ _ g d U ζ ε D Φ W L
  have hC := VersalFamily.coords
  have hH := SiegelFamily.sHilb
  have hP : SPoints := ⟨fun _ _ _ _ _ D _ ι φ y P _ hy hP => points D ι φ y P hy hP, fun _ _ _ _ _ _ _ h y P => coords_pmap h y P,
    fun _ _ _ _ _ _ Y _ hF H => by
      have := Y.bundle.smooth
      have : IsReduced Y.A := isReduced_of_smooth_of_field Y.f
      exact nullstellensatz hC Y.frame.toProj Y.f Y.frame.toProj_π hF fun p hp => H ⟨p, hp⟩⟩
  have hI := VersalFamily.invariant
  have par {S : Type} [CommRing S] (h : S →+* ℂ) (φ : U.R →+* S) (z) (e : h.comp φ = L.φ z) (Y : Framed g U.N S)
      (hY : FramedPolarisedAbelianScheme.IsPullback φ U.𝒜 Y) : Par Y h (Φ.fr z).θ 0 :=
    par_of_isPullback hP hY h e (L.pt z) (L.surj z) (by rw [← L.add, add_zero]) (L.coords z)
  refine ⟨⟨(W.n + 1) * W.r, fun k => vanishingIdeal ℚ {x : Fin U.m → ℂ | Slice W (finProdFinEquiv.symm k) x},
    fun k z z' h h' e => ?_, fun S _ _ _ h x z y P γ hi hz hu hy hγ => ?_⟩⟩
  · obtain ⟨Y, hY⟩ := FramedPolarisedAbelianScheme.exists_framedPolarised_isPullback (L.φ z) U.𝒜
    obtain ⟨Y', hY'⟩ := FramedPolarisedAbelianScheme.exists_framedPolarised_isPullback (L.φ z') U.𝒜
    have hi := iso_of_param hC hH hP (param_link hP L z hY) (param_link hP L z' hY') e.1 e.2.1 e.2.2
    have e : W.pt.cl Y = W.pt.cl Y' := congrArg Subtype.val (W.fine.pt_iso ℂ _ Y Y' hi)
    rw [cl_pullback W _ hY, cl_pullback W _ hY'] at e
    exact Subtype.ext (slice_unique W _ _ _ ((slice_iff W _ _).1 h) ((slice_iff W _ _).1 h')
      ((eq_iff_same hC (cover_point W _ _ (L.co z)).2.1 (cover_point W _ _ (L.co z')).2.1 (specZIsTerminal.hom_ext _ _)).1 (by rw [e]))
      (cover_point W _ _ (L.co z)).2.2 (cover_point W _ _ (L.co z')).2.2)
  · obtain ⟨φ, hφ⟩ := exists_descent h hi (L.φ z) x ((L.co z).trans hz)
    obtain ⟨Y, hY⟩ := FramedPolarisedAbelianScheme.exists_framedPolarised_isPullback φ U.𝒜
    have gY : Good d Y := ⟨map_natCast φ d ▸ U.good.1.map φ, fun k _ _ ψ => ((hI g U.N d _ U.𝒜).1 S k φ Y ψ hY).2 (U.good.2 k _)⟩
    obtain ⟨s, p₁⟩ := par_recentred hC hP (par h φ z hφ Y hY) hi y P hu hy
    obtain ⟨Y', gY', p₂⟩ := par_reframe p₁ (good_recentred Y s gY) γ hγ
    obtain ⟨φ', k, hk, hY'⟩ := exists_slice W hC hI Y' gY'
    obtain ⟨z', hz'⟩ := L.φ.surjective (h.comp φ')
    have e : z'.1 = h ∘ U.co φ' := (L.co z').symm.trans (congrArg U.co hz')
    refine ⟨U.co φ', z', finProdFinEquiv k, e, (slice_iff W _ _).2 ?_, same_of_par hC p₂ (par h φ' z' hz'.symm Y' hY')⟩
    rw [Equiv.symm_apply_apply]
    exact ⟨(congrFun e _).trans ((congrArg h hk.1).trans h.map_one), fun i hi => (congrFun e _).trans ((congrArg h (hk.2 i hi)).trans h.map_zero)⟩

end AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
