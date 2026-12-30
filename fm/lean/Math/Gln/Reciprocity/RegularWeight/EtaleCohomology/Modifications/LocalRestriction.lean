import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.IntegralConnectedness
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.SpecialFibre
import Gln.Functoriality.SmallRank.EtaleCohomology.CohomologicalDimension.DirectedUnion
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.Statements
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.SupportFactorisation
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.ProetaleBaseChange
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace AffineCohomologyVanishing
variable {Λ : Type} [CommRing Λ]

theorem ring_side {B R A L : Type} [CommRing B] [HenselianLocalRing B] [CommRing A] [Field L]
    (s : B) (hs : s ∈ IsLocalRing.maximalIdeal B) (J : Ideal B) (hJ : J ≤ Ideal.span {s} * J)
    [CommRing R] [Algebra B R] [IsLocalization.Away s R] (f : R →+* A) (hf : f.IsIntegral) (ι : A →+* L)
    (hi : Function.Injective ι) (hcl : ∀ y : L, ι.IsIntegralElem y → y ∈ ι.range) :
    ConnectedSpace (PrimeSpectrum (A ⧸ J.map (f.comp (algebraMap B R)))) := by
  let _ : Algebra R A := f.toAlgebra
  let _ : Algebra B A := (f.comp (algebraMap B R)).toAlgebra
  have : IsScalarTower B R A := .of_algebraMap_eq' rfl
  let _ : Algebra A L := ι.toAlgebra
  let _ : Algebra B L := (ι.comp (algebraMap B A)).toAlgebra
  have : IsScalarTower B A L := .of_algebraMap_eq' rfl
  have : Nontrivial A := ι.domain_nontrivial
  refine EtaleDuality.IntegralQuotientConnected.conn (L := L) hs hJ (fun x => ?_) hi hcl
  obtain ⟨⟨_, n, rfl⟩, h⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (R := B) (Rₘ := R) (Submonoid.powers s) x (hf x)
  refine ⟨n, ?_⟩
  simpa [Submonoid.smul_def, Algebra.smul_def] using h

theorem core {n : ℕ} [Tor Λ n] {B : Type} [CommRing B] [HenselianLocalRing B] (s : B)
    (hs : s ∈ IsLocalRing.maximalIdeal B) (J : Ideal B) (hJ : J ≤ Ideal.span {s} * J) {Y Z' : SmallScheme₂} {L : Type}
    [Field L] (η : Sp L ⟶ Y) (ν : Y ⟶ Sp (Localization.Away s)) [IsIntegralHom ν] (a' : Z' ⟶ Y)
    (ν' : Z' ⟶ Sp (Localization.Away s ⧸ J.map (algebraMap B (Localization.Away s)))) (h : IsAbsolutelyIntegrallyClosed η)
    (sq : IsPullback ν' a' (specMapOfRingHom₂ (Ideal.Quotient.mk (J.map (algebraMap B (Localization.Away s))))) ν)
    (M : ModuleCat.{0} Λ) : (DerivedArrowOver.cst a' M).Acyc := by
  have := h.int
  have : IsAffine Y := isAffine_of_isAffineHom ν
  have : IsClosedImmersion a' := MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq
    (IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective)
  have : IsAffine Z' := isAffine_of_isAffineHom a'
  let f0 : Localization.Away s →+* Γ(Y, ⊤) := ν.appTop.hom.comp (Scheme.ΓSpecIso (.of (Localization.Away s))).inv.hom
  have hν : ν = Y.isoSpec.hom ≫ specMapOfRingHom₂ f0 := by
    have e := Scheme.toSpecΓ_naturality ν
    rw [← Scheme.isoSpec_hom, ← Scheme.isoSpec_hom, Scheme.isoSpec_Spec_hom] at e
    have e2 := congrArg (· ≫ Spec.map (Scheme.ΓSpecIso (.of (Localization.Away s))).inv) e
    simp only [Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id] at e2
    rw [e2]; rfl
  have hint : IsIntegralHom (specMapOfRingHom₂ f0) := by
    have e : specMapOfRingHom₂ f0 = Y.isoSpec.inv ≫ ν := by rw [hν, Iso.inv_hom_id_assoc]
    rw [e]; infer_instance
  have hf0 : f0.IsIntegral := IsIntegralHom.SpecMap_iff.1 hint
  have e0 : ⊤ ≤ η ⁻¹ᵁ (⊤ : Y.Opens) := fun _ _ => trivial
  have hconn := ring_side s hs J hJ f0 hf0 (AffineLineCharts.iota η ⊤ e0) (h.injective' ⊤ e0)
    (fun y hy => h.icl ⊤ e0 (isAffineOpen_top Y) y hy)
  set I' := J.map (f0.comp (algebraMap B (Localization.Away s))) with hI'
  have hr : ∀ y : Y, y ∈ Set.range a' ↔ I' ≤ (Y.isoSpec.hom y).asIdeal := by
    intro y
    have e1 : (ν y).asIdeal = (Y.isoSpec.hom y).asIdeal.comap f0 := by rw [hν]; rfl
    rw [hI', ← Ideal.map_map, Ideal.map_le_iff_le_comap, ← e1]
    constructor
    · rintro ⟨z, rfl⟩ r hr
      have e2 : ν (a' z) = specMapOfRingHom₂ (Ideal.Quotient.mk (J.map (algebraMap B (Localization.Away s)))) (ν' z) := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, sq.w]
      rw [e2]
      change Ideal.Quotient.mk (J.map (algebraMap B (Localization.Away s))) r ∈ (ν' z).asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hr]
      exact zero_mem _
    · intro hle
      have : ν y ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (J.map (algebraMap B (Localization.Away s))))) := by
        rw [_root_.range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
        exact hle
      obtain ⟨u, hu⟩ := this
      obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback sq u y hu
      exact ⟨z, hz⟩
  have hrng : Set.range ((a' ≫ Y.isoSpec.hom : Z' ⟶ Spec (.of Γ(Y, ⊤))) : Z' → PrimeSpectrum Γ(Y, ⊤)) =
      Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I')) := by
    rw [_root_.range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    ext p
    constructor
    · rintro ⟨z, rfl⟩
      exact (hr (a' z)).1 ⟨z, rfl⟩
    · intro hp
      obtain ⟨y, rfl⟩ := Y.isoSpec.hom.surjective p
      obtain ⟨z, rfl⟩ := (hr y).2 hp
      exact ⟨z, rfl⟩
  have hind : Topology.IsInducing ((a' ≫ Y.isoSpec.hom : Z' ⟶ Spec (.of Γ(Y, ⊤))) : Z' → PrimeSpectrum Γ(Y, ⊤)) :=
    (a' ≫ Y.isoSpec.hom).isClosedEmbedding.isInducing
  have hpre : PreconnectedSpace Z' := by
    refine ⟨hind.isPreconnected_image.1 ?_⟩
    rw [Set.image_univ, hrng]
    exact isPreconnected_range (PrimeSpectrum.continuous_comap _)
  have hne : Nonempty Z' := by
    obtain ⟨p⟩ := hconn.toNonempty
    have : PrimeSpectrum.comap (Ideal.Quotient.mk I') p ∈ Set.range ((a' ≫ Y.isoSpec.hom : Z' ⟶ Spec (.of Γ(Y, ⊤))) : Z' → PrimeSpectrum Γ(Y, ⊤)) :=
      hrng ▸ ⟨p, rfl⟩
    exact ⟨this.choose⟩
  have hsurj : Function.Surjective a'.appTop.hom := a'.app_surjective ⊤ (isAffineOpen_top Y)
  exact AffineLineCharts.acyc_of_fibre (N := n) h a' M hne (fun f y y' => f.apply_eq_of_preconnectedSpace y y')
    (fun q hq => acyclic_const_isAffine_of_isAbsIntClosedQuotient (n := n) (AffineLineCharts.isAbsIntClosedQuotient_of_surjective₂ (h.isAbsIntClosedQuotient_of_isAffineOpen ⊤ (isAffineOpen_top Y)) _ hsurj) M q hq)

theorem subsingleton_cohomology_of_vanishing_on_zeroLocus {n : ℕ} (Λ : Type) [CommRing Λ] [Tor Λ n] (B : Type) [CommRing B] [HenselianLocalRing B] (s : B)
    (J : Ideal B) (hs : s ∈ IsLocalRing.maximalIdeal B) (hJ : J ≤ Ideal.span {s} * J) (K : D Λ (Sp (Localization.Away s)))
    (hK : Bdd K) (hV : VanOn K (PrimeSpectrum.zeroLocus (J.map (algebraMap B (Localization.Away s))))) (m : ℤ) :
    Subsingleton (EtaleHypercohomology K m) := by
  have ha : AcycMap Λ (specMapOfRingHom₂ (Ideal.Quotient.mk (J.map (algebraMap B (Localization.Away s))))) :=
    gabber _ fun Y Z' L _ η ν _ a' ν' h sq M => AffineCohomologyVanishing.core s hs J hJ η ν a' ν' h sq M
  have hz : IsZero ((derivedEtalePullback Λ (specMapOfRingHom₂ (Ideal.Quotient.mk (J.map (algebraMap B (Localization.Away s)))))).obj K) :=
    isZero_of_small _ fun x _ => (hV (x.map _) (by
      intro r hr
      change Ideal.Quotient.mk _ r ∈ x.pt.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hr]
      exact zero_mem _)).of_iso ((derivedPullbackCompIso Λ x.x _ _ rfl).app K)
  have := subsingleton_HH_of_isZero hz m
  exact ((ha K hK) m m (zero_add m)).1.subsingleton
section push
open IsLocalRing

theorem isZero_of_cart' {X Y : SmallScheme₂} {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f 0 K L} (h : φ.IsCartesianOfDegree)
    (hz : IsZero ((derivedEtalePullback Λ f).obj L)) : IsZero K := by
  have : IsIso (φ.hom : (derivedEtalePullback Λ f).obj L ⟶ K⟦(0 : ℤ)⟧) := h
  have h1 : IsZero (K⟦(0 : ℤ)⟧) := hz.of_iso (asIso φ.hom).symm
  exact h1.of_iso ((shiftFunctorZero _ ℤ).app K).symm

theorem acyc_of_sub {X Y : SmallScheme₂} {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f 0 K L)
    (hK : ∀ m, Subsingleton (EtaleHypercohomology K m)) (hL : ∀ m, Subsingleton (EtaleHypercohomology L m)) : φ.Acyc := by
  intro m k h
  have := hK k
  have := hL m
  exact ⟨fun a b _ => Subsingleton.elim a b, fun c => ⟨0, Subsingleton.elim _ _⟩⟩

theorem sub_of_iso {X Y : SmallScheme₂} {f : X ⟶ Y} [IsIso f] {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f 0 K L} (h : φ.IsCartesianOfDegree)
    (hK : ∀ m, Subsingleton (EtaleHypercohomology K m)) (m : ℤ) : Subsingleton (EtaleHypercohomology L m) := by
  have := hK m
  exact (((DerivedArrowOver.isPush_iff_isCartesianOfDegree φ).2 h).acyc m m (zero_add m)).1.subsingleton

variable {O A : Type} [CommRing O] [IsLocalRing O] [CommRing A] [Algebra O A] (σ : A)

theorem push_lim {N : ℕ} [Tor Λ N] {R : Type} [CommRing R] (b : A →+* R) (δ : R →+* Localization.Away σ)
    (hδ : δ.comp b = algebraMap A _) (hloc : @IsLocalization.Away R _ (b σ) (Localization.Away σ) _ δ.toAlgebra)
    (hdiv : (maximalIdeal O).map (b.comp (algebraMap O A)) ≤
      Ideal.span {b σ} * (maximalIdeal O).map (b.comp (algebraMap O A)))
    (J : D Λ (Sp A)) (hJ : Bdd J) (hV : VanOn J (PrimeSpectrum.zeroLocus ((maximalIdeal O).map (algebraMap O A))))
    (n : ℤ) :
    Function.Bijective fun c : PullbackHypercohomologyAlong J (specMapOfRingHom₂ b) n => c.res (specMapOfRingHom₂ δ) (specMapOfRingHom₂ (algebraMap A (Localization.Away σ)))
      (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hδ]) := by
  let L := Localization.Away σ
  let _ : Algebra R L := δ.toAlgebra
  have : IsOpenImmersion (specMapOfRingHom₂ δ) := IsOpenImmersion.of_isLocalization (S := L) (b σ)
  have hk : ∀ 𝔭 : PrimeSpectrum R, EtaleDuality.AffineMixedExtensionVanishing.pt 𝔭 ∈ Set.range (specMapOfRingHom₂ δ) ↔ b σ ∉ 𝔭.asIdeal := by
    intro 𝔭
    have := PrimeSpectrum.localization_away_comap_range L (b σ)
    have h2 : 𝔭 ∈ Set.range (PrimeSpectrum.comap (algebraMap R L)) ↔
        𝔭 ∈ (PrimeSpectrum.basicOpen (b σ) : Set _) := by rw [← this]
    exact h2
  have hh : specMapOfRingHom₂ δ ≫ specMapOfRingHom₂ b = specMapOfRingHom₂ (algebraMap A L) := by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hδ]
  have hφc := DerivedArrowOver.tr_isCartesianOfDegree J (specMapOfRingHom₂ δ) (specMapOfRingHom₂ b) (specMapOfRingHom₂ (algebraMap A L)) hh
  have : IsQuasiCompactSeparated (Sp R) := ⟨inferInstance, inferInstance⟩
  have : IsQuasiCompactSeparated (Sp L) := ⟨inferInstance, inferInstance⟩
  have hKb : Bdd ((derivedEtalePullback Λ (specMapOfRingHom₂ (algebraMap A L))).obj J) := (DerivedArrowOver.cart_isCartesianOfDegree _ J).bdd hJ
  have hLb : Bdd ((derivedEtalePullback Λ (specMapOfRingHom₂ b)).obj J) := (DerivedArrowOver.cart_isCartesianOfDegree _ J).bdd hJ
  have hsup : ∀ 𝔭 : Ideal R, b σ ∈ 𝔭 → ∀ a ∈ maximalIdeal O, b (algebraMap O A a) ∈ 𝔭 := by
    intro 𝔭 h a ha
    have h1 : b.comp (algebraMap O A) a ∈ Ideal.span {b σ} * (maximalIdeal O).map (b.comp (algebraMap O A)) :=
      hdiv (Ideal.mem_map_of_mem (b.comp (algebraMap O A)) ha)
    have h2 : Ideal.span {b σ} * (maximalIdeal O).map (b.comp (algebraMap O A)) ≤ Ideal.span {b σ} :=
      Ideal.mul_le.2 fun r hr s _ => Ideal.mul_mem_right s _ hr
    have h3 : Ideal.span {b σ} ≤ 𝔭 := (Ideal.span_singleton_le_iff_mem 𝔭).2 h
    exact h3 (h2 h1)
  suffices hp : (DerivedArrowOver.tr J (specMapOfRingHom₂ δ) (specMapOfRingHom₂ b) (specMapOfRingHom₂ (algebraMap A L)) hh).IsPush by
    exact hp.acyc n n (zero_add n)
  refine DerivedArrowOver.isPush_of_strLoc _ hKb hLb (fun _ => True) (fun M h => isZero_of_small M fun x _ => h x trivial) ?_
  intro x _ E _ _ g r hpe hg _ X' p' g' K' L' φ' ψ χ hbc
  obtain ⟨ψ0, rfl⟩ : ∃ ψ0 : R →+* E, specMapOfRingHom₂ ψ0 = g :=
    ⟨(Spec.preimage g).hom, by
      change Spec.map (CommRingCat.ofHom (Spec.preimage g).hom) = g
      rw [CommRingCat.ofHom_hom, Spec.map_preimage]⟩
  obtain ⟨ι, sq⟩ := EtaleDuality.AffineMixedExtensionVanishing.exists_sq ψ0 (b σ) (specMapOfRingHom₂ δ) hk
  let e := algebraMap E (Localization.Away (ψ0 (b σ)))
  obtain ⟨θ, hθ1, hθ2⟩ : ∃ θ : Sp (Localization.Away (ψ0 (b σ))) ≅ X', θ.hom ≫ g' = ι ∧ θ.hom ≫ p' = specMapOfRingHom₂ e :=
    ⟨_, IsPullback.isoIsPullback_hom_fst _ _ sq hbc.sq, IsPullback.isoIsPullback_hom_snd _ _ sq hbc.sq⟩
  by_cases hs : ψ0 (b σ) ∈ maximalIdeal E
  · have hbL : Bdd L' := hbc.c₂.bdd hLb
    have hσx : b σ ∈ (x.pt : PrimeSpectrum R).asIdeal := by
      have e1 : x.pt = specMapOfRingHom₂ ψ0 (specMapOfRingHom₂ (r.comp (IsLocalRing.residue E)) (IsLocalRing.closedPoint x.Ω)) := by
        unfold GPt.pt
        rw [← hg]
        rfl
      rw [e1]
      have h3 : r (IsLocalRing.residue E (ψ0 (b σ))) = 0 := by
        rw [(IsLocalRing.residue_eq_zero_iff _).2 hs, map_zero]
      show r (IsLocalRing.residue E (ψ0 (b σ))) ∈ IsLocalRing.maximalIdeal x.Ω
      rw [h3]
      exact Ideal.zero_mem _
    have hzx : IsZero ((derivedEtalePullback Λ (x.x ≫ specMapOfRingHom₂ b)).obj J) := by
      refine hV (x.map (specMapOfRingHom₂ b)) ?_
      refine (PrimeSpectrum.mem_zeroLocus _ _).2 ?_
      intro z hz
      have h4 : Ideal.map (algebraMap O A) (maximalIdeal O) ≤ Ideal.comap b (x.pt : PrimeSpectrum R).asIdeal :=
        Ideal.map_le_iff_le_comap.2 fun w hw => hsup _ hσx w hw
      exact h4 hz
    have hc1 := DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree (specMapOfRingHom₂ (r.comp (IsLocalRing.residue E))) L') hbc.c₂ rfl (zero_add 0)
    have hc2 := DerivedArrowOver.IsCartesianOfDegree.comp hc1 (DerivedArrowOver.cart_isCartesianOfDegree (specMapOfRingHom₂ b) J) rfl (zero_add 0)
    have hz0 : IsZero ((derivedEtalePullback Λ (specMapOfRingHom₂ (r.comp (IsLocalRing.residue E)))).obj L') :=
      isZero_of_cart' hc2 (by rw [hg]; exact hzx)
    have hL' : ∀ m, Subsingleton (EtaleHypercohomology L' m) := fun m => by
      have := subsingleton_HH_of_isZero hz0 m
      exact ((acycMap_sh (Λ := Λ) E r L' hbL) m m (zero_add m)).1.subsingleton
    let I := (maximalIdeal O).map (ψ0.comp (b.comp (algebraMap O A)))
    have hI : I ≤ Ideal.span {ψ0 (b σ)} * I := by
      have := Ideal.map_mono (f := ψ0) hdiv
      rwa [Ideal.map_mul, Ideal.map_span, Set.image_singleton, Ideal.map_map] at this
    have hΞ := DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree θ.hom K') hbc.c₁ rfl
      (zero_add 0)) (DerivedArrowOver.cart_isCartesianOfDegree (specMapOfRingHom₂ (algebraMap A L)) J) rfl (zero_add 0)
    have hF : (θ.hom ≫ g') ≫ specMapOfRingHom₂ (algebraMap A L) = specMapOfRingHom₂ ((e.comp ψ0).comp b) := by
      rw [hθ1, ← hh, ← Category.assoc, sq.w, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
    have hbK : Bdd ((derivedEtalePullback Λ θ.hom).obj K') := hΞ.bdd hJ
    have hvan : VanOn ((derivedEtalePullback Λ θ.hom).obj K') (PrimeSpectrum.zeroLocus (I.map e)) := by
      intro u hu
      have hc3 := DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree u.x _) hΞ rfl (zero_add 0)
      refine isZero_of_cart' hc3 ?_
      refine hV (u.map ((θ.hom ≫ g') ≫ specMapOfRingHom₂ (algebraMap A L))) ?_
      rw [hF]
      refine (PrimeSpectrum.mem_zeroLocus _ _).2 ?_
      intro z hz
      have hu' := (PrimeSpectrum.mem_zeroLocus _ _).1 hu
      have h4 : Ideal.map (algebraMap O A) (maximalIdeal O) ≤
          Ideal.comap ((e.comp ψ0).comp b) (u.pt : PrimeSpectrum _).asIdeal :=
        Ideal.map_le_iff_le_comap.2 fun w hw =>
          hu' (Ideal.mem_map_of_mem e (Ideal.mem_map_of_mem (ψ0.comp (b.comp (algebraMap O A))) hw))
      exact h4 hz
    have hK'' := subsingleton_cohomology_of_vanishing_on_zeroLocus Λ E (ψ0 (b σ)) I hs hI _ hbK hvan
    have hK' : ∀ m, Subsingleton (EtaleHypercohomology K' m) := fun m => by
      have := hK'' m
      exact (((DerivedArrowOver.isPush_iff_isCartesianOfDegree (DerivedArrowOver.cartesianArrow θ.hom K')).2 (DerivedArrowOver.cart_isCartesianOfDegree _ _)).acyc m m
        (zero_add m)).1.subsingleton
    exact acyc_of_sub φ' hK' hL'
  · have hu : IsUnit (ψ0 (b σ)) := by
      by_contra h
      exact hs ((mem_maximalIdeal _).2 h)
    let eq := IsLocalization.atUnits E (Submonoid.powers (ψ0 (b σ))) (S := Localization.Away (ψ0 (b σ)))
      ((Submonoid.powers_le).2 ((IsUnit.mem_submonoid_iff _).2 hu))
    have he : e = (eq : E →+* Localization.Away (ψ0 (b σ))) := RingHom.ext fun z => (eq.commutes z).symm
    have : IsIso (CommRingCat.ofHom e) := by
      rw [he]
      exact (RingEquiv.toCommRingCatIso eq.toRingEquiv).isIso_hom
    have : IsIso (specMapOfRingHom₂ e) := inferInstance
    have hp' : p' = θ.inv ≫ specMapOfRingHom₂ e := by rw [← hθ2, Iso.inv_hom_id_assoc]
    have : IsIso p' := by
      rw [hp']
      infer_instance
    have h1 : (φ'.comp χ (g' ≫ specMapOfRingHom₂ δ) 0 hbc.sq.w.symm).IsCartesianOfDegree := by
      rw [hbc.w]
      exact DerivedArrowOver.IsCartesianOfDegree.comp hbc.c₁ hφc rfl (zero_add 0)
    have h2 : φ'.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ h1 hbc.c₂
    exact ((DerivedArrowOver.isPush_iff_isCartesianOfDegree φ').2 h2).acyc

end push

end AffineCohomologyVanishing
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CoconeSupportRestriction
open ChartSequenceCone ChartToLocalisationMap

section lim
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {k : ℕ} (s : Fin k → A) {t u : ℕ → O}
  (ht : ∀ m, t m = u m * t (m + 1))
include ht

theorem lamc_succ_comp_tr (m : ℕ) : (chartToLocalization s (t (m + 1))).comp (tr s ht m) = chartToLocalization s (t m) :=
  uniq s (by rw [RingHom.comp_assoc, tr_inc, lamc_comp_inc, lamc_comp_inc]) (fun j => by
    rw [← RingHom.comp_apply, RingHom.comp_assoc, tr_inc, lamc_comp_inc]
    exact s_unit s j)

def canonicalCocone : Cocone (seq s ht) where
  pt := CommRingCat.of (Lc s)
  ι := NatTrans.ofSequence (fun m => CommRingCat.ofHom (chartToLocalization s (t m))) fun m => by
    rw [seq_succ]
    exact (CommRingCat.ofHom_comp (tr s ht m) (chartToLocalization s (t (m + 1)))).symm.trans
      ((congrArg CommRingCat.ofHom (lamc_succ_comp_tr s ht m)).trans (Category.comp_id _).symm)

def dl : ChartLimitRing s ht →+* Lc s := (colimit.desc (seq s ht) (canonicalCocone s ht)).hom

theorem dl_comp_ci (m : ℕ) : (dl s ht).comp (ci s ht m) = chartToLocalization s (t m) := by
  have := colimit.ι_desc (canonicalCocone s ht) m
  exact congrArg CommRingCat.Hom.hom this

theorem comp_eq_algebraMap : (dl s ht).comp (sig s ht) = algebraMap A (Lc s) := by
  rw [← ci_inc s ht 0, ← RingHom.comp_assoc, dl_comp_ci, lamc_comp_inc]

theorem limitRing_ringHom_ext {T : Type} [CommRing T] {f g : ChartLimitRing s ht →+* T} (h : ∀ m, f.comp (ci s ht m) = g.comp (ci s ht m)) :
    f = g := by
  have := colimit.hom_ext (F := seq s ht) (f := CommRingCat.ofHom f) (f' := CommRingCat.ofHom g) (fun m => by
    apply CommRingCat.hom_ext
    exact h m)
  exact congrArg CommRingCat.Hom.hom this

theorem isLoc : @IsLocalization.Away (ChartLimitRing s ht) _ (sig s ht (∏ j, s j)) (Lc s) _ (dl s ht).toAlgebra := by
  let _ := (dl s ht).toAlgebra
  let M := Localization.Away (sig s ht (∏ j, s j))
  have hg : IsUnit ((dl s ht) (sig s ht (∏ j, s j))) := by
    rw [← RingHom.comp_apply, comp_eq_algebraMap]
    exact IsLocalization.Away.algebraMap_isUnit _
  have hg' : IsUnit (((algebraMap (ChartLimitRing s ht) M).comp (sig s ht)) (∏ j, s j)) := by
    rw [RingHom.comp_apply]
    exact IsLocalization.Away.algebraMap_isUnit _
  let f : M →+* Lc s := IsLocalization.Away.lift (sig s ht (∏ j, s j)) hg
  let g : Lc s →+* M := IsLocalization.Away.lift (∏ j, s j) hg'
  have hf : f.comp (algebraMap (ChartLimitRing s ht) M) = dl s ht := IsLocalization.Away.lift_comp _ hg
  have hg2 : g.comp (algebraMap A (Lc s)) = (algebraMap (ChartLimitRing s ht) M).comp (sig s ht) :=
    IsLocalization.Away.lift_comp _ hg'
  have hsu : ∀ j, IsUnit ((algebraMap (ChartLimitRing s ht) M).comp (sig s ht) (s j)) := fun j =>
    isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem s (Finset.mem_univ j))) hg'
  have hfg : f.comp g = RingHom.id _ := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (∏ j, s j)) ?_
    rw [RingHom.comp_assoc, hg2, ← RingHom.comp_assoc, hf, comp_eq_algebraMap, RingHom.id_comp]
  have hgd : g.comp (dl s ht) = algebraMap (ChartLimitRing s ht) M := by
    refine limitRing_ringHom_ext s ht fun m => uniq s ?_ ?_
    · rw [RingHom.comp_assoc, ci_inc, RingHom.comp_assoc, comp_eq_algebraMap, hg2, RingHom.comp_assoc, ci_inc]
    · intro j
      have e : ((g.comp (dl s ht)).comp (ci s ht m)).comp (inc s (t m)) = (algebraMap (ChartLimitRing s ht) M).comp (sig s ht) := by
        rw [RingHom.comp_assoc, ci_inc, RingHom.comp_assoc, comp_eq_algebraMap, hg2]
      have h1 := hsu j
      rw [← e] at h1
      exact h1
  have hgf : g.comp f = RingHom.id _ := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (sig s ht (∏ j, s j))) ?_
    rw [RingHom.comp_assoc, hf, hgd, RingHom.id_comp]
  let e : M ≃ₐ[ChartLimitRing s ht] Lc s :=
    { toFun := f
      invFun := g
      left_inv := fun x => RingHom.congr_fun hgf x
      right_inv := fun x => RingHom.congr_fun hfg x
      map_mul' := map_mul f
      map_add' := map_add f
      commutes' := fun r => RingHom.congr_fun hf r }
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers (sig s ht (∏ j, s j))) e

end lim

section indep
variable {Λ : Type} [CommRing Λ] {O A : Type} [CommRing O] [IsLocalRing O] [CommRing A] [Algebra O A]

theorem res_inj (J : D Λ (Sp A)) (hV : VanOn J (PrimeSpectrum.zeroLocus ((maximalIdeal O).map (algebraMap O A))))
    {T : Type} [CommRing T] (a : A →+* T) (I : Ideal T)
    (hI : ∀ p : PrimeSpectrum T, ¬ I ≤ p.asIdeal → ∀ x ∈ maximalIdeal O, a (algebraMap O A x) ∈ p.asIdeal) (n : ℤ) :
    Function.Injective fun c : PullbackHypercohomologyAlong J (specMapOfRingHom₂ a) n => c.res (specMapOfRingHom₂ (Ideal.Quotient.mk I)) (specMapOfRingHom₂ ((Ideal.Quotient.mk I).comp a))
      (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]) := by
  have hc := DerivedArrowOver.tr_isCartesianOfDegree J (specMapOfRingHom₂ (Ideal.Quotient.mk I)) (specMapOfRingHom₂ a) (specMapOfRingHom₂ ((Ideal.Quotient.mk I).comp a))
    (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp])
  have hv : VanOn ((derivedEtalePullback Λ (specMapOfRingHom₂ a)).obj J) (Set.range (specMapOfRingHom₂ (Ideal.Quotient.mk I)))ᶜ := by
    intro x hx
    have hr := range_comap_of_surjective (T ⧸ I) (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    rw [Ideal.mk_ker] at hr
    have h1 : ¬ I ≤ (x.pt : PrimeSpectrum T).asIdeal := by
      intro h
      apply hx
      have h2 : (x.pt : PrimeSpectrum T) ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) := by
        rw [hr]
        exact h
      exact h2
    have h3 : (x.map (specMapOfRingHom₂ a)).pt ∈ PrimeSpectrum.zeroLocus ((maximalIdeal O).map (algebraMap O A) : Set A) := by
      refine (PrimeSpectrum.mem_zeroLocus _ _).2 ?_
      intro z hz
      have h4 : Ideal.map (algebraMap O A) (maximalIdeal O) ≤ Ideal.comap a (x.pt : PrimeSpectrum T).asIdeal :=
        Ideal.map_le_iff_le_comap.2 fun w hw => hI _ h1 w hw
      exact h4 hz
    exact (hV _ h3).of_iso ((derivedPullbackCompIso Λ x.x (specMapOfRingHom₂ a) _ rfl).app J)
  have : IsClosedImmersion (specMapOfRingHom₂ (Ideal.Quotient.mk I)) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hp := DerivedArrowOver.IsCartesianOfDegree.isPush_closed hc hv
  exact ((hp.acyc) n n (zero_add n)).1

theorem res_eq (J : D Λ (Sp A)) (hV : VanOn J (PrimeSpectrum.zeroLocus ((maximalIdeal O).map (algebraMap O A))))
    {T' T : Type} [CommRing T'] [CommRing T] (a' : A →+* T') (a : A →+* T) (τ₁ τ₂ : T' →+* T)
    (h₁ : τ₁.comp a' = a) (h₂ : τ₂.comp a' = a) (I : Ideal T)
    (hI : ∀ p : PrimeSpectrum T, ¬ I ≤ p.asIdeal → ∀ x ∈ maximalIdeal O, a (algebraMap O A x) ∈ p.asIdeal)
    (he : (Ideal.Quotient.mk I).comp τ₁ = (Ideal.Quotient.mk I).comp τ₂) (n : ℤ) (y : PullbackHypercohomologyAlong J (specMapOfRingHom₂ a') n) :
    y.res (specMapOfRingHom₂ τ₁) (specMapOfRingHom₂ a) (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h₁]) =
      y.res (specMapOfRingHom₂ τ₂) (specMapOfRingHom₂ a) (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h₂]) := by
  apply res_inj J hV a I hI n
  simp only
  rw [PullbackHypercohomologyAlong.res_res, PullbackHypercohomologyAlong.res_res]
  congr 1
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, he]

end indep

section chart

variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {k : ℕ} (s : Fin k → A)

def tor (t' : O) : Ideal (NaiveChartFamily A s t') :=
  RingHom.ker (algebraMap (NaiveChartFamily A s t') (Localization.Away (algebraMap A (NaiveChartFamily A s t') (∏ j, s j))))

theorem mk_eq {t t' : O} (τ₁ τ₂ : NaiveChartFamily A s t →+* NaiveChartFamily A s t')
    (h₁ : τ₁.comp (algebraMap A _) = algebraMap A _) (h₂ : τ₂.comp (algebraMap A _) = algebraMap A _) :
    (Ideal.Quotient.mk (tor s t')).comp τ₁ = (Ideal.Quotient.mk (tor s t')).comp τ₂ := by
  have e1 : ((Ideal.Quotient.mk (tor s t')).comp τ₁).comp (inc s t) =
      ((Ideal.Quotient.mk (tor s t')).comp τ₂).comp (inc s t) := by
    rw [RingHom.comp_assoc, RingHom.comp_assoc]
    exact congrArg (RingHom.comp (Ideal.Quotient.mk (tor s t'))) (h₁.trans h₂.symm)
  refine ChartSequenceCone.hom_ext (T := NaiveChartFamily A s t' ⧸ tor s t') e1 fun i => ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq, tor, RingHom.mem_ker]
  let T := NaiveChartFamily A s t'
  let e := algebraMap T (Localization.Away (algebraMap A T (∏ j, s j)))
  have hu : IsUnit (e (algebraMap A T (s i))) :=
    isUnit_of_dvd_unit (map_dvd _ (map_dvd _ (Finset.dvd_prod_of_mem s (Finset.mem_univ i))))
      (IsLocalization.Away.algebraMap_isUnit _)
  refine hu.mul_left_cancel ?_
  rw [mul_zero, ← map_mul, mul_sub]
  have g1 := congrArg τ₁ (gen_rel s t i)
  have g2 := congrArg τ₂ (gen_rel s t i)
  rw [map_mul] at g1 g2
  have a1 : τ₁ (inc s t (s i)) = algebraMap A T (s i) := RingHom.congr_fun h₁ _
  have a2 : τ₂ (inc s t (s i)) = algebraMap A T (s i) := RingHom.congr_fun h₂ _
  have b1 : τ₁ (inc s t (algebraMap O A t)) = algebraMap A T (algebraMap O A t) := RingHom.congr_fun h₁ _
  have b2 : τ₂ (inc s t (algebraMap O A t)) = algebraMap A T (algebraMap O A t) := RingHom.congr_fun h₂ _
  rw [a1, b1] at g1
  rw [a2, b2] at g2
  rw [g1, g2, sub_self, map_zero]

variable [IsLocalRing O] [IsDomain O]

theorem supp (ν : TraitValuation O) {t' : O} (ht' : t' ≠ 0) (p : PrimeSpectrum (NaiveChartFamily A s t'))
    (hp : ¬ tor s t' ≤ p.asIdeal) :
    ∀ x ∈ maximalIdeal O, algebraMap A (NaiveChartFamily A s t') (algebraMap O A x) ∈ p.asIdeal := by
  intro x hx
  obtain ⟨z, hz, hzp⟩ := Set.not_subset.1 hp
  rw [SetLike.mem_coe, tor, RingHom.mem_ker,
    IsLocalization.map_eq_zero_iff (Submonoid.powers (algebraMap A (NaiveChartFamily A s t') (∏ j, s j)))] at hz
  obtain ⟨⟨_, d, rfl⟩, hd⟩ := hz
  have h1 : algebraMap A (NaiveChartFamily A s t') (∏ j, s j) ^ d ∈ p.asIdeal :=
    (p.isPrime.mem_or_mem (hd.symm ▸ p.asIdeal.zero_mem)).resolve_right hzp
  exact ChartToLocalisationMap.mem_of_sig ν s (algebraMap A _) (gen s t') ht' (gen_rel s t') p.asIdeal
    (p.isPrime.mem_of_pow_mem d h1) hx

theorem res_comp {Λ : Type} [CommRing Λ] {X T T' T'' : SmallScheme₂} (K : D Λ X) {a : T ⟶ X} {n : ℤ} (c : PullbackHypercohomologyAlong K a n) (b : T' ⟶ T)
    (a' : T' ⟶ X) (b' : T'' ⟶ T') (a'' : T'' ⟶ X) (bb : T'' ⟶ T) (h : b ≫ a = a') (h' : b' ≫ a' = a'')
    (h'' : bb ≫ a = a'') (e : b' ≫ b = bb) : (c.res b a' h).res b' a'' h' = c.res bb a'' h'' := by
  subst e
  exact PullbackHypercohomologyAlong.res_res c b a' b' a'' h h'

end chart

end CoconeSupportRestriction

theorem locKm (Λ : Type) [CommRing Λ] (l : ℕ) {e : ℕ} [Coef Λ l e] : NaiveChartFamilyLocalProperty Λ l := by
  intro O K _ _ _ _ _ hl hlift ν A _ _ k s t u ht0 ht hval lam hlam J hJ hV n
  have : IsDomain O := Trait.dom (K := K)
  have : ∀ i, IsQuasiCompactSeparated ((ChartSequenceCone.tw s ht).obj i).left := ChartSequenceCone.qcqs_tower_obj s ht
  have : ∀ {i j : ℕᵒᵖ} (a : i ⟶ j), IsAffineHom ((ChartSequenceCone.tw s ht).map a).left := fun a => ChartSequenceCone.tw_aff s ht a
  have hdiv := ChartToLocalisationMap.le_sig ν s (ChartSequenceCone.sig s ht) ht0 hval (ChartSequenceCone.wi s ht) (ChartSequenceCone.sig_mul_wi s ht)
  have hbij := AffineCohomologyVanishing.push_lim (∏ j, s j) (ChartSequenceCone.sig s ht) (CoconeSupportRestriction.dl s ht) (CoconeSupportRestriction.comp_eq_algebraMap s ht) (CoconeSupportRestriction.isLoc s ht)
    hdiv J hJ hV n
  have hlc : ∀ m, specMapOfRingHom₂ (lam m) = specMapOfRingHom₂ (CoconeSupportRestriction.dl s ht) ≫ ((ChartSequenceCone.cn s ht).π.app (op m)).left := by
    intro m
    change _ = specMapOfRingHom₂ (CoconeSupportRestriction.dl s ht) ≫ specMapOfRingHom₂ (ChartSequenceCone.ci s ht m)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, CoconeSupportRestriction.dl_comp_ci, ChartToLocalisationMap.eq_lamc_of_comp_algebraMap s (lam m) (hlam m)]
  refine ⟨fun z => ?_, fun m y hy0 => ?_⟩
  · obtain ⟨w, hw⟩ := hbij.2 z
    obtain ⟨i, y, hy⟩ := lim_surj (ChartSequenceCone.tw s ht) (ChartSequenceCone.cn s ht) (ChartSequenceCone.chartConeIsLimit s ht) J hJ n w
    refine ⟨i.unop, y, ?_⟩
    rw [← hw, ← hy]
    exact (CoconeSupportRestriction.res_comp J y _ _ _ _ _ _ _ _ (hlc i.unop).symm).symm
  · have hw1 : y.res ((ChartSequenceCone.cn s ht).π.app (op m)).left (specMapOfRingHom₂ (ChartSequenceCone.sig s ht)) (Over.w _) = 0 := by
      apply hbij.1
      exact ((CoconeSupportRestriction.res_comp J y _ _ _ _ _ _ _ _ (hlc m).symm).trans hy0).trans (PullbackHypercohomologyAlong.res_zero _ _ _).symm
    obtain ⟨j, a, hj⟩ := lim_inj (ChartSequenceCone.tw s ht) (ChartSequenceCone.cn s ht) (ChartSequenceCone.chartConeIsLimit s ht) J hJ n (op m) y hw1
    refine ⟨j.unop, leOfHom a.unop, fun τ hτ => ?_⟩
    have hτ2 : ((ChartSequenceCone.seq s ht).map a.unop).hom.comp (algebraMap A (NaiveChartFamily A s (t m))) =
        algebraMap A (NaiveChartFamily A s (t j.unop)) := by
      have e1 : (ChartSequenceCone.toSeq s ht).app m ≫ (ChartSequenceCone.seq s ht).map a.unop = (ChartSequenceCone.toSeq s ht).app j.unop :=
        ((ChartSequenceCone.toSeq s ht).naturality a.unop).symm.trans (Category.id_comp _)
      exact congrArg CommRingCat.Hom.hom e1
    rw [CoconeSupportRestriction.res_eq J hV _ _ τ _ hτ hτ2 _ (CoconeSupportRestriction.supp s ν (ht0 _)) (CoconeSupportRestriction.mk_eq s τ _ hτ hτ2) n y]
    exact hj
end NearbyCycles
end
end
