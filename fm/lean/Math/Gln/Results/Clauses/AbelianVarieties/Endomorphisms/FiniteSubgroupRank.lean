import Gln.Results.Clauses.AbelianVarieties.Statements.HomomorphismSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj

namespace FiniteSubgroupRank
variable {k : Type} [Field k]

theorem ringHom_ext [IsAlgClosed k] {R L : Type} [CommRing R] [IsLocalRing R] [Algebra k R] [Module.Finite k R] [Field L] (f g : R →+* L)
    (h : f.comp (algebraMap k R) = g.comp (algebraMap k R)) : f = g := by
  have : IsArtinianRing R := IsArtinianRing.of_finite k R
  have hk : ∀ (u : R →+* L) (x : R), x ∈ IsLocalRing.maximalIdeal R → u x = 0 := fun u x hx => by
    have hp : (RingHom.ker u).IsPrime := RingHom.ker_isPrime u
    have hm : (RingHom.ker u).IsMaximal := IsArtinianRing.isMaximal_of_isPrime _
    rwa [← IsLocalRing.eq_maximalIdeal hm] at hx
  have hfin : Module.Finite k (IsLocalRing.ResidueField R) :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom k R (IsLocalRing.ResidueField R)).toLinearMap IsLocalRing.residue_surjective
  ext r
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := IsLocalRing.ResidueField R)).2 (IsLocalRing.residue R r)
  have hm : r - algebraMap k R c ∈ IsLocalRing.maximalIdeal R := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, ← hc, sub_eq_zero]
    rfl
  have h1 := hk f _ hm
  have h2 := hk g _ hm
  rw [map_sub, sub_eq_zero] at h1 h2
  rw [h1, h2]
  exact DFunLike.congr_fun h c

theorem point_ext [IsAlgClosed k] {R L : Type} [CommRing R] [IsLocalRing R] [Algebra k R] [Module.Finite k R] [Field L] (a b : Spec (.of L) ⟶ Spec (.of R))
    (h : a ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) = b ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))) : a = b := by
  obtain ⟨a, rfl⟩ := Spec.map_surjective a
  obtain ⟨b, rfl⟩ := Spec.map_surjective b
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_injective.eq_iff] at h
  congr 1
  exact CommRingCat.hom_ext (ringHom_ext (k := k) _ _ (congrArg CommRingCat.Hom.hom h))

theorem spec_self : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k)) := Spec.map_id _

def toBasePoint (T : Over (Spec (.of k))) : T ⟶ specAlong (algebraMap k k) := Over.homMk T.hom (by
  change T.hom ≫ Spec.map _ = T.hom
  rw [spec_self, Category.comp_id])

theorem toPt_unique {T : Over (Spec (.of k))} (a : T ⟶ specAlong (algebraMap k k)) : a = toBasePoint T := Over.OverMorphism.ext (by
  have : a.left ≫ Spec.map (CommRingCat.ofHom (algebraMap k k)) = T.hom := Over.w a
  rw [spec_self] at this
  exact (Category.comp_id _).symm.trans this)

variable {A : AbelianVariety k}

theorem one_left (T : Over (Spec (.of k))) : (1 : T ⟶ A.X).left = T.hom ≫ (1 : A.Pt).left :=
  (congrArg (fun z : T ⟶ A.X => z.left) (MonObj.comp_one (toBasePoint T))).symm

theorem eq_one_of_field [IsAlgClosed k] {R L : Type} [CommRing R] [IsLocalRing R] [Algebra k R] [Module.Finite k R] [Field L] (y : specAlong (algebraMap k R) ⟶ A.X)
    (o : Spec (.of k) ⟶ Spec (.of R)) (ho : o ≫ y.left = (1 : A.Pt).left) (s : Spec (.of L) ⟶ Spec (.of k)) (x : Over.mk s ⟶ A.X) (t : Spec (.of L) ⟶ Spec (.of R))
    (ht : t ≫ y.left = x.left) : x = 1 := by
  have hy : y.left ≫ A.X.hom = Spec.map (CommRingCat.ofHom (algebraMap k R)) := Over.w y
  have h1 : (s ≫ o) ≫ y.left = (1 : Over.mk s ⟶ A.X).left := by
    rw [one_left, ← ho]
    exact Category.assoc _ _ _
  have h2 : t = s ≫ o := point_ext (k := k) _ _ (by
    rw [← hy]
    exact (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ A.X.hom) ht).trans (Over.w x))).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ A.X.hom) h1).trans (Over.w _))).symm))
  exact Over.OverMorphism.ext (ht.symm.trans (h2 ▸ h1))

theorem origin_of_subgroup [IsAlgClosed k] {R : Type} [CommRing R] [IsLocalRing R] [Algebra k R] [Module.Finite k R] (y : specAlong (algebraMap k R) ⟶ A.X)
    (hy : IsSubgroupScheme A y.left) (r : R →ₐ[k] k) : Spec.map (CommRingCat.ofHom (r : R →+* k)) ≫ y.left = (1 : A.Pt).left := by
  obtain ⟨o, ho⟩ := (hy.2 (specAlong (algebraMap k k))).1
  let w : specAlong (algebraMap k k) ⟶ specAlong (algebraMap k R) := Over.homMk (Spec.map (CommRingCat.ofHom (r : R →+* k))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact r.commutes a)
  exact congrArg (fun z : A.Pt => z.left) (eq_one_of_field y o ho _ (w ≫ y) _ rfl)

variable {G : Scheme.{0}} (κ : G ⟶ A.X.left)

def incl : Over.mk (κ ≫ A.X.hom) ⟶ A.X := Over.homMk κ rfl

theorem exists_over {T : Over (Spec (.of k))} (z : T ⟶ A.X) (t : T.left ⟶ G) (h : t ≫ κ = z.left) : ∃ t' : T ⟶ Over.mk (κ ≫ A.X.hom), t'.left = t ∧ t' ≫ incl κ = z :=
  ⟨Over.homMk t ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ A.X.hom) h).trans (Over.w z))), rfl, Over.OverMorphism.ext h⟩

variable {κ}

theorem exists_shift (hG : IsSubgroupScheme A κ) (x : A.Pt) (hx : ∃ t, t ≫ κ = x.left) :
    ∃ τ : Over.mk (κ ≫ A.X.hom) ⟶ Over.mk (κ ≫ A.X.hom), τ ≫ incl κ = incl κ * (toBasePoint _ ≫ x)⁻¹ := by
  obtain ⟨t, ht⟩ := hx
  obtain ⟨u, hu⟩ := (hG.2 (Over.mk (κ ≫ A.X.hom))).2 (incl κ) (toBasePoint _ ≫ x) ⟨𝟙 _, Category.id_comp _⟩
    ⟨(toBasePoint _).left ≫ t, (Category.assoc _ _ _).trans (congrArg ((toBasePoint (Over.mk (κ ≫ A.X.hom))).left ≫ ·) ht)⟩
  obtain ⟨τ, -, h⟩ := exists_over κ _ u hu
  exact ⟨τ, h⟩

theorem exists_translation (hG : IsSubgroupScheme A κ) (x : A.Pt) (t o : Spec (.of k) ⟶ G) (ht : t ≫ κ = x.left) (ho : o ≫ κ = (1 : A.Pt).left) :
    ∃ τ : G ⟶ G, IsIso τ ∧ τ ≫ κ ≫ A.X.hom = κ ≫ A.X.hom ∧ t ≫ τ = o := by
  have := hG.1
  have hm : Mono (incl κ) := by
    have : Mono ((Over.forget _).map (incl κ)) := inferInstanceAs (Mono κ)
    exact (Over.forget _).mono_of_mono_map this
  have hx' : ∃ t, t ≫ κ = (x⁻¹).left := by
    have := (hG.2 _).2 1 x ⟨o, ho⟩ ⟨t, ht⟩
    rwa [_root_.one_mul] at this
  obtain ⟨τ, hτ⟩ := exists_shift hG x ⟨t, ht⟩
  obtain ⟨σ, hσ⟩ := exists_shift hG x⁻¹ hx'
  have key : ∀ {T : Over (Spec (.of k))} (a : T ⟶ Over.mk (κ ≫ A.X.hom)) (z : A.Pt), a ≫ (incl κ * (toBasePoint _ ≫ z)⁻¹) = (a ≫ incl κ) * (toBasePoint T ≫ z)⁻¹ := fun a z => by
    rw [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, toPt_unique (a ≫ toBasePoint _)]
  have h1 : τ ≫ σ = 𝟙 _ := by
    rw [← cancel_mono (incl κ), Category.assoc, hσ, key, hτ, GrpObj.comp_inv, inv_inv, inv_mul_cancel_right, Category.id_comp]
  have h2 : σ ≫ τ = 𝟙 _ := by
    rw [← cancel_mono (incl κ), Category.assoc, hτ, key, hσ, GrpObj.comp_inv, inv_inv, mul_inv_cancel_right, Category.id_comp]
  have : IsIso τ := ⟨σ, h1, h2⟩
  obtain ⟨t', e, ht'⟩ := exists_over κ x t ht
  refine ⟨τ.left, inferInstanceAs (IsIso ((Over.forget _).map τ)), Over.w τ, ?_⟩
  have h3 : (t' ≫ τ) ≫ incl κ = 1 := by
    rw [Category.assoc, hτ, key, ht', ← toPt_unique (𝟙 _), Category.id_comp, mul_inv_cancel]
  rw [← cancel_mono κ, ho, ← e]
  exact congrArg (fun z : A.Pt => z.left) h3

def imagePoint (κ : G ⟶ A.X.left) (p : Spec (.of k) ⟶ G) (hp : p ≫ κ ≫ A.X.hom = 𝟙 _) : A.Pt :=
  Over.homMk (p ≫ κ) ((Category.assoc _ _ _).trans (hp.trans spec_self.symm))

theorem points_equiv [IsAlgClosed k] [IsClosedImmersion κ] [IsFinite (κ ≫ A.X.hom)] : Nonempty ({x : A.Pt // ∃ t, t ≫ κ = x.left} ≃ G) := by
  have : IsLocallyArtinian G := .of_locallyQuasiFinite (κ ≫ A.X.hom)
  let F : {p : Spec (.of k) ⟶ G // p ≫ κ ≫ A.X.hom = 𝟙 _} → {x : A.Pt // ∃ t, t ≫ κ = x.left} := fun p => ⟨imagePoint κ p.1 p.2, p.1, rfl⟩
  have hF : Function.Bijective F := by
    refine ⟨fun p q e => Subtype.ext ((cancel_mono κ).1 (congrArg (fun z => z.1.left) e)), fun ⟨x, t, ht⟩ => ?_⟩
    exact ⟨⟨t, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ A.X.hom) ht).trans ((Over.w x).trans spec_self))⟩, Subtype.ext (Over.OverMorphism.ext ht)⟩
  exact ⟨(Equiv.ofBijective F hF).symm.trans ((pointEquivClosedPoint (κ ≫ A.X.hom)).trans (Equiv.subtypeUnivEquiv fun x => isClosed_discrete {x}))⟩

theorem finite_points [IsAlgClosed k] [IsClosedImmersion κ] [IsFinite (κ ≫ A.X.hom)] : Finite {x : A.Pt // ∃ t, t ≫ κ = x.left} := by
  obtain ⟨e⟩ := points_equiv (κ := κ)
  have : IsArtinianScheme G :=
    { toIsLocallyArtinian := .of_locallyQuasiFinite (κ ≫ A.X.hom), toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (κ ≫ A.X.hom) }
  exact Finite.of_equiv _ e.symm

theorem schemeRank_spec {S : Type} [CommRing S] [Algebra k S] [Module.Finite k S] (κ : Spec (.of S) ⟶ A.X.left)
    (h : κ ≫ A.X.hom = Spec.map (CommRingCat.ofHom (algebraMap k S))) : schemeRank A κ = Module.finrank k S := by
  rw [schemeRank, h, Scheme.Hom.finrank_SpecMap_algebraMap, Module.rankAtStalk_eq_finrank_of_free]
  rfl

theorem finrank_localization {S : Type} [CommRing S] [Algebra k S] (φ : S ≃ₐ[k] S) (p q : PrimeSpectrum S) (h : ∀ s, s ∈ q.asIdeal ↔ φ s ∈ p.asIdeal) :
    Module.finrank k (Localization.AtPrime q.asIdeal) = Module.finrank k (Localization.AtPrime p.asIdeal) := by
  refine (IsLocalization.algEquivOfAlgEquiv (M := q.asIdeal.primeCompl) (T := p.asIdeal.primeCompl) (Localization.AtPrime q.asIdeal) (Localization.AtPrime p.asIdeal) φ ?_).toLinearEquiv.finrank_eq
  ext s
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact fun hs => ha ((h a).2 hs)
  · intro hs
    refine ⟨φ.symm s, fun ha => hs ?_, φ.apply_symm_apply s⟩
    simpa using (h _).1 ha

theorem immersion_localization {S : Type} [CommRing S] [IsArtinianRing S] (p : PrimeSpectrum S) :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.AtPrime p.asIdeal)))) ∧
      IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.AtPrime p.asIdeal)))) := by
  have hs := IsArtinianRing.localization_surjective p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal)
  have h1 : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.AtPrime p.asIdeal)))) := IsClosedImmersion.spec_of_surjective _ hs
  have h2 : Flat (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.AtPrime p.asIdeal)))) := by
    rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.2 inferInstance
  exact ⟨h1, IsOpenImmersion.of_flat_of_mono _⟩

theorem localization_apply {S : Type} [CommRing S] [IsArtinianRing S] (p : PrimeSpectrum S) :
    Set.range (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.AtPrime p.asIdeal)))) = {p} := by
  have hs := IsArtinianRing.localization_surjective p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal)
  have : IsArtinianRing (Localization.AtPrime p.asIdeal) := hs.isArtinianRing
  refine Set.range_eq_singleton fun q => ?_
  have hq : q.asIdeal = IsLocalRing.maximalIdeal _ := IsLocalRing.eq_maximalIdeal (@IsArtinianRing.isMaximal_of_isPrime _ _ _ q.isPrime _)
  refine PrimeSpectrum.ext ?_
  change q.asIdeal.comap (algebraMap S (Localization.AtPrime p.asIdeal)) = p.asIdeal
  rw [hq]
  exact Localization.AtPrime.under_maximalIdeal

theorem subgroup_component [IsAlgClosed k] (hG : IsSubgroupScheme A κ) {R : Type} [CommRing R] [IsLocalRing R] [Algebra k R] [Module.Finite k R]
    (y : specAlong (algebraMap k R) ⟶ A.X) (i : Spec (.of R) ⟶ G) [IsOpenImmersion i] [IsClosedImmersion i] (hi : i ≫ κ = y.left)
    (o : Spec (.of k) ⟶ Spec (.of R)) (ho : o ≫ y.left = (1 : A.Pt).left) : IsSubgroupScheme A y.left := by
  have := hG.1
  refine ⟨hi ▸ inferInstanceAs (IsClosedImmersion (i ≫ κ)), fun T => ⟨⟨T.hom ≫ o, ?_⟩, ?_⟩⟩
  · rw [one_left, ← ho]
    exact Category.assoc _ _ _
  rintro a b ⟨s, hs⟩ ⟨t, ht⟩
  obtain ⟨u, hu⟩ := (hG.2 T).2 a b ⟨s ≫ i, by rw [Category.assoc, hi, hs]⟩ ⟨t ≫ i, by rw [Category.assoc, hi, ht]⟩
  have hr : Set.range u ⊆ Set.range i := by
    rintro _ ⟨z, rfl⟩
    let q : Over.mk (T.left.fromSpecResidueField z ≫ T.hom) ⟶ T := Over.homMk (T.left.fromSpecResidueField z) rfl
    have ha : q ≫ a = 1 := eq_one_of_field (L := T.left.residueField z) y o ho _ _ (q.left ≫ s) ((Category.assoc _ _ _).trans (congrArg (q.left ≫ ·) hs))
    have hb : q ≫ b = 1 := eq_one_of_field (L := T.left.residueField z) y o ho _ _ (q.left ≫ t) ((Category.assoc _ _ _).trans (congrArg (q.left ≫ ·) ht))
    have hc : q ≫ (a * b⁻¹) = 1 := by rw [MonObj.comp_mul, GrpObj.comp_inv, ha, hb, mul_inv_cancel]
    have hd : T.left.fromSpecResidueField z ≫ u = ((T.left.fromSpecResidueField z ≫ T.hom) ≫ o) ≫ i := by
      rw [← cancel_mono κ, Category.assoc, hu, Category.assoc, Category.assoc, hi, ho]
      exact (congrArg (fun w : Over.mk (T.left.fromSpecResidueField z ≫ T.hom) ⟶ A.X => w.left) hc).trans (one_left _)
    obtain ⟨c⟩ : Nonempty (Spec (T.left.residueField z)) := inferInstance
    refine ⟨((T.left.fromSpecResidueField z ≫ T.hom) ≫ o) c, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← hd, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  exact ⟨IsOpenImmersion.lift i u hr, by rw [← hi, ← Category.assoc, IsOpenImmersion.lift_fac, hu]⟩

theorem rank_affine [IsAlgClosed k] {S : Type} [CommRing S] [Algebra k S] [Module.Finite k S] (κ : Spec (.of S) ⟶ A.X.left) (hG : IsSubgroupScheme A κ)
    (h : κ ≫ A.X.hom = Spec.map (CommRingCat.ofHom (algebraMap k S))) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : Algebra k R) (_ : Module.Finite k R) (y : specAlong (algebraMap k R) ⟶ A.X) (i : Spec (.of R) ⟶ Spec (.of S)), i ≫ κ = y.left ∧
      IsOpenImmersion i ∧ IsSubgroupScheme A y.left ∧ schemeRank A y.left = Module.finrank k R ∧
        schemeRank A κ = Nat.card {x : A.Pt // ∃ t, t ≫ κ = x.left} * Module.finrank k R := by
  have := hG.1
  have : IsArtinianRing S := IsArtinianRing.of_finite k S
  have : IsFinite (κ ≫ A.X.hom) := by
    rw [h, IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.2 inferInstance
  obtain ⟨o, ho⟩ := (hG.2 (specAlong (algebraMap k k))).1
  let m : PrimeSpectrum S := o (IsLocalRing.closedPoint k)
  have hfin : Module.Finite k (Localization.AtPrime m.asIdeal) :=
    Module.Finite.of_surjective (Algebra.algHom k S (Localization.AtPrime m.asIdeal)).toLinearMap
      (IsArtinianRing.localization_surjective m.asIdeal.primeCompl (Localization.AtPrime m.asIdeal))
  let i := Spec.map (CommRingCat.ofHom (algebraMap S (Localization.AtPrime m.asIdeal)))
  obtain ⟨hc, hop⟩ : IsClosedImmersion i ∧ IsOpenImmersion i := immersion_localization m
  have hw : (i ≫ κ) ≫ A.X.hom = Spec.map (CommRingCat.ofHom (algebraMap k (Localization.AtPrime m.asIdeal))) := by
    rw [Category.assoc, h, ← Spec.map_comp, IsScalarTower.algebraMap_eq k S (Localization.AtPrime m.asIdeal)]
    rfl
  let y : specAlong (algebraMap k (Localization.AtPrime m.asIdeal)) ⟶ A.X := Over.homMk (i ≫ κ) hw
  have hr : Set.range o ⊆ Set.range i := by
    rintro _ ⟨z, rfl⟩
    rw [localization_apply m]
    exact congrArg o (Subsingleton.elim (α := PrimeSpectrum k) _ _)
  have ho' : IsOpenImmersion.lift i o hr ≫ y.left = (1 : A.Pt).left :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ κ) (IsOpenImmersion.lift_fac i o hr)).trans ho)
  refine ⟨Localization.AtPrime m.asIdeal, inferInstance, inferInstance, inferInstance, hfin, y, i, rfl, hop, subgroup_component hG y i rfl _ ho', schemeRank_spec _ hw, ?_⟩
  obtain ⟨e⟩ := points_equiv (κ := κ)
  have := Fintype.ofFinite (PrimeSpectrum S)
  have hp : ∀ p : PrimeSpectrum S, Module.finrank k (Localization.AtPrime p.asIdeal) = Module.finrank k (Localization.AtPrime m.asIdeal) := fun p => by
    have hcl : IsClosed ({p} : Set (Spec (.of S))) := isClosed_discrete (α := PrimeSpectrum S) _
    obtain ⟨τ, hτ, h1, h2⟩ := exists_translation hG (imagePoint κ _ (pointOfClosedPoint_comp (κ ≫ A.X.hom) p hcl)) (pointOfClosedPoint (κ ≫ A.X.hom) p hcl) o rfl ho
    obtain ⟨φ, rfl⟩ := Spec.map_surjective τ
    have hφ : IsIso φ := isIso_SpecMap_iff.1 hτ |> (ConcreteCategory.isIso_iff_bijective φ).2
    rw [h, ← Spec.map_comp, Spec.map_injective.eq_iff] at h1
    let ψ : S ≃ₐ[k] S := AlgEquiv.ofRingEquiv (f := (asIso φ).commRingCatIsoToRingEquiv) fun c => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h1) c
    have h3 : Spec.map φ p = m := by
      refine (congrArg (Spec.map φ) (pointOfClosedPoint_apply (κ ≫ A.X.hom) p hcl (IsLocalRing.closedPoint k))).symm.trans ?_
      exact (Scheme.Hom.comp_apply _ _ _).symm.trans (congrArg (fun w : Spec (.of k) ⟶ Spec (.of S) => w (IsLocalRing.closedPoint k)) h2)
    refine (finrank_localization ψ p m fun s => ?_).symm
    rw [← h3]
    rfl
  rw [schemeRank_spec κ h, IsArtinianRing.finrank_eq_sum_primeSpectrum S k, Finset.sum_congr rfl fun p _ => hp p, Finset.sum_const, Nat.card_congr e, smul_eq_mul, Finset.card_univ,
    ← Nat.card_eq_fintype_card]
  rfl

end FiniteSubgroupRank
open FiniteSubgroupRank

theorem rank_local : St_rank_local := by
  intro k _ _ A G κ hG hfin
  have := hG.1
  have : IsAffine G := isAffine_of_isAffineHom (κ ≫ A.X.hom)
  let f := Spec.preimage (G.isoSpec.inv ≫ κ ≫ A.X.hom)
  let := f.hom.toAlgebra
  have h : (G.isoSpec.inv ≫ κ) ≫ A.X.hom = Spec.map (CommRingCat.ofHom (algebraMap k Γ(G, ⊤))) := (Category.assoc _ _ _).trans (Spec.map_preimage _).symm
  have : Module.Finite k Γ(G, ⊤) := by
    have : IsFinite (Spec.map f) := by
      rw [Spec.map_preimage]
      infer_instance
    exact (IsFinite.SpecMap_iff f).1 this
  have hiff : ∀ (T : Scheme.{0}) (z : T ⟶ A.X.left), (∃ t, t ≫ G.isoSpec.inv ≫ κ = z) ↔ ∃ t, t ≫ κ = z := fun T z =>
    ⟨fun ⟨t, ht⟩ => ⟨t ≫ G.isoSpec.inv, (Category.assoc _ _ _).trans ht⟩, fun ⟨t, ht⟩ => ⟨t ≫ G.isoSpec.hom, by rw [Category.assoc, Iso.hom_inv_id_assoc, ht]⟩⟩
  have hG' : IsSubgroupScheme A (G.isoSpec.inv ≫ κ) :=
    ⟨inferInstance, fun T => ⟨(hiff _ _).2 (hG.2 T).1, fun x y hx hy => (hiff _ _).2 ((hG.2 T).2 x y ((hiff _ _).1 hx) ((hiff _ _).1 hy))⟩⟩
  obtain ⟨R, _, _, _, _, y, i, h1, h2, h3, h4, h5⟩ := rank_affine (S := Γ(G, ⊤)) (G.isoSpec.inv ≫ κ) hG' h
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, y, i ≫ G.isoSpec.inv, (Category.assoc _ _ _).trans h1, inferInstance, h3, h4, ?_⟩
  have e1 : schemeRank A (G.isoSpec.inv ≫ κ) = schemeRank A κ := by
    rw [schemeRank, schemeRank, Category.assoc, Scheme.Hom.finrank_comp_left_of_isIso]
  rw [← e1, h5]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => hiff _ _)

theorem rank_points (h₁ : St_infinitesimal) (h₂ : St_rank_dvd) (h₃ : St_dimension) : St_rank_points := by
  intro k _ _ p hp _ A G κ hG hfin
  have := hG.1
  refine ⟨finite_points, ?_⟩
  obtain ⟨R, _, _, _, _, y, i, -, -, h3, h4, h5⟩ := rank_local k A G κ hG hfin
  obtain ⟨m, hm⟩ := h₁ k R p A y (origin_of_subgroup y h3)
  obtain ⟨g, hg, -⟩ := h₃ k A
  have hf : IsFinite (y.left ≫ A.X.hom) := by
    rw [show y.left ≫ A.X.hom = Spec.map (CommRingCat.ofHom (algebraMap k R)) from Over.w y, IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.2 inferInstance
  have hy : y ≫ 𝟙 A.X ^ p ^ m = y ≫ (1 : A.X ⟶ A.X) := by rw [MonObj.comp_pow, Category.comp_id, hm, MonObj.comp_one]
  have hd := h₂ k A g (p ^ m) _ y.left hg h3 hf (pow_ne_zero _ hp.out.ne_zero) (congrArg (fun z : specAlong (algebraMap k R) ⟶ A.X => z.left) hy)
  rw [h4, ← pow_mul] at hd
  obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow hp.out).1 hd
  exact ⟨e, by rw [h5, he]⟩

end MainClauses.AbelianCuspForms
