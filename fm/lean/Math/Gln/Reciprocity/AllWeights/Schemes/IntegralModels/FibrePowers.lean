import Gln.Reciprocity.AllWeights.RigidGeometry.EtaleCharts.EtaleCoordinates

noncomputable section

open CategoryTheory AlgebraicGeometry Limits

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

namespace Powers

theorem exists_pullback {X B : Scheme.{0}} [IsAffine B] (f : X ⟶ B) [IsSeparated f] {R S : Type} [CommRing R] [CommRing S]
    (u : Spec (.of S) ⟶ X) (v : Spec (.of R) ⟶ X) :
    ∃ (T : Type) (_ : CommRing T) (s : S →+* T) (r : R →+* T),
      IsPullback (Spec.map (CommRingCat.ofHom s)) (Spec.map (CommRingCat.ofHom r)) u v := by
  have : IsAffineHom v := IsAffineHom.of_comp v f
  let e := (pullback u v).isoSpec
  refine ⟨Γ(pullback u v, ⊤), inferInstance, (Spec.preimage (e.inv ≫ pullback.fst u v)).hom,
    (Spec.preimage (e.inv ≫ pullback.snd u v)).hom, ?_⟩
  change IsPullback (Spec.map (Spec.preimage (e.inv ≫ pullback.fst u v))) (Spec.map (Spec.preimage (e.inv ≫ pullback.snd u v))) u v
  rw [Spec.map_preimage, Spec.map_preimage]
  exact (IsPullback.of_hasPullback u v).of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)

theorem spec_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (a : R →+* S) (b : S →+* T) :
    Spec.map (CommRingCat.ofHom (b.comp a)) = Spec.map (CommRingCat.ofHom b) ≫ Spec.map (CommRingCat.ofHom a) := by
  rw [CommRingCat.ofHom_comp, Spec.map_comp]

theorem spec_inj {R S : Type} [CommRing R] [CommRing S] {a b : R →+* S}
    (h : Spec.map (CommRingCat.ofHom a) = Spec.map (CommRingCat.ofHom b)) : a = b :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

def away (p : ℕ) {R T : Type} [CommRing R] [CommRing T] (r : R →+* T) : Localization.Away (p : R) →+* Localization.Away (p : T) :=
  IsLocalization.map (M := .powers (p : R)) (T := .powers (p : T)) _ r (by rintro _ ⟨n, rfl⟩; exact ⟨n, by simp⟩)

theorem away_comp (p : ℕ) {R T : Type} [CommRing R] [CommRing T] (r : R →+* T) :
    (away p r).comp (algebraMap _ _) = (algebraMap _ _).comp r := IsLocalization.map_comp _

theorem away_isPullback (p : ℕ) {R T : Type} [CommRing R] [CommRing T] (r : R →+* T) :
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap T (Localization.Away (p : T))))) (Spec.map (CommRingCat.ofHom (away p r)))
      (Spec.map (CommRingCat.ofHom r)) (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (p : R))))) := by
  have : IsLocalization ((Submonoid.powers (p : R)).map r) (Localization.Away (p : T)) := by
    rw [Submonoid.map_powers, map_natCast]; infer_instance
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isLocalization r (away p r) (away_comp p r) (.powers (p : R)))

theorem framed {d : ℕ} {X : Scheme.{0}} {f : X ⟶ Spec (.of ℤ_[p])} {R S T : Type} [CommRing R] [Algebra ℤ_[p] R]
    [CommRing S] [Algebra ℤ_[p] S] [CommRing T] [Algebra ℤ_[p] T] {u : Spec (.of S) ⟶ X} {v : Spec (.of R) ⟶ X}
    (h : IsPatch d f v) (hS : Framed p d S) (s : S →ₐ[ℤ_[p]] T) (r : R →+* T)
    (P : IsPullback (Spec.map (CommRingCat.ofHom s.toRingHom)) (Spec.map (CommRingCat.ofHom r)) u v) : Framed p d T := by
  obtain ⟨ft, x, hx⟩ := hS
  constructor
  · have : LocallyOfFiniteType (v ≫ f) := by
      rw [h.base]
      exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 (RingHom.finiteType_algebraMap.2 h.framed.1)
    have hv : LocallyOfFiniteType v := locallyOfFiniteType_of_comp v f
    have hs : s.toRingHom.FiniteType :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 (MorphismProperty.of_isPullback P.flip hv)
    have := hs.comp (RingHom.finiteType_algebraMap.2 ft)
    rwa [show s.toRingHom.comp (algebraMap ℤ_[p] S) = algebraMap ℤ_[p] T from s.comp_algebraMap,
      RingHom.finiteType_algebraMap] at this
  · have h1 : Etale (Spec.map (CommRingCat.ofHom (algebraMap T (Localization.Away (p : T)))) ≫
        Spec.map (CommRingCat.ofHom s.toRingHom)) :=
      MorphismProperty.of_isPullback ((away_isPullback p r).paste_horiz P).flip h.etale
    rw [(away_isPullback p s.toRingHom).w] at h1
    have h2 : (away p s.toRingHom).Etale :=
      (HasRingHomProperty.Spec_iff (P := @Etale)).1 (Etale.of_comp (Spec.map (CommRingCat.ofHom (away p s.toRingHom)))
        (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (p : S))))))
    refine ⟨fun i => away p s.toRingHom (x i), ?_⟩
    have h3 := RingHom.Etale.stableUnderComposition _ _ hx h2
    have h4 : (away p s.toRingHom).comp (MvPolynomial.aeval (R := ℤ_[p]) x).toRingHom =
        (MvPolynomial.aeval (R := ℤ_[p]) fun i => away p s.toRingHom (x i)).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) fun i => by simp
      have := RingHom.congr_fun (away_comp p s.toRingHom) (algebraMap ℤ_[p] S a)
      simpa [← IsScalarTower.algebraMap_apply] using this
    rwa [h4] at h3

end Powers

theorem IsPatch.exists_pow {d : ℕ} {X : Scheme.{0}} {f : X ⟶ Spec (.of ℤ_[p])} [IsSeparated f] {R : Type} [CommRing R] [Algebra ℤ_[p] R]
    {v : Spec (.of R) ⟶ X} (h : IsPatch d f v) (a : ℕ) :
    ∃ (R' : Type) (_ : CommRing R') (_ : Algebra ℤ_[p] R') (π : Fin (a + 1) → R →ₐ[ℤ_[p]] R'), Framed p d R' ∧
      (∀ i j, Spec.map (CommRingCat.ofHom (π i).toRingHom) ≫ v = Spec.map (CommRingCat.ofHom (π j).toRingHom) ≫ v) ∧
      ∀ (A : Type) [CommRing A] (y : Fin (a + 1) → R →+* A),
        (∀ i j, Spec.map (CommRingCat.ofHom (y i)) ≫ v = Spec.map (CommRingCat.ofHom (y j)) ≫ v) →
        ∃! z : R' →+* A, ∀ i, z.comp (π i).toRingHom = y i := by
  induction a with
  | zero =>
    refine ⟨R, _, _, fun _ => AlgHom.id _ _, h.framed, fun _ _ => rfl, fun A _ y _ => ⟨y 0, fun i => ?_, fun z hz => hz 0⟩⟩
    rw [Subsingleton.elim (α := Fin 1) i 0]
    rfl
  | succ a ih =>
    obtain ⟨S, _, _, π, hS, hπ, U⟩ := ih
    obtain ⟨T, _, s, r, P⟩ := Powers.exists_pullback f (Spec.map (CommRingCat.ofHom (π 0).toRingHom) ≫ v) v
    letI : Algebra ℤ_[p] T := (s.comp (algebraMap ℤ_[p] S)).toAlgebra
    have hr : r.comp (algebraMap ℤ_[p] R) = s.comp (algebraMap ℤ_[p] S) := by
      apply Powers.spec_inj
      rw [← (π 0).comp_algebraMap, Powers.spec_comp, Powers.spec_comp, Powers.spec_comp, ← h.base, ← Category.assoc, ← P.w]
      simp only [Category.assoc]
      rfl
    let s' : S →ₐ[ℤ_[p]] T := ⟨s, fun _ => rfl⟩
    let r' : R →ₐ[ℤ_[p]] T := ⟨r, RingHom.congr_fun hr⟩
    have key : ∀ i : Fin (a + 1 + 1),
        Spec.map (CommRingCat.ofHom ((Fin.cons r' fun i => s'.comp (π i) : Fin (a + 1 + 1) → R →ₐ[ℤ_[p]] T) i).toRingHom) ≫ v =
          Spec.map (CommRingCat.ofHom r) ≫ v := by
      refine Fin.cases rfl fun i => ?_
      change Spec.map (CommRingCat.ofHom (s.comp (π i).toRingHom)) ≫ v = _
      rw [Powers.spec_comp, Category.assoc, hπ i 0, P.w]
    refine ⟨T, _, _, Fin.cons r' fun i => s'.comp (π i), Powers.framed h hS s' r P, fun i j => (key i).trans (key j).symm,
      fun A _ y hy => ?_⟩
    obtain ⟨w, hw, uw⟩ := U A (fun i => y i.succ) fun i j => hy _ _
    have c : Spec.map (CommRingCat.ofHom w) ≫ Spec.map (CommRingCat.ofHom (π 0).toRingHom) ≫ v =
        Spec.map (CommRingCat.ofHom (y 0)) ≫ v := by
      rw [← Category.assoc, ← Powers.spec_comp, hw 0, hy _ 0]
    obtain ⟨z, hz⟩ : ∃ z : T →+* A, Spec.map (CommRingCat.ofHom z) = P.lift _ _ c :=
      ⟨(Spec.preimage (P.lift _ _ c)).hom, Spec.map_preimage _⟩
    have hs : z.comp s = w := Powers.spec_inj (by rw [Powers.spec_comp, hz, P.lift_fst])
    have hr : z.comp r = y 0 := Powers.spec_inj (by rw [Powers.spec_comp, hz, P.lift_snd])
    refine ⟨z, fun j => ?_, fun z' hz' => Powers.spec_inj (P.hom_ext ?_ ?_)⟩
    · refine Fin.cases hr (fun i => ?_) j
      change (z.comp s).comp (π i).toRingHom = _
      rw [hs, hw i]
    · rw [← Powers.spec_comp, ← Powers.spec_comp, hs, uw (z'.comp s) fun i => hz' i.succ]
    · rw [← Powers.spec_comp, ← Powers.spec_comp, hr, show z'.comp r = y 0 from hz' 0]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
