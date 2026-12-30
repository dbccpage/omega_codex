import Gln.Results.AllFields.DeRham.PeriodSheafDefs
import Gln.Reciprocity.AllWeights.RigidGeometry.EtaleCharts.RationalCover

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Limits PadicHodge PerfectRingCohomology Function ReciprocityAllWeights.EtaleCohomologyOfVarieties ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

namespace MainClauses.ArithmeticGeometry.Mixed.Dr

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {X : Scheme.{0}} {f : X ⟶ Spec (.of ℤ_[p])}

theorem IsNear.framed {R S T : Type} [CommRing R] [Algebra ℤ_[p] R]
    [CommRing S] [Algebra ℤ_[p] S] [CommRing T] [Algebra ℤ_[p] T] {u : Spec (.of S) ⟶ X} {v : Spec (.of R) ⟶ X}
    (h : IsNear f v) (hS : Framed p d S) (s : S →ₐ[ℤ_[p]] T) (r : R →+* T)
    (P : IsPullback (Spec.map (CommRingCat.ofHom s.toRingHom)) (Spec.map (CommRingCat.ofHom r)) u v) : Framed p d T := by
  obtain ⟨ft, x, hx⟩ := hS
  constructor
  · have : LocallyOfFiniteType (v ≫ f) := by
      rw [h.base]
      exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 (RingHom.finiteType_algebraMap.2 h.finite)
    have hv : LocallyOfFiniteType v := locallyOfFiniteType_of_comp v f
    have hs : s.toRingHom.FiniteType :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 (MorphismProperty.of_isPullback P.flip hv)
    have := hs.comp (RingHom.finiteType_algebraMap.2 ft)
    rwa [show s.toRingHom.comp (algebraMap ℤ_[p] S) = algebraMap ℤ_[p] T from s.comp_algebraMap,
      RingHom.finiteType_algebraMap] at this
  · have h1 : Etale (Spec.map (CommRingCat.ofHom (algebraMap T (Localization.Away (p : T)))) ≫
        Spec.map (CommRingCat.ofHom s.toRingHom)) :=
      MorphismProperty.of_isPullback ((Powers.away_isPullback p r).paste_horiz P).flip h.etale
    rw [(Powers.away_isPullback p s.toRingHom).w] at h1
    have h2 : (Powers.away p s.toRingHom).Etale :=
      (HasRingHomProperty.Spec_iff (P := @Etale)).1 (Etale.of_comp (Spec.map (CommRingCat.ofHom (Powers.away p s.toRingHom)))
        (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (p : S))))))
    refine ⟨fun i => Powers.away p s.toRingHom (x i), ?_⟩
    have h3 := RingHom.Etale.stableUnderComposition _ _ hx h2
    have h4 : (Powers.away p s.toRingHom).comp (MvPolynomial.aeval (R := ℤ_[p]) x).toRingHom =
        (MvPolynomial.aeval (R := ℤ_[p]) fun i => Powers.away p s.toRingHom (x i)).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) fun i => by simp
      have := RingHom.congr_fun (Powers.away_comp p s.toRingHom) (algebraMap ℤ_[p] S a)
      simpa [← IsScalarTower.algebraMap_apply] using this
    rwa [h4] at h3

theorem IsNear.exists_pow [IsSeparated f] {R S₀ : Type} [CommRing R] [Algebra ℤ_[p] R] [CommRing S₀] [Algebra ℤ_[p] S₀]
    {v : Spec (.of R) ⟶ X} (h : IsNear f v) (ρ : R →ₐ[ℤ_[p]] S₀) (hρ : Surjective ρ) (h₀ : Framed p d S₀) (a : ℕ) :
    ∃ (R' : Type) (_ : CommRing R') (_ : Algebra ℤ_[p] R') (π : Fin (a + 1) → R →ₐ[ℤ_[p]] R'), Framed p d R' ∧
      (∀ i j, Spec.map (CommRingCat.ofHom (π i).toRingHom) ≫ v = Spec.map (CommRingCat.ofHom (π j).toRingHom) ≫ v) ∧
      (∃ i, ∀ b, ρ b = 0 → π i b = 0) ∧
      ∀ (A : Type) [CommRing A] (y : Fin (a + 1) → R →+* A),
        (∀ i j, Spec.map (CommRingCat.ofHom (y i)) ≫ v = Spec.map (CommRingCat.ofHom (y j)) ≫ v) →
        (∀ i b, ρ b = 0 → y i b = 0) → ∃! z : R' →+* A, ∀ i, z.comp (π i).toRingHom = y i := by
  induction a with
  | zero =>
    refine ⟨S₀, _, _, fun _ => ρ, h₀, fun _ _ => rfl, ⟨0, fun _ e => e⟩, fun A _ y _ hk => ?_⟩
    have e := ρ.toRingHom.liftOfRightInverse_comp _ (rightInverse_surjInv hρ) ⟨y 0, hk 0⟩
    refine ⟨_, fun i => ?_, fun z hz => (RingHom.cancel_right (f := ρ.toRingHom) hρ).1 ((hz 0).trans e.symm)⟩
    rw [Subsingleton.elim (α := Fin 1) i 0]
    exact e
  | succ a ih =>
    obtain ⟨S, _, _, π, hS, hπ, ⟨i₀, hi⟩, U⟩ := ih
    obtain ⟨T, _, s, r, P⟩ := Powers.exists_pullback f (Spec.map (CommRingCat.ofHom (π 0).toRingHom) ≫ v) v
    let : Algebra ℤ_[p] T := (s.comp (algebraMap ℤ_[p] S)).toAlgebra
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
    refine ⟨T, _, _, Fin.cons r' fun i => s'.comp (π i), h.framed hS s' r P, fun i j => (key i).trans (key j).symm,
      ⟨i₀.succ, fun b e => (congrArg s (hi b e)).trans (map_zero s)⟩, fun A _ y hy hk => ?_⟩
    obtain ⟨w, hw, uw⟩ := U A (fun i => y i.succ) (fun i j => hy _ _) fun i => hk _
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

def Part.lift {P Q : Pts p} (S : Part P) (w : Q.Hom P) (h : ∀ c z, S.S c (w.f.app c z)) : Q.Hom S.pts where
  f :=
    { app c := TypeCat.ofHom fun z => ⟨w.f.app c z, h c z⟩
      naturality c c' u := by
        ext z
        have e : (w.f.app c' (Q.h.map u z) : P.h.obj c') = P.h.map u (w.f.app c z) := NatTrans.naturality_apply w.f u z
        exact Subtype.ext (p := S.S c') e }
  t g c z := Subtype.ext (w.t g c z)

omit [Fact p.Prime] in
theorem in_comp_iff {R A : Type} [CommRing R] [CommRing A] {v : Spec (.of R) ⟶ X} {T : Set X} {I : Ideal R}
    (h : ∀ q : PrimeSpectrum R, (p : R) ∉ q.asIdeal → (v q ∈ T ↔ I ≤ q.asIdeal)) (y : R →+* A) :
    GenericFibreMapsInto p T (Spec.map (CommRingCat.ofHom y) ≫ v) ↔ ∀ q : PrimeSpectrum A, (p : A) ∉ q.asIdeal → ∀ b ∈ I, y b ∈ q.asIdeal :=
  forall₂_congr fun q hq => (congrArg (· ∈ T) (Scheme.Hom.comp_apply (Spec.map (CommRingCat.ofHom y)) v q)).to_iff.trans
    (h (PrimeSpectrum.comap y q) fun e => hq (map_natCast y p ▸ e))

theorem cover (p : ℕ) [Fact p.Prime] (ker : St_Kernel p) (patch : St_Patch p) : St_Cover p := by
  intro X f _ 𝒯 h𝒯
  have := h𝒯.1.to_subtype
  choose d hd using fun t : 𝒯 => h𝒯.2.2 t.1 t.2
  obtain ⟨R, _, _, v, hv, hF, hl⟩ := patch f d (fun t : 𝒯 => t.1) hd
  refine ⟨padicAlgebraPoints p R, Cover.hom hv.base, fun c =>
    Cover.toPt_surjective (io p) hv.base c (hl c.A (Cover.valuative c) (Cover.refines c)), fun a T hT => ?_⟩
  obtain ⟨S, _, _, ρ, hρ, hS, hq⟩ := hF ⟨T, hT⟩
  obtain ⟨R', _, _, π, hR, hπ, ⟨i₀, hi⟩, u⟩ := hv.exists_pow ρ hρ hS a
  have h0 : GenericFibreMapsInto p T (Spec.map (CommRingCat.ofHom (π 0).toRingHom) ≫ v) := by
    rw [hπ 0 i₀]
    exact (in_comp_iff hq _).2 fun q _ b hb => (congrArg (· ∈ q.asIdeal) (hi b hb)).mpr q.asIdeal.zero_mem
  have mem (c : PerfectTestObject p) (z : (padicAlgebraPoints p R').h.obj c) :
      ((inside f T).comap (Cech.pr (Cover.hom hv.base) a)).S c ((Cover.powHom hv.base π hπ).f.app c z) :=
    (congrArg (GenericFibreMapsInto p T) (Cover.map_comp v (π 0).toRingHom z.1)).mpr (h0.comp z.1)
  refine ⟨d ⟨T, hT⟩, R', inferInstance, inferInstance, Part.lift _ _ mem, hR, fun c => (bijective_iff_existsUnique _).2 fun x => ?_⟩
  have e (i : Fin (a + 1)) : Spec.map (CommRingCat.ofHom (x.1.1.2 i).1) ≫ v = x.1.1.1.1 := congrArg Subtype.val (x.1.2 i)
  obtain ⟨z, hz, hu⟩ := u c.A (fun i => (x.1.1.2 i).1) (fun i j => (e i).trans (e j).symm) fun i b hb =>
    ker.reduced c _ fun q hp => (in_comp_iff hq _).1 ((congrArg (GenericFibreMapsInto p T) (e i)).mpr x.2) q hp b hb
  refine ⟨⟨z, Eq.trans (RingHom.ext fun r => ?_) (x.1.1.2 0).2⟩,
    Subtype.ext (Cover.pow_ext (Cover.hom hv.base) a c fun i => Subtype.ext (hz i)), fun z' hz' => Subtype.ext (hu z'.1 fun i => ?_)⟩
  · exact (congrArg z ((π 0).commutes r).symm).trans (RingHom.congr_fun (hz 0) (algebraMap ℤ_[p] R r))
  · rw [← hz']
    rfl

end MainClauses.ArithmeticGeometry.Mixed.Dr
