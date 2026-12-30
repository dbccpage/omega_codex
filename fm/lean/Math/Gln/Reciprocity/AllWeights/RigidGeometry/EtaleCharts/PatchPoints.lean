import Gln.Reciprocity.AllWeights.Schemes.IntegralModels.ProjectiveModel
import Gln.Reciprocity.AllWeights.Schemes.IntegralModels.FibrePowers
import Gln.Reciprocity.AllWeights.Schemes.IntegralModels.PatchLifting
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.SiteCoefficients

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Cover

variable {p : ℕ} [Fact p.Prime]

theorem proper {d N : ℕ} {X : Scheme.{0}} {f : X ⟶ Spec (.of ℤ_[p])} (h : IsModel d N f) : IsProper f := by
  obtain ⟨e, he, rfl⟩ := h.closed
  haveI : IsProper (ProjSpace.π ℤ_[p] N) := inferInstance
  infer_instance

theorem map_comp {R A A' : Type} [CommRing R] [CommRing A] [CommRing A'] {X : Scheme.{0}} (v : Spec (.of R) ⟶ X)
    (y : R →+* A) (g : A →+* A') :
    Spec.map (CommRingCat.ofHom (g.comp y)) ≫ v = Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom y) ≫ v := by
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

theorem over_iff {R₀ R A : Type} [CommRing R₀] [CommRing R] [CommRing A] {X : Scheme.{0}} {f : X ⟶ Spec (.of R₀)}
    {v : Spec (.of R) ⟶ X} {φ : R₀ →+* R} (base : v ≫ f = Spec.map (CommRingCat.ofHom φ)) (y : R →+* A) (o : R₀ →+* A) :
    (Spec.map (CommRingCat.ofHom y) ≫ v) ≫ f = Spec.map (CommRingCat.ofHom o) ↔ y.comp φ = o := by
  rw [Category.assoc, base, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact ⟨fun h => congrArg CommRingCat.Hom.hom (Spec.map_injective h), fun h => by rw [h]⟩

section

variable {R₀ R R' : Type} [CommRing R₀] [CommRing R] [CommRing R'] [Algebra R₀ R] [Algebra R₀ R'] (ι : R₀ →+* PadicComplexIntegers₃ p)
  {X : Scheme.{0}} {f : X ⟶ Spec (.of R₀)} {v : Spec (.of R) ⟶ X}

def toPt (base : v ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R₀ R))) : ptR ι R ⟶ pt ι f where
  app c := TypeCat.ofHom fun y => ⟨Spec.map (CommRingCat.ofHom y.1) ≫ v, (over_iff base y.1 _).2 y.2⟩
  naturality _ _ a := by
    ext y
    exact Subtype.ext (map_comp v y.1 a.g)

theorem toPt_val (base : v ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R₀ R))) (c : PerfectTestObject p) (y : (ptR ι R).obj c) :
    ((toPt ι base).app c y).1 = Spec.map (CommRingCat.ofHom y.1) ≫ v := rfl

theorem toPt_surjective (base : v ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R₀ R))) (c : PerfectTestObject p)
    (h : ∀ x : Spec (.of c.A) ⟶ X, ∃ y : R →+* c.A, Spec.map (CommRingCat.ofHom y) ≫ v = x) :
    Function.Surjective ((toPt ι base).app c) := fun x => by
  obtain ⟨y, hy⟩ := h x.1
  exact ⟨⟨y, (over_iff base y _).1 (by rw [hy]; exact x.2)⟩, Subtype.ext hy⟩

def res (π : R →ₐ[R₀] R') (c : PerfectTestObject p) (z : (ptR ι R').obj c) : (ptR ι R).obj c :=
  ⟨z.1.comp π.toRingHom, RingHom.ext fun a : R₀ => (congrArg z.1 (π.commutes a)).trans (RingHom.congr_fun z.2 a)⟩

theorem toPt_res (base : v ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R₀ R))) {π π' : R →ₐ[R₀] R'}
    (h : Spec.map (CommRingCat.ofHom π.toRingHom) ≫ v = Spec.map (CommRingCat.ofHom π'.toRingHom) ≫ v) (c : PerfectTestObject p)
    (z : (ptR ι R').obj c) : (toPt ι base).app c (res ι π c z) = (toPt ι base).app c (res ι π' c z) :=
  Subtype.ext ((map_comp v π.toRingHom z.1).trans
    ((congrArg (fun u => Spec.map (CommRingCat.ofHom z.1) ≫ u) h).trans (map_comp v π'.toRingHom z.1).symm))

theorem exists_unique_res (base : v ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R₀ R))) {a : ℕ} (π : Fin (a + 1) → R →ₐ[R₀] R')
    (c : PerfectTestObject p) (h : ∀ y : Fin (a + 1) → R →+* c.A,
      (∀ i j, Spec.map (CommRingCat.ofHom (y i)) ≫ v = Spec.map (CommRingCat.ofHom (y j)) ≫ v) →
      ∃! z : R' →+* c.A, ∀ i, z.comp (π i).toRingHom = y i)
    (x : (pt ι f).obj c) (y : Fin (a + 1) → (ptR ι R).obj c) (hy : ∀ i, (toPt ι base).app c (y i) = x) :
    ∃! z : (ptR ι R').obj c, ∀ i, res ι (π i) c z = y i := by
  obtain ⟨z, hz, hu⟩ := h (fun i => (y i).1) fun i j => congrArg Subtype.val ((hy i).trans (hy j).symm)
  refine ⟨⟨z, Eq.trans (RingHom.ext fun r => ?_) (y 0).2⟩, fun i => Subtype.ext (hz i), fun z' hz' =>
    Subtype.ext (hu z'.1 fun i => congrArg Subtype.val (hz' i))⟩
  exact (congrArg z ((π 0).commutes r).symm).trans (RingHom.congr_fun (hz 0) (algebraMap R₀ R r))

end

variable {R R' : Type} [CommRing R] [CommRing R'] [Algebra ℤ_[p] R] [Algebra ℤ_[p] R']
  {X : Scheme.{0}} {f : X ⟶ Spec (.of ℤ_[p])} {v : Spec (.of R) ⟶ X}

def hom (base : v ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] R))) : (padicAlgebraPoints p R).Hom (padicSchemePoints f) where
  f := toPt (io p) base
  t _ _ _ := Subtype.ext rfl

def powApp (base : v ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] R))) {a : ℕ} (π : Fin (a + 1) → R →ₐ[ℤ_[p]] R')
    (h : ∀ i j, Spec.map (CommRingCat.ofHom (π i).toRingHom) ≫ v = Spec.map (CommRingCat.ofHom (π j).toRingHom) ≫ v)
    (c : PerfectTestObject p) (z : (ptR (io p) R').obj c) : ((hom base).pow a).h.obj c :=
  ⟨((toPt (io p) base).app c (res (io p) (π 0) c z), fun i => res (io p) (π i) c z), fun i => toPt_res (io p) base (h i 0) c z⟩

theorem pow_ext {Y P : Pts p} (w : Y.Hom P) (a : ℕ) (c : PerfectTestObject p) {x y : (w.pow a).h.obj c} (h : ∀ i, x.1.2 i = y.1.2 i) : x = y :=
  Subtype.ext (Prod.ext ((x.2 0).symm.trans ((congrArg (fun s : Y.h.obj c => (w.f.app c s : P.h.obj c)) (h 0)).trans (y.2 0))) (funext h))

def powHom (base : v ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] R))) {a : ℕ} (π : Fin (a + 1) → R →ₐ[ℤ_[p]] R')
    (h : ∀ i j, Spec.map (CommRingCat.ofHom (π i).toRingHom) ≫ v = Spec.map (CommRingCat.ofHom (π j).toRingHom) ≫ v) :
    (padicAlgebraPoints p R').Hom ((hom base).pow a) where
  f :=
    { app c := TypeCat.ofHom (powApp base π h c)
      naturality _ c' _ := by
        ext z
        exact pow_ext (hom base) a c' fun _ => Subtype.ext rfl }
  t g c _ := pow_ext (hom base) a (c.tw g) fun _ => Subtype.ext rfl

theorem powApp_bijective (base : v ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] R))) {a : ℕ}
    (π : Fin (a + 1) → R →ₐ[ℤ_[p]] R')
    (h : ∀ i j, Spec.map (CommRingCat.ofHom (π i).toRingHom) ≫ v = Spec.map (CommRingCat.ofHom (π j).toRingHom) ≫ v)
    (c : PerfectTestObject p) (u : ∀ y : Fin (a + 1) → R →+* c.A,
      (∀ i j, Spec.map (CommRingCat.ofHom (y i)) ≫ v = Spec.map (CommRingCat.ofHom (y j)) ≫ v) →
      ∃! z : R' →+* c.A, ∀ i, z.comp (π i).toRingHom = y i) : Function.Bijective (powApp base π h c) := by
  refine (Function.bijective_iff_existsUnique _).2 fun x => ?_
  obtain ⟨z, hz, hu⟩ := exists_unique_res (io p) base π c u x.1.1 x.1.2 x.2
  exact ⟨z, pow_ext (hom base) a c hz, fun z' hz' => hu z' fun i => congrArg (fun y : ((hom base).pow a).h.obj c => y.1.2 i) hz'⟩

theorem exists_cover {d N : ℕ} (h : IsModel d N f) (val : ∀ c : PerfectTestObject p, Valuative p c.A) (ref : ∀ c : PerfectTestObject p, Refines c.A) :
    ∃ (Y : Pts p) (v : Y.Hom (padicSchemePoints f)), (∀ c, Function.Surjective (v.f.app c)) ∧
      ∀ a, ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℤ_[p] R) (w : (padicAlgebraPoints p R).Hom (v.pow a)),
        Framed p d R ∧ ∀ c, Function.Bijective (w.f.app c) := by
  haveI := proper h
  obtain ⟨R, _, _, v, hv, hl⟩ := exists_patch (f := f) h.smooth
  refine ⟨padicAlgebraPoints p R, hom hv.base, fun c =>
    toPt_surjective (io p) hv.base c (hl c.A (val c) (ref c)), fun a => ?_⟩
  obtain ⟨R', _, _, π, hR, hπ, u⟩ := hv.exists_pow a
  exact ⟨R', inferInstance, inferInstance, powHom hv.base π hπ, hR, fun c => powApp_bijective hv.base π hπ c (u c.A)⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Cover
