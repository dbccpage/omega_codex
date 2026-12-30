import Gln.Reciprocity.AllWeights.PadicHodgeTheory.HodgeTateWeights.PeriodSheafCohomology
import Gln.Reciprocity.AllWeights.RigidGeometry.ClosedSubspaces.LeftAdjoint

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Limits PadicHodge PerfectRingCohomology Function ReciprocityAllWeights.EtaleCohomologyOfVarieties ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

namespace MainClauses.ArithmeticGeometry.Mixed.Dr

variable {p : ℕ} [Fact p.Prime]

structure Part (P : Pts p) where
  S : ∀ c, P.h.obj c → Prop
  map : ∀ {c c'} (u : c ⟶ c') x, S c x → S c' (P.h.map u x)
  tw : ∀ g c x, S c x → S (c.tw g) (P.t g c x)

variable {P Y : Pts p}

def Part.pts (S : Part P) : Pts p where
  h :=
    { obj c := {x // S.S c x}
      map u := TypeCat.ofHom fun x => ⟨P.h.map u x.1, S.map u x.1 x.2⟩
      map_id _ := by ext x; simp
      map_comp _ _ := by ext x; simp }
  t g c x := ⟨P.t g c x.1, S.tw g c x.1 x.2⟩
  nat g := fun u x => Subtype.ext (P.nat g u x.1)

def Part.incl {S S' : Part P} (h : ∀ c x, S.S c x → S'.S c x) : S.pts.Hom S'.pts where
  f :=
    { app c := TypeCat.ofHom fun x => ⟨x.1, h c x.1 x.2⟩
      naturality _ _ _ := rfl }
  t _ _ _ := rfl

def Part.comap (S : Part P) (v : Y.Hom P) : Part Y where
  S c y := S.S c (v.f.app c y)
  map u y h := (NatTrans.naturality_apply v.f u y).symm ▸ S.map u _ h
  tw g c y h := (v.t g c y).symm ▸ S.tw g c _ h

variable {X Z : Scheme.{0}}

variable (p) in
def GenericFibreMapsInto (T : Set X) {A : Type} [CommRing A] (x : Spec (.of A) ⟶ X) : Prop := ∀ q : PrimeSpectrum A, (p : A) ∉ q.asIdeal → x q ∈ T

omit [Fact p.Prime] in
theorem GenericFibreMapsInto.comp {T : Set X} {A B : Type} [CommRing A] [CommRing B] {x : Spec (.of A) ⟶ X} (h : GenericFibreMapsInto p T x) (g : A →+* B) :
    GenericFibreMapsInto p T (Spec.map (CommRingCat.ofHom g) ≫ x) := fun q hq =>
  (congrArg (· ∈ T) (Scheme.Hom.comp_apply (Spec.map (CommRingCat.ofHom g)) x q)).mpr
    (h (PrimeSpectrum.comap g q) fun e => hq (map_natCast g p ▸ e))

variable (f : X ⟶ Spec (.of ℤ_[p]))

def inside (T : Set X) : Part (padicSchemePoints f) where
  S _ x := GenericFibreMapsInto p T x.1
  map u _ h := h.comp u.g
  tw _ _ _ h := h

def inSome (𝒯 : Set (Set X)) : Part (padicSchemePoints f) where
  S _ x := ∃ T ∈ 𝒯, GenericFibreMapsInto p T x.1
  map u _ h := h.imp fun _ h => ⟨h.1, h.2.comp u.g⟩
  tw _ _ _ h := h

def toUnion (𝒯 : Set (Set X)) : (inSome f 𝒯).pts.Hom (inside f (⋃₀ 𝒯)).pts :=
  Part.incl fun _ _ h q hq => h.imp fun _ h => ⟨h.1, h.2 q hq⟩

def Cuts (T : Set X) (i : Z ⟶ X) : Prop := IsClosedImmersion i ∧ ∀ x : X, (p : ℤ_[p]) ∉ (f x).asIdeal → (x ∈ T ↔ x ∈ Set.range i)

def IsStratum (d : ℕ) (T : Set X) : Prop := IsClosed T ∧ ∃ (Z : Scheme.{0}) (i : Z ⟶ X), Cuts f T i ∧
  SmoothOfRelativeDimension d (pullback.snd (i ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p]))))

def IsStrata (𝒯 : Set (Set X)) : Prop := 𝒯.Finite ∧ InfClosed 𝒯 ∧ ∀ T ∈ 𝒯, ∃ d, IsStratum f d T

structure IsNear {R : Type} [CommRing R] [Algebra ℤ_[p] R] (v : Spec (.of R) ⟶ X) : Prop where
  base : v ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] R))
  finite : Algebra.FiniteType ℤ_[p] R
  etale : Etale (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (p : R)))) ≫ v)

variable (p) in
def FramedOn (d : ℕ) {R : Type} [CommRing R] [Algebra ℤ_[p] R] (v : Spec (.of R) ⟶ X) (T : Set X) : Prop :=
  ∃ (S : Type) (_ : CommRing S) (_ : Algebra ℤ_[p] S) (r : R →ₐ[ℤ_[p]] S), Surjective r ∧ Framed p d S ∧
    ∀ q : PrimeSpectrum R, (p : R) ∉ q.asIdeal → (v q ∈ T ↔ RingHom.ker r ≤ q.asIdeal)

def VanishesOver (T : Set X) {c : PerfectTestObject p} (x : Spec (.of c.A) ⟶ X) {k n : ℕ} (y : AA c k n) : Prop :=
  ∀ (c' : PerfectTestObject p) (u : c ⟶ c'), GenericFibreMapsInto p T (Spec.map (CommRingCat.ofHom u.g) ≫ x) → AA.map u k n y = 0

def Same {C U : Type 1} [Category.{0} C] [Category.{0} U] {R : Type} [CommRing R] (G : U ⥤ C) (F : C ⥤ ModuleCat.{0} R) : Prop :=
  ∀ q, Bijective (FunctorExtGroup.res G (P := ZZ C) (F := F) (q := q))

def St_Glue : Prop := ∀ {C U : Type 1} [Category.{0} C] [Category.{0} U] {R : Type} [CommRing R] (G : U ⥤ C) {F₀ F₁ F₂ F₃ : C ⥤ ModuleCat.{0} R}
  (a₁ : F₀ ⟶ F₁) (a₂ : F₀ ⟶ F₂) (b₁ : F₁ ⟶ F₃) (b₂ : F₂ ⟶ F₃), a₁ ≫ b₁ = a₂ ≫ b₂ → (∀ c x, a₁.app c x = 0 → a₂.app c x = 0 → x = 0) →
    (∀ c x₁ x₂, b₁.app c x₁ = b₂.app c x₂ → ∃ x, a₁.app c x = x₁ ∧ a₂.app c x = x₂) → (∀ c, Surjective (b₁.app c)) →
    Same G F₁ → Same G F₂ → Same G F₃ → Same G F₀

variable (p)

def St_Sum : Prop := ∀ {ι : Type} [Finite ι] (Q : ι → Pts p) (P : Pts p) (w : ∀ t, (Q t).Hom P),
  (∀ c, Bijective fun z : Σ t, (Q t).h.obj c => ((w z.1).f.app c z.2 : P.h.obj c)) → ∀ (K : ℕ → Coef (testObjectSite p)) (j : ℤ) (q : ℕ),
    (∀ t, HasTwist j fun n => ((K n).on (Q t)).H q) → HasTwist j fun n => ((K n).on P).H q

structure St_Kernel : Prop where
  reduced (c : PerfectTestObject p) (a : c.A) : (∀ q : PrimeSpectrum c.A, (p : c.A) ∉ q.asIdeal → a ∈ q.asIdeal) → a = 0
  arrow {X : Scheme.{0}} {T : Set X} (_ : IsClosed T) (c : PerfectTestObject p) (x : Spec (.of c.A) ⟶ X) : ∃ (c' : PerfectTestObject p) (a : c ⟶ c'),
    GenericFibreMapsInto p T (Spec.map (CommRingCat.ofHom a.g) ≫ x) ∧ (∀ k n, Surjective (AA.map a k n)) ∧
      ∀ (d : PerfectTestObject p) (b : c ⟶ d), GenericFibreMapsInto p T (Spec.map (CommRingCat.ofHom b.g) ≫ x) → ∃! b' : c' ⟶ d, a ≫ b' = b
  empty {X : Scheme.{0}} (c : PerfectTestObject p) (x : Spec (.of c.A) ⟶ X) (k n) (y : AA c k n) : GenericFibreMapsInto p ∅ x → y = 0
  union {X : Scheme.{0}} {T T' : Set X} (_ : IsClosed T) (_ : IsClosed T') (c : PerfectTestObject p) (x : Spec (.of c.A) ⟶ X) (k n) (y : AA c k n) :
    VanishesOver T x y → VanishesOver T' x y → VanishesOver (T ∪ T') x y
  inter {X : Scheme.{0}} {T T' : Set X} (_ : IsClosed T) (_ : IsClosed T') (c : PerfectTestObject p) (x : Spec (.of c.A) ⟶ X) (k n) (y : AA c k n) :
    VanishesOver (T ∩ T') x y → ∃ a b : AA c k n, VanishesOver T x a ∧ VanishesOver T' x b ∧ y = a + b

def St_Points : Prop := ∀ {X Z : Scheme.{0}} (f : X ⟶ Spec (.of ℤ_[p])) (T : Set X) (i : Z ⟶ X), Cuts f T i →
  ∃ w : (inside f T).pts.Hom (padicSchemePoints (i ≫ f)), ∀ c, Bijective (w.f.app c)

def St_Descent : Prop := ∀ {X : Scheme.{0}} (f : X ⟶ Spec (.of ℤ_[p])) (𝒯 : Set (Set X)), 𝒯.Finite → (∀ T ∈ 𝒯, IsClosed T) →
  ∀ k n q, Bijective (((toUnion f 𝒯).res (cA p k n)).H q).f

def St_Charts : Prop := ∀ (S : Type) [CommRing S] [Algebra ℤ_[p] S] {ι : Type} [Finite ι] (d : ι → ℕ) (I : ι → Ideal S),
  Algebra.FiniteType ℤ_[p] S → (∀ t, LocallyFramed p (d t) (S ⧸ I t)) →
    ∃ (m : ℕ) (R : Fin m → Type) (_ : ∀ l, CommRing (R l)) (_ : ∀ l, Algebra ℤ_[p] (R l)) (φ : ∀ l, S →ₐ[ℤ_[p]] R l),
      (∀ l, Algebra.FiniteType ℤ_[p] (R l) ∧ ((algebraMap (R l) (Localization.Away (p : R l))).comp (φ l).toRingHom).Etale ∧
        ∀ t, Framed p (d t) (R l ⧸ (I t).map (φ l))) ∧
      ∀ (A : Type) [CommRing A], Valuative p A → ∀ y : S →+* A, ∃ e : Fin m → A, CompleteOrthogonalIdempotents e ∧
        ∀ l, ∃ y' : R l →+* A ⧸ Ideal.span {1 - e l}, y'.comp (φ l).toRingHom = (Ideal.Quotient.mk _).comp y

def St_Patch : Prop := ∀ {X : Scheme.{0}} (f : X ⟶ Spec (.of ℤ_[p])) [LocallyOfFiniteType f] [QuasiCompact f] {ι : Type} [Finite ι] (d : ι → ℕ) (T : ι → Set X),
  (∀ t, IsStratum f (d t) (T t)) → ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℤ_[p] R) (v : Spec (.of R) ⟶ X), IsNear f v ∧ (∀ t, FramedOn p (d t) v (T t)) ∧
    ∀ (A : Type) [CommRing A], Valuative p A → Refines A → ∀ x : Spec (.of A) ⟶ X, ∃ y : R →+* A, Spec.map (CommRingCat.ofHom y) ≫ v = x

def St_Cover : Prop := ∀ {X : Scheme.{0}} (f : X ⟶ Spec (.of ℤ_[p])) [IsProper f] (𝒯 : Set (Set X)), IsStrata f 𝒯 →
  ∃ (Y : Pts p) (v : Y.Hom (padicSchemePoints f)), (∀ c, Surjective (v.f.app c)) ∧ ∀ (a : ℕ), ∀ T ∈ 𝒯,
    ∃ (d : ℕ) (R : Type) (_ : CommRing R) (_ : Algebra ℤ_[p] R) (w : (padicAlgebraPoints p R).Hom ((inside f T).comap (Cech.pr v a)).pts),
      Framed p d R ∧ ∀ c, Bijective (w.f.app c)

def St_Weights : Prop := ∀ {X E : Scheme.{0}} (f : X ⟶ Spec (.of ℤ_[p])) [IsProper f] (𝒯 : Set (Set X)) (e : E ⟶ X), IsStrata f 𝒯 → Cuts f (⋃₀ 𝒯) e →
  ∀ k i : ℕ, HasWeights (Finset.Ico (-i : ℤ) k) (PeriodSheafCohomology (e ≫ f) k i)

end MainClauses.ArithmeticGeometry.Mixed.Dr
