import Gln.Reciprocity.AllWeights.PadicHodgeTheory.HodgeTateWeights.TwistDefs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.AdicCompletion

set_option maxHeartbeats 100000

noncomputable section

open CategoryTheory AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable (p : ℕ) [Fact p.Prime]

def AinfSetting : Setting p (Γ p) (Ainf p) where
  σ g := (σA g).toRingHom
  sigma_algebraMap₂ g := (σA g).commutes
  χ g := cyclotomicCharacter (Qp p) p g.toRingEquiv
  I := RingHom.ker (θ p)
  σ_mem g a h := by
    change θ p (σA g a) = 0
    rw [θ_σA, show θ p a = 0 from h, map_zero]

def io : ℤ_[p] →+* PadicComplexIntegers₃ p := (θ p).comp (algebraMap ℤ_[p] (Ainf p))

structure Site where
  C : Type 1
  [cat : Category.{0} C]
  tw : Γ p → C ⥤ C

attribute [instance] Site.cat

abbrev testObjectSite : Site p := ⟨PerfectTestObject p, twF⟩

structure Pts where
  h : PerfectTestObject p ⥤ Type
  t : ∀ (g : Γ p) (c : PerfectTestObject p), h.obj c → h.obj (c.tw g)
  nat : ∀ (g : Γ p) {c c' : PerfectTestObject p} (a : c ⟶ c') x, h.map ((twF g).map a) (t g c x) = t g c' (h.map a x)

variable {p}

theorem padicIntEmbedding_apply (a : ℤ_[p]) : io p a = θ p (algebraMap ℤ_[p] (Ainf p) a) := RingHom.comp_apply _ _ a

theorem mem_fix (g : Γ p) : g ∈ Fix (io p) := fun a => by rw [padicIntEmbedding_apply, ← θ_σA, (σA g).commutes]

@[reducible] def Pts.tw (P : Pts p) (g : Γ p) : P.h.Elements ⥤ P.h.Elements where
  obj c := P.h.elementsMk (c.1.tw g) (P.t g c.1 c.2)
  map {c c'} a := ⟨(twF g).map a.1, (P.nat g a.1 c.2).trans (congrArg (P.t g c'.1) a.2)⟩
  map_id _ := CategoryTheory.Functor.Elements.hom_ext rfl
  map_comp _ _ := CategoryTheory.Functor.Elements.hom_ext rfl

abbrev Pts.site (P : Pts p) : Site p := ⟨P.h.Elements, P.tw⟩

structure Pts.Hom (P Q : Pts p) where
  f : P.h ⟶ Q.h
  t : ∀ g c x, f.app (c.tw g) (P.t g c x) = Q.t g c (f.app c x)

def padicSchemePoints {X : Scheme.{0}} (f : X ⟶ Spec (.of ℤ_[p])) : Pts p where
  h := pt (io p) f
  t g := twPt (io p) f ⟨g, mem_fix g⟩
  nat g := twPt_map (io p) f ⟨g, mem_fix g⟩

variable (p) in
def padicAlgebraPoints (R : Type) [CommRing R] [Algebra ℤ_[p] R] : Pts p where
  h := ptR (io p) R
  t g c y := ⟨y.1, y.2.trans (RingHom.ext fun a => congrArg c.o (by rw [opaqueCopy_eq]; exact (mem_fix g a).symm))⟩
  nat _ := fun _ _ => Subtype.ext rfl

def Pts.Hom.pow {Y P : Pts p} (v : Y.Hom P) (a : ℕ) : Pts p where
  h :=
    { obj c := {z : P.h.obj c × (Fin (a + 1) → Y.h.obj c) // ∀ i, v.f.app c (z.2 i) = z.1}
      map u := TypeCat.ofHom fun z => ⟨(P.h.map u z.1.1, fun i => Y.h.map u (z.1.2 i)), fun i => by
        rw [← z.2 i]; exact NatTrans.naturality_apply v.f u _⟩
      map_id _ := by ext z <;> simp
      map_comp _ _ := by ext z <;> simp }
  t g c z := ⟨(P.t g c z.1.1, fun i => Y.t g c (z.1.2 i)), fun i => (v.t g c _).trans (congrArg _ (z.2 i))⟩
  nat g := fun u z => Subtype.ext (Prod.ext (P.nat g u z.1.1) (funext fun i => Y.nat g u (z.1.2 i)))

structure Coef (X : Site p) where
  F : X.C ⥤ ModuleCat.{0} (Ainf p)
  a : ∀ g c, (X.tw g ⋙ F).obj c →ₛₗ[(AinfSetting p).σ g] F.obj c
  nat : ∀ g {c c'} (u : c ⟶ c') x, a g c' ((X.tw g ⋙ F).map u x) = F.map u (a g c x)

variable {X X' : Site p}

def Coef.on (K : Coef (testObjectSite p)) (P : Pts p) : Coef P.site where
  F := CategoryOfElements.π P.h ⋙ K.F
  a g c := K.a g c.1
  nat g := fun u x => K.nat g u.1 x

def Coef.twist (K : Coef X) (j : ℤ) : Coef X where
  F := K.F
  a g c := (AinfSetting p).c g j • K.a g c
  nat g := fun u x => by
    change (AinfSetting p).c g j • K.a g _ _ = (K.F.map u).hom ((AinfSetting p).c g j • K.a g _ x)
    rw [map_smul, K.nat]

structure Coef.Map (K : Coef X) (K' : Coef X') where
  G : X'.C ⥤ X.C
  u : G ⋙ K.F ⟶ K'.F
  κ : ∀ g, G ⋙ X.tw g ⟶ X'.tw g ⋙ G
  comm : ∀ g c (x : K.F.obj ((X.tw g).obj (G.obj c))),
    u.app c (K.a g (G.obj c) x) = K'.a g c (u.app ((X'.tw g).obj c) (K.F.map ((κ g).app c) x))

structure Coef.Hom (K K' : Coef X) where
  u : K.F ⟶ K'.F
  comm : ∀ g c x, u.app c (K.a g c x) = K'.a g c (u.app ((X.tw g).obj c) x)

structure Coef.Sub (K : Coef X) where
  W : ∀ c, Submodule (Ainf p) (K.F.obj c)
  map : ∀ {c c'} (u : c ⟶ c'), ∀ x ∈ W c, K.F.map u x ∈ W c'
  act : ∀ g c, ∀ x ∈ W ((X.tw g).obj c), K.a g c x ∈ W c

section

variable {R R' M M' : Type} [CommRing R] [CommRing R'] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M'] {σ : R →+* R'}
  {U V : Submodule R M} {U' V' : Submodule R' M'}

def sqMap (f : M →ₛₗ[σ] M') (hU : ∀ x ∈ U, f x ∈ U') (hV : ∀ x ∈ V, f x ∈ V') :
    (U ⧸ V.submoduleOf U) →ₛₗ[σ] (U' ⧸ V'.submoduleOf U') :=
  Submodule.mapQ _ _ ((f.domRestrict U).codRestrict U' fun x => hU x.1 x.2) fun x hx => hV x.1 hx

theorem sqMap_mk (f : M →ₛₗ[σ] M') (hU : ∀ x ∈ U, f x ∈ U') (hV : ∀ x ∈ V, f x ∈ V') (x : U) :
    sqMap f hU hV (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨f x.1, hU x.1 x.2⟩ := rfl

end

def Coef.sqF {K : Coef X} (U V : K.Sub) : X.C ⥤ ModuleCat.{0} (Ainf p) where
  obj c := ModuleCat.of _ (U.W c ⧸ (V.W c).submoduleOf (U.W c))
  map u := ModuleCat.ofHom (sqMap (K.F.map u).hom (U.map u) (V.map u))
  map_id c := ModuleCat.hom_ext (LinearMap.ext fun x => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (sqMap_mk _ (U.map _) (V.map _) y).trans (congrArg Submodule.Quotient.mk (Subtype.ext (K.F.map_id_apply c y.1))))
  map_comp u v := ModuleCat.hom_ext (LinearMap.ext fun x => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (sqMap_mk _ (U.map _) (V.map _) y).trans (congrArg Submodule.Quotient.mk (Subtype.ext (K.F.map_comp_apply u v y.1))))

def Coef.sqA {K : Coef X} (U V : K.Sub) (g : Γ p) (c : X.C) :
    (Coef.sqF U V).obj ((X.tw g).obj c) →ₛₗ[(AinfSetting p).σ g] (Coef.sqF U V).obj c :=
  sqMap (M := K.F.obj ((X.tw g).obj c)) (K.a g c) (U.act g c) (V.act g c)

theorem Coef.subquotientAction_naturality {K : Coef X} (U V : K.Sub) (g : Γ p) {c c' : X.C} (u : c ⟶ c') (x : (Coef.sqF U V).obj ((X.tw g).obj c)) :
    Coef.sqA U V g c' ((Coef.sqF U V).map ((X.tw g).map u) x) = (Coef.sqF U V).map u (Coef.sqA U V g c x) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (M := U.W ((X.tw g).obj c)) ((V.W _).submoduleOf _) x
  exact congrArg (Submodule.Quotient.mk (M := U.W c') (p := (V.W c').submoduleOf _)) (Subtype.ext (K.nat g u y.1))

def Coef.sq {K : Coef X} (U V : K.Sub) : Coef X where
  F := Coef.sqF U V
  a := Coef.sqA U V
  nat := Coef.subquotientAction_naturality U V

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
