import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.CohomologyWithOperators
import Gln.Functoriality.SmallRank.EtaleCohomology.SheavesToFunctors.LocallyConstantFunctions
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.AdicCohomology

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Alpha

variable {p : ℕ} [Fact p.Prime]

theorem lc_tw (c : PerfectTestObject p) (g : Γ p) {S : Type} [CommRing S] (π : WittVector p c.T →+* S) {ι : Type} (z : ι → S) (φ) :
    (c.tw g).lc π z φ = c.lc π z φ := rfl

theorem lc_post {c : PerfectTestObject p} (hc : T.LC p c) {S S' : Type} [CommRing S] [CommRing S'] (π : WittVector p c.T →+* S) (π' : WittVector p c.T →+* S')
    (b : S →+* S') (h : ∀ y, b (π y) = π' y) {ι : Type} (z : ι → S) (z' : ι → S') (hz : ∀ a, b (z a) = z' a) (φ) :
    b (c.lc π z φ) = c.lc π' z' φ := by
  have e : PerfectTestObject.Hom.lc (𝟙 c) φ = φ := LocallyConstant.ext fun q => congrArg φ (PrimeSpectrum.ext (Ideal.comap_id _))
  rw [hc.nat c (𝟙 c) _ _ π π' b (RingHom.ext fun y => (h y).trans (congrArg π' (WittVector.ext fun _ => rfl))) _ z φ, e,
    show b ∘ z = z' from funext hz]

theorem pull_post {C C' : Type 1} [Category.{0} C] [Category.{0} C'] (G : C' ⥤ C) {E F : Fab C} {E' F' : Fab C'}
    (u : E ⟶ F) (u' : E' ⟶ F') (e : G ⋙ E ⟶ E') (e' : G ⋙ F ⟶ F') (h : Functor.whiskerLeft G u ≫ e' = e ≫ u') (q : ℕ)
    (y : Ext.{2} (ZZ C) E q) :
    pull G e' q (y.comp (Ext.mk₀ u) (add_zero q)) = (pull G e q y).comp (Ext.mk₀ u') (add_zero q) := by
  change (extWhiskerHom G (y.comp (Ext.mk₀ u) (add_zero q))).comp (Ext.mk₀ e') (add_zero q) =
    ((extWhiskerHom G y).comp (Ext.mk₀ e) (add_zero q)).comp (Ext.mk₀ u') (add_zero q)
  rw [extWhiskerHom_postcomp, post_post, post_post, h]

theorem act_eq {X : Site p} (K : Coef X) (q : ℕ) (g : Γ p) (y : (K.H q).X) :
    (K.H q).act g y = pull (X.tw g) (E := (PerfectRingCohomology.ab _).obj K.F) (semiMk (K.a g) (K.nat g)) q y := rfl

theorem tw_app (P : Pts p) (k n : ℕ) (g : Γ p) (c : P.h.Elements) (x : AA (PerfectTestObject.tw c.1 g) k n) :
    (semiMk (((cA p k n).on P).a g) (((cA p k n).on P).nat g)).app c (ULift.up x) = ULift.up (AA.tw g c.1 k n x) := rfl

theorem square {C C' : Type 1} [Category.{0} C] [Category.{0} C'] (G : C' ⥤ C) {E F : Fab C} {E' F' : Fab C'}
    (u : E ⟶ F) (u' : E' ⟶ F') (e : G ⋙ E ⟶ E') (e' : G ⋙ F ⟶ F')
    (h : ∀ c x, e'.app c (u.app (G.obj c) x) = u'.app c (e.app c x)) : Functor.whiskerLeft G u ≫ e' = e ≫ u' := by
  ext c x
  exact h c x

theorem etalePull_eq_cohomologyPullback {X Y : Scheme.{0}} (a : X ⟶ Y) (n i : ℕ) (x : EtaleCohomologyTheory.TorsionEtaleCohomology p Y n i) :
    EtaleCohomologyTheory.ConstantSheafCohomology.pull a (EtaleCohomologyTheory.Zn p n) i x = EtaleCohomologyModPower.pb a x :=
  Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ ((EtaleCohomologyTheory.constantSheafPullbackIso ℤ_[p] a).inv.app _)) (x.mapExactFunctor (EtaleCohomologyTheory.pb ℤ_[p] a))
    (Ext.mk₀ ((EtaleCohomologyTheory.constantSheafPullbackIso ℤ_[p] a).hom.app _)) (zero_add i)

def idL (P : Pts p) (g : Γ p) (n : ℕ) : P.tw g ⋙ (PerfectRingCohomology.ab ℤ_[p]).obj (CategoryOfElements.π P.h ⋙ Lam p n) ⟶
    (PerfectRingCohomology.ab ℤ_[p]).obj (CategoryOfElements.π P.h ⋙ Lam p n) where
  app c := AddCommGrpCat.ofHom (AddMonoidHom.id (ULift.{1} (LocallyConstant (PrimeSpectrum c.1.A) (ZMod (p ^ n)))))
  naturality _ _ _ := AddCommGrpCat.ext fun _ => rfl

theorem twistIdentity_app_locallyConstant (P : Pts p) (g : Γ p) (n : ℕ) (c : P.h.Elements) (x : LocallyConstant (PrimeSpectrum c.1.A) (ZMod (p ^ n))) :
    (idL P g n).app c (ULift.up x) = ULift.up x := rfl

theorem αf_pull {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}} {f : X ⟶ UnitarySimilitudeShimura.Sp R₀} {Ω : Type} [CommRing Ω]
    {φ₀ : R₀ →+* Ω} {J : EtaleSheafToFunctor.Emb ι φ₀} {G : TestObjectOverScheme ι f ⥤ TestObjectOverScheme ι f} {a : EtaleSheafToFunctor.GeometricFibre₂ f φ₀ ⟶ EtaleSheafToFunctor.GeometricFibre₂ f φ₀} (D : EtaleSheafToFunctor.EtalePullbackFunctoriality.EtalePullbackDatum J J G a) (i n : ℕ)
    (e : G ⋙ (PerfectRingCohomology.ab ℤ_[p]).obj (ZModPowOnTestObjects ι f n) ⟶ (PerfectRingCohomology.ab ℤ_[p]).obj (ZModPowOnTestObjects ι f n))
    (he : ∀ c (m : ZMod (p ^ n)), e.app c (ULift.up (LocallyConstant.const _ m)) = ULift.up (LocallyConstant.const _ m))
    (x : EtaleCohomologyTheory.TorsionEtaleCohomology p (EtaleSheafToFunctor.GeometricFibre₂ f φ₀) n i) :
    EtaleSheafToFunctor.αf (f := f) J i n (EtaleCohomologyTheory.ConstantSheafCohomology.pull a (EtaleCohomologyTheory.Zn p n) i x) = pull G e i (EtaleSheafToFunctor.αf (f := f) J i n x) := by
  refine (congrArg (EtaleSheafToFunctor.αf (f := f) J i n) (etalePull_eq_cohomologyPullback a n i x)).trans ?_
  unfold EtaleSheafToFunctor.αf
  exact EtaleSheafToFunctor.EtalePullbackFunctoriality.pull_eq D (EtaleSheafToFunctor.u J ℤ_[p]) (EtaleSheafToFunctor.u J ℤ_[p]) (EtaleSheafToFunctor.w J n) (EtaleSheafToFunctor.w J n) e he (EtaleSheafToFunctor.u_of J ℤ_[p]) (EtaleSheafToFunctor.u_of J ℤ_[p])
    (EtaleSheafToFunctor.w_cs J n) (EtaleSheafToFunctor.w_cs J n) x

def onH {X : Site p} (K : Coef X) {F : X.C ⥤ ModuleCat.{0} ℤ_[p]} (u : (PerfectRingCohomology.ab _).obj F ⟶ (PerfectRingCohomology.ab _).obj K.F)
    (h : Semi (algebraMap ℤ_[p] (Ainf p)) u) (q : ℕ) : FunctorExtGroup (ZZ X.C) F q →ₛₗ[algebraMap ℤ_[p] (Ainf p)] (K.H q).X := FunctorExtGroup.semilinearMap₂ u h

theorem mapOnCohomology_apply {X : Site p} (K : Coef X) {F : X.C ⥤ ModuleCat.{0} ℤ_[p]} (u : (PerfectRingCohomology.ab _).obj F ⟶ (PerfectRingCohomology.ab _).obj K.F)
    (h : Semi (algebraMap ℤ_[p] (Ainf p)) u) (q : ℕ) (y) : onH K u h q y = Ext.comp y (Ext.mk₀ u) (add_zero q) := rfl

section

variable {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp R₀) {Ω : Type} [CommRing Ω]
  {φ₀ : R₀ →+* Ω} (J : EtaleSheafToFunctor.Emb ι φ₀) (i n : ℕ)

theorem αf_add (x y : EtaleCohomologyTheory.TorsionEtaleCohomology p (UnitarySimilitudeShimura.bc f φ₀) n i) :
    EtaleSheafToFunctor.αf (f := f) J i n (x + y : EtaleCohomologyTheory.TorsionEtaleCohomology p (UnitarySimilitudeShimura.bc f φ₀) n i) = EtaleSheafToFunctor.αf (f := f) J i n x + EtaleSheafToFunctor.αf (f := f) J i n y :=
  EtaleSheafToFunctor.αf_add J i n x y

theorem αf_smul (a : ℤ_[p]) (x : EtaleCohomologyTheory.TorsionEtaleCohomology p (UnitarySimilitudeShimura.bc f φ₀) n i) :
    EtaleSheafToFunctor.αf (f := f) J i n (a • x : EtaleCohomologyTheory.TorsionEtaleCohomology p (UnitarySimilitudeShimura.bc f φ₀) n i) = a • EtaleSheafToFunctor.αf (f := f) J i n x :=
  EtaleSheafToFunctor.αf_smul J i n a x

end

theorem smul_eq_zero {C : Type 1} [Category.{0} C] {R : Type} [CommRing R] {P : Fab C} {G : C ⥤ ModuleCat.{0} R} (s : R)
    (hs : ∀ c (y : G.obj c), s • y = 0) {q : ℕ} (x : FunctorExtGroup P G q) : s • x = 0 := by
  have : s • 𝟙 G = 0 := by
    ext c y
    exact hs c y
  rw [FunctorExtGroup.smul_def, this]
  exact FunctorExtGroup.map_zero' x

theorem smul_H {X : Site p} (K : Coef X) (s : Ainf p) (hs : ∀ c (y : K.F.obj c), s • y = 0) (q : ℕ) (x : (K.H q).X) : s • x = 0 :=
  smul_eq_zero s hs x

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Alpha
