import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.TensorExtLemmas
import Gln.Functoriality.SmallRank.EtaleCohomology.SheavesToFunctors.LocallyConstantFunctions

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.CoreB

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ in
theorem nat_two {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasExt.{w₁} A] [EnoughInjectives A]
    {A' : Type u₂} [Category.{v₂} A'] [Abelian A'] [HasExt.{w₂} A'] {C : Type u₃} [Category.{v₃} C] [Abelian C] [HasExt.{w₃} C]
    {C' : Type u₄} [Category.{v₄} C'] [Abelian C'] [HasExt.{w₄} C'] {Φ : A ⥤ C} {G : C ⥤ C'} {F : A ⥤ A'} {Φ' : A' ⥤ C'}
    [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ] [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [Φ'.Additive]
    [PreservesFiniteLimits Φ'] [PreservesFiniteColimits Φ'] (τ : Φ ⋙ G ⟶ F ⋙ Φ') {O B : A} {i : ℕ} (x : Ext.{w₁} O B i) :
    Ext.comp (Z := Φ'.obj (F.obj B)) ((x.mapExactFunctor Φ : Ext.{w₃} _ _ i).mapExactFunctor G : Ext.{w₄} _ _ i)
        (Ext.mk₀ (τ.app B)) (add_zero i) =
      Ext.comp (X := G.obj (Φ.obj O)) (Y := Φ'.obj (F.obj O)) (Ext.mk₀ (τ.app O))
        ((x.mapExactFunctor F : Ext.{w₂} _ _ i).mapExactFunctor Φ') (zero_add i) :=
  (congrArg (fun y => Ext.comp y (Ext.mk₀ (τ.app B)) (add_zero i)) (EtaleSheafToFunctor.EtalePullbackFunctoriality.map_map Φ G i x)).trans
    ((EtaleCohomologyTheory.Cup.map_nat τ i x).trans
      (congrArg (fun y => Ext.comp (Ext.mk₀ (τ.app O)) y (zero_add i)) (EtaleSheafToFunctor.EtalePullbackFunctoriality.map_map F Φ' i x).symm))

variable {p : ℕ} [Fact p.Prime] {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁] {ι : R₀ →+* PadicComplexIntegers₃ p}
  {ι₁ : R₁ →+* PadicComplexIntegers₃ p} {X X₁ : Scheme.{0}} {f : X ⟶ UnitarySimilitudeShimura.Sp R₀} {f₁ : X₁ ⟶ UnitarySimilitudeShimura.Sp R₁} {Ω Ω₁ : Type}
  [CommRing Ω] [CommRing Ω₁] {φ₀ : R₀ →+* Ω} {φ₁ : R₁ →+* Ω₁}
  {J : EtaleSheafToFunctor.Emb ι φ₀} {J₁ : EtaleSheafToFunctor.Emb ι₁ φ₁} {G : TestObjectOverScheme ι₁ f₁ ⥤ TestObjectOverScheme ι f} {a' : EtaleSheafToFunctor.GeometricFibre₂ f₁ φ₁ ⟶ EtaleSheafToFunctor.GeometricFibre₂ f φ₀}
  (D : EtaleSheafToFunctor.EtalePullbackFunctoriality.EtalePullbackDatum J J₁ G a') {Λ : Type} [CommRing Λ]

variable (J) in
def cl {B : EtaleCohomologyTheory.Sh Λ (EtaleSheafToFunctor.GeometricFibre₂ f φ₀)} {E : Fab (TestObjectOverScheme ι f)} (w : (EtaleSheafToFunctor.Phi f J Λ).obj B ⟶ E) {i : ℕ}
    (x : Ext (EtaleCohomologyTheory.one Λ (EtaleSheafToFunctor.GeometricFibre₂ f φ₀)) B i) : Ext.{2} (ZZ (TestObjectOverScheme ι f)) E i :=
  (Ext.mk₀ (EtaleSheafToFunctor.u J Λ)).comp ((x.mapExactFunctor (EtaleSheafToFunctor.Phi f J Λ)).comp (Ext.mk₀ w) (add_zero i)) (zero_add i)

def res {Y Y₁ : Scheme.{0}} (a : Y₁ ⟶ Y) {B : EtaleCohomologyTheory.Sh Λ Y} {N : EtaleCohomologyTheory.Sh Λ Y₁} (κ : (EtaleCohomologyTheory.pb Λ a).obj B ⟶ N) {i : ℕ}
    (x : Ext (EtaleCohomologyTheory.one Λ Y) B i) : Ext (EtaleCohomologyTheory.one Λ Y₁) N i :=
  (Ext.mk₀ ((EtaleCohomologyTheory.constantSheafPullbackIso Λ a).inv.app (ModuleCat.of Λ Λ))).comp
    ((x.mapExactFunctor (EtaleCohomologyTheory.pb Λ a)).comp (Ext.mk₀ κ) (add_zero i)) (zero_add i)

theorem cl_comp {B : EtaleCohomologyTheory.Sh Λ (EtaleSheafToFunctor.GeometricFibre₂ f φ₀)} {E E' : Fab (TestObjectOverScheme ι f)} (w : (EtaleSheafToFunctor.Phi f J Λ).obj B ⟶ E) (g : E ⟶ E') {i : ℕ}
    (x : Ext (EtaleCohomologyTheory.one Λ (EtaleSheafToFunctor.GeometricFibre₂ f φ₀)) B i) : (cl J w x).comp (Ext.mk₀ g) (add_zero i) = cl J (w ≫ g) x :=
  CoreA.comp_right _ _ w g

theorem pull_cl {B : EtaleCohomologyTheory.Sh Λ (EtaleSheafToFunctor.GeometricFibre₂ f φ₀)} {N : EtaleCohomologyTheory.Sh Λ (EtaleSheafToFunctor.GeometricFibre₂ f₁ φ₁)} (κ : (EtaleCohomologyTheory.pb Λ a').obj B ⟶ N)
    {E : Fab (TestObjectOverScheme ι f)} {E₁ : Fab (TestObjectOverScheme ι₁ f₁)} (t : (EtaleSheafToFunctor.Phi f J Λ).obj B ⟶ E) (ν : G ⋙ E ⟶ E₁)
    (w₁ : (EtaleSheafToFunctor.Phi f₁ J₁ Λ).obj N ⟶ E₁)
    (h : (EtaleSheafToFunctor.EtalePullbackFunctoriality.tau D Λ).app B ≫ (EtaleSheafToFunctor.Phi f₁ J₁ Λ).map κ ≫ w₁ = Functor.whiskerLeft G t ≫ ν) {i : ℕ}
    (x : Ext (EtaleCohomologyTheory.one Λ (EtaleSheafToFunctor.GeometricFibre₂ f φ₀)) B i) : cl J₁ w₁ (res a' κ x) = pull G ν i (cl J t x) :=
  CoreA.map_eq (rs G) (EtaleSheafToFunctor.Phi f₁ J₁ Λ) (x.mapExactFunctor (EtaleSheafToFunctor.Phi f J Λ)) (x.mapExactFunctor (EtaleCohomologyTheory.pb Λ a'))
    ((EtaleSheafToFunctor.EtalePullbackFunctoriality.tau D Λ).app _) ((EtaleSheafToFunctor.EtalePullbackFunctoriality.tau D Λ).app B) (EtaleSheafToFunctor.u J Λ) t ν (EtaleSheafToFunctor.u J₁ Λ) _ κ w₁
    (nat_two (EtaleSheafToFunctor.EtalePullbackFunctoriality.tau D Λ) x) (EtaleSheafToFunctor.EtalePullbackFunctoriality.whiskerLeft_unit_comp_tau D Λ _ _ (EtaleSheafToFunctor.u_of J Λ) (EtaleSheafToFunctor.u_of J₁ Λ)) h

theorem sum_cl {B N : EtaleCohomologyTheory.Sh Λ (EtaleSheafToFunctor.GeometricFibre₂ f φ₀)} {N₁ : EtaleCohomologyTheory.Sh Λ (EtaleSheafToFunctor.GeometricFibre₂ f₁ φ₁)} (κ : (EtaleCohomologyTheory.pb Λ a').obj B ⟶ N₁)
    (Ψ : EtaleCohomologyTheory.Sh Λ (EtaleSheafToFunctor.GeometricFibre₂ f φ₀) ⥤ Fab (TestObjectOverScheme ι f)) [Ψ.Additive] [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ]
    {i j m r : ℕ} (hij : i + j = m) (t : Fin r → (EtaleSheafToFunctor.Phi f J Λ ⟶ Ψ)) {L : Fab (TestObjectOverScheme ι f)} {L₁ : Fab (TestObjectOverScheme ι₁ f₁)}
    (ν : G ⋙ Ψ.obj B ⟶ L₁) (μ : Ψ.obj N ⟶ L) (w₁ : Fin r → ((EtaleSheafToFunctor.Phi f₁ J₁ Λ).obj N₁ ⟶ L₁))
    (hν : ∀ l, (EtaleSheafToFunctor.EtalePullbackFunctoriality.tau D Λ).app B ≫ (EtaleSheafToFunctor.Phi f₁ J₁ Λ).map κ ≫ w₁ l = Functor.whiskerLeft G ((t l).app B) ≫ ν)
    (inj : Function.Injective (pull G ν i)) (x : Fin r → Ext (EtaleCohomologyTheory.one Λ (EtaleSheafToFunctor.GeometricFibre₂ f φ₀)) B i) (v : Ext B N j)
    (h : ∑ l, cl J₁ (w₁ l) (res a' κ (x l)) = 0) : ∑ l, cl J ((t l).app N ≫ μ) ((x l).comp v hij) = 0 := by
  have h0 : ∑ l, cl J ((t l).app B) (x l) = 0 := inj (((map_sum (pull G ν i) _ _).trans
    ((Finset.sum_congr rfl fun l _ => (pull_cl D κ _ ν _ (hν l) (x l)).symm).trans h)).trans (map_zero _).symm)
  exact CoreA.sum_map hij (EtaleSheafToFunctor.u J Λ) x v t μ (fun l => EtaleCohomologyTheory.Cup.map_nat (t l) j v) h0

theorem smul_app {C : Type 1} [Category.{0} C] {A : Type} [CommRing A] (F : C ⥤ ModuleCat.{0} A) (b : A) (c : C)
    (y : ULift.{1} (F.obj c)) : (((ab A).map (b • 𝟙 F)).app c).hom y = ULift.up (b • y.down) := rfl

theorem map_down {C : Type 1} [Category.{0} C] {A : Type} [CommRing A] (F : C ⥤ ModuleCat.{0} A) {c c' : C} (u : c ⟶ c')
    (y : ULift.{1} (F.obj c)) : ULift.down ((((ab A).obj F).map u).hom y) = (F.map u).hom y.down := rfl

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.CoreB
