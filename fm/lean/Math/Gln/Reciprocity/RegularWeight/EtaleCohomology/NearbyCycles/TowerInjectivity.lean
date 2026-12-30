import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.LocalityOnOpens
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedTensorProduct.TotalComplexUnit
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.Statements
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.StrictlyHenselianDomains
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.Constructibility
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.DirectSystems
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ArrowCategory
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.ProetaleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.CofilteredBaseChange
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Gln.Functoriality.SmallRank.EtaleCohomology.StrictHenselization.Cohomology
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
open NearbyCycles.CanonicalArrowCartesianCriterion
noncomputable section
namespace NearbyCycles
namespace TowerTransitionMono
variable {Λ : Type} [Field Λ] {l : ℕ}

theorem trP {G' G W : SmallScheme₂} {ν : G' ⟶ G} (τ : Tow l ν) (g : G ⟶ W) {k j : τ.I} (f : k ⟶ j) :
    (τ.F.map f).left ≫ (τ.F.obj j).hom ≫ g = (τ.F.obj k).hom ≫ g := by
  rw [← Category.assoc, Over.w (τ.F.map f)]

theorem cohomologySheafMap_id {S : SmallScheme₂} (K : D Λ S) (m : ℤ) : hsm (DerivedArrowOver.id K) m = 𝟙 _ := by
  rw [show DerivedArrowOver.id K = DerivedArrowOver.ofD₀ (𝟙 K) from rfl, homologySheafMap_ofDerivedHom, CategoryTheory.Functor.map_id]

theorem kernelSubobject_eq_bot_of_mono {C : Type*} [Category C] [Abelian C] {A B : C} (h : A ⟶ B) (hm : Mono h) :
    kernelSubobject h = ⊥ := by
  rw [← Subobject.mk_arrow (kernelSubobject h), Subobject.mk_eq_bot_iff_zero]
  exact (cancel_mono h).1 (by rw [kernelSubobject_arrow_comp, zero_comp])

theorem mono_of_kernelSubobject_le_bot {C : Type*} [Category C] [Abelian C] {A B : C} (h : A ⟶ B)
    (hk : kernelSubobject h ≤ ⊥) : Mono h :=
  Preadditive.mono_of_cancel_zero h fun g w =>
    (Subobject.bot_factors_iff_zero g).1 (Subobject.factors_of_le g hk (kernelSubobject_factors h g w))

theorem mono_of_forall {C : Type*} [Category C] [Abelian C] {A B : C} (h : A ⟶ B) (P : Subobject A → Prop)
    (H : ∀ Q, P Q → kernelSubobject h ≤ Q) (hP : P ⊥) : Mono h :=
  mono_of_kernelSubobject_le_bot h (H ⊥ hP)

end TowerTransitionMono

variable (Λ : Type) [Field Λ] (l : ℕ)

def TwInj : Prop := ∀ ⦃G' G W S : SmallScheme₂⦄ [IsQuasiCompactSeparated G] [IsQuasiCompactSeparated W] [IsQuasiCompactSeparated S] [IsNoetherian S] (ν : G' ⟶ G) (g : G ⟶ W)
  (s : S ⟶ W) (τ : Tow l ν) ⦃B' : D Λ G'⦄ ⦃B : D Λ G⦄ (a : DerivedArrowOver ν 0 B' B), a.IsCartesianOfDegree → Bdd B →
  ∀ (x' : NearbyCyclesData (ν ≫ g) s B') x κ, TwFam Λ l τ a x' x κ →
  ∀ (t : ∀ ⦃k j : τ.I⦄ (_ : k ⟶ j), DerivedArrowOver (𝟙 S) 0 (x k).B₀ (x j).B₀),
    (∀ ⦃k j : τ.I⦄ (f : k ⟶ j), IsCanonicalOverComp (x k) (x j)
      (DerivedArrowOver.tr B (τ.F.map f).left (τ.F.obj j).hom (τ.F.obj k).hom (Over.w (τ.F.map f))) (TowerTransitionMono.trP τ g f) (t f)) →
    ∀ j (m : ℤ) (Q : Subobject (hs (x j).B₀ m)), (∀ k (f : k ⟶ j), kernelSubobject (hsm (t f) m) ≤ Q) →
      kernelSubobject (hsm (κ j) m) ≤ Q

namespace TowerTransitionMono

theorem twMono_of (hA : PrimeToEllCoveringRetraction₂ Λ l) (hI : TwInj Λ l) : TwMono Λ l := by
  intro G' G W S _ _ _ _ ν g s τ B' B a ha hB x' x κ fam j m
  obtain ⟨T⟩ := EtaleDuality.tensorDataExists_holds Λ
  have hBj : ∀ j, Bdd ((derivedEtalePullback Λ (τ.F.obj j).hom).obj B) := fun j => (DerivedArrowOver.cart_isCartesianOfDegree _ B).bdd hB
  have et : ∀ ⦃k j : τ.I⦄ (f : k ⟶ j), ∃ t, IsCanonicalOverComp (x k) (x j)
      (DerivedArrowOver.tr B (τ.F.map f).left (τ.F.obj j).hom (τ.F.obj k).hom (Over.w (τ.F.map f))) (trP τ g f) t :=
    fun k j f => exists_can _ _ _ _
  choose t ht using et
  have split : ∀ ⦃k j : τ.I⦄ (f : k ⟶ j), Mono (hsm (t f) m) := by
    intro k j f
    obtain ⟨xt⟩ := nonempty_nearbyCyclesData_of_boundedBelow ((τ.F.map f).left ≫ (τ.F.obj j).hom ≫ g) s _ (hBj k)
    obtain ⟨κt, hκt⟩ := exists_can xt (x j)
      (DerivedArrowOver.tr B (τ.F.map f).left (τ.F.obj j).hom (τ.F.obj k).hom (Over.w (τ.F.map f))) rfl
    obtain ⟨r, hr⟩ := (hA T (τ.F.map f).left ((τ.F.obj j).hom ≫ g) s (τ.et' f)).1 _ xt (x j) κt
      (DerivedArrowOver.tr_isCartesianOfDegree _ _ _ _ _) (hBj j) hκt
    obtain ⟨ι, hι⟩ := exists_can (x k) xt (DerivedArrowOver.id _) (by rw [trP τ g f]; exact Category.id_comp _)
    have hιc := isCartesian_of_canG_id _ _ _ _ (DerivedArrowOver.id_isCartesianOfDegree _) hι
    obtain ⟨ι', hι'⟩ := (hιc.bij (𝟙 S) (𝟙 S) (by simp) 0 0 (by simp) xt.B₀).2 (DerivedArrowOver.id _)
    beta_reduce at hι'
    have c := can_comp (by simp : 𝟙 _ ≫ (τ.F.map f).left = (τ.F.map f).left) hι hκt
    rw [DerivedArrowOver.id_comp] at c
    have e := can_unique _ _ _ _ (ht f) c
    have h1 : hsm (t f) m ≫ (hsm ι' m ≫ hsm r m) = 𝟙 _ := by
      rw [e, homologySheafMap_comp, Category.assoc, ← Category.assoc (hsm ι m), ← homologySheafMap_comp, hι', cohomologySheafMap_id,
        Category.id_comp, ← homologySheafMap_comp, hr, cohomologySheafMap_id]
    exact mono_of_mono_fac h1
  exact mono_of_forall _ _ (hI ν g s τ a ha hB x' x κ fam t ht j m) fun k f => (kernelSubobject_eq_bot_of_mono _ (split f)).le

end TowerTransitionMono

theorem constructibleLimitFiniteLevel_of_inj_of_cover (hA : PrimeToEllCoveringRetraction₂ Λ l) (hI : TwInj Λ l) (hC : TwCov Λ l) : ConstructibleLimitFiniteLevel Λ l :=
  constructibleLimitFiniteLevel_of_cohomologySheaves Λ l (TowerTransitionMono.twMono_of Λ l hA hI) hC

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
open NearbyCycles.CanonicalArrowCartesianCriterion
noncomputable section
namespace NearbyCycles
namespace TowerClassInjectivity
variable {Λ : Type} [Field Λ]

theorem bdd₀ {G W S : SmallScheme₂} {g : G ⟶ W} {s : S ⟶ W} {B : D Λ G} (x : NearbyCyclesData g s B) (hB : Bdd B) : Bdd x.B₀ :=
  x.hχ.bdd (x.hφ.bdd hB)

theorem pt_zero {Ω : Type} [Field Ω] [IsAlgClosed Ω] {A B : Sh Λ (Sp Ω)} (p : A ⟶ B)
    (h : ∀ s : one Λ (Sp Ω) ⟶ A, s ≫ p = 0) : p = 0 := by
  have hΓ : (Γ' Λ (Sp Ω)).map p = 0 := by
    ext a
    let r : ModuleCat.of Λ Λ ⟶ (Γ' Λ (Sp Ω)).obj A :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton Λ ((Γ' Λ (Sp Ω)).obj A) a)
    have e := h (((cstAdj Λ (Sp Ω)).homEquiv _ _).symm r)
    have e2 : r ≫ (Γ' Λ (Sp Ω)).map p = 0 := by
      rw [← Equiv.apply_symm_apply ((cstAdj Λ (Sp Ω)).homEquiv _ _) r,
        ← Adjunction.homEquiv_naturality_right, e]
      simp [Adjunction.homEquiv_unit]
    have e3 := congrArg (fun q => q.hom (1 : Λ)) e2
    have h5 : r.hom 1 = a := by
      change LinearMap.toSpanSingleton Λ ((Γ' Λ (Sp Ω)).obj A) a 1 = a
      simp
    have e4 : ((Γ' Λ (Sp Ω)).map p).hom (r.hom 1) = 0 := e3
    rw [h5] at e4
    simpa using e4
  have := cst_counit_isIso_3a Λ A
  have hn := (cstAdj Λ (Sp Ω)).counit.naturality p
  simp only [Functor.comp_map, Functor.id_map, hΓ, Functor.map_zero, zero_comp] at hn
  exact (cancel_epi _).1 (hn.symm.trans comp_zero.symm)

theorem le_of_coker {C : Type*} [Category C] [Abelian C] {X : C} (P Q : Subobject X)
    (h : P.arrow ≫ cokernel.π Q.arrow = 0) : P ≤ Q := by
  let hk := Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel Q.arrow)
  exact Subobject.le_of_comm (hk.lift (KernelFork.ofι P.arrow h)) (hk.fac _ WalkingParallelPair.zero)

end TowerClassInjectivity

variable (Λ : Type) [Field Λ] (l : ℕ)

def GeometricPointCohomologyStalk : Prop := ∀ ⦃S : SmallScheme₂⦄ (y : GPt S), ∃ ψ : ∀ (K : D Λ S) (n : ℤ),
    EtaleHypercohomology ((derivedEtalePullback Λ y.x).obj K) n → (one Λ (Sp y.Ω) ⟶ (pb Λ y.x).obj (hs K n)),
  (∀ K n, Bdd K → Function.Bijective (ψ K n)) ∧ (∀ K n, ψ K n 0 = 0) ∧
  ∀ (K L : D Λ S) (κ : DerivedArrowOver (𝟙 S) 0 K L) (n : ℤ) (c : EtaleHypercohomology ((derivedEtalePullback Λ y.x).obj L) n),
    ψ K n ((auxTermNine Λ κ y.x).act c n) = ψ L n c ≫ (pb Λ y.x).map (hsm κ n)

def TowerStalkInjective : Prop := ∀ ⦃G' G W S : SmallScheme₂⦄ [IsQuasiCompactSeparated G] [IsQuasiCompactSeparated W] [IsQuasiCompactSeparated S] [IsNoetherian S] (ν : G' ⟶ G) (g : G ⟶ W)
  (s : S ⟶ W) (τ : Tow l ν) ⦃B' : D Λ G'⦄ ⦃B : D Λ G⦄ (a : DerivedArrowOver ν 0 B' B), a.IsCartesianOfDegree → Bdd B →
  ∀ (x' : NearbyCyclesData (ν ≫ g) s B') x κ, TwFam Λ l τ a x' x κ →
  ∀ (t : ∀ ⦃k j : τ.I⦄ (_ : k ⟶ j), DerivedArrowOver (𝟙 S) 0 (x k).B₀ (x j).B₀),
    (∀ ⦃k j : τ.I⦄ (f : k ⟶ j), IsCanonicalOverComp (x k) (x j)
      (DerivedArrowOver.tr B (τ.F.map f).left (τ.F.obj j).hom (τ.F.obj k).hom (Over.w (τ.F.map f))) (TowerTransitionMono.trP τ g f) (t f)) →
    ∀ (y : GPt S), y.Small → ∀ j (m : ℤ) (c : PullbackHypercohomologyAlong (x j).B₀ y.x m), (auxTermNine Λ (κ j) y.x).act c m = 0 →
      ∃ (k : τ.I) (f : k ⟶ j), (auxTermNine Λ (t f) y.x).act c m = 0

namespace TowerClassInjectivity

theorem twInj_of (hP : GeometricPointCohomologyStalk Λ) (hS : TowerStalkInjective Λ l) : TwInj Λ l := by
  intro G' G W S _ _ _ _ ν g s τ B' B a ha hB x' x κ fam t ht j m Q hQ
  have hBj : ∀ j, Bdd ((derivedEtalePullback Λ (τ.F.obj j).hom).obj B) := fun j => (DerivedArrowOver.cart_isCartesianOfDegree _ B).bdd hB
  have bx : ∀ j, Bdd (x j).B₀ := fun j => bdd₀ (x j) (hBj j)
  have bx' : Bdd x'.B₀ := bdd₀ x' (ha.bdd hB)
  apply le_of_coker
  apply sh_ext_small
  intro y hy
  rw [Functor.map_zero]
  apply pt_zero
  intro s0
  obtain ⟨ψ, hbij, h0, hnat⟩ := hP y
  obtain ⟨c, hc⟩ := (hbij _ m (bx j)).2 (s0 ≫ (pb Λ y.x).map (kernelSubobject (hsm (κ j) m)).arrow)
  have hk : (auxTermNine Λ (κ j) y.x).act c m = 0 := by
    apply (hbij _ m bx').1
    rw [hnat, h0, hc, Category.assoc, ← Functor.map_comp, kernelSubobject_arrow_comp, Functor.map_zero,
      comp_zero]
  obtain ⟨k, f, hf⟩ := hS ν g s τ a ha hB x' x κ fam t ht y hy j m c hk
  have hz : (s0 ≫ (pb Λ y.x).map (kernelSubobject (hsm (κ j) m)).arrow) ≫ (pb Λ y.x).map (hsm (t f) m) = 0 := by
    rw [← hc, ← hnat, hf, h0]
  have key : kernel.ι (hsm (t f) m) ≫ cokernel.π Q.arrow = 0 := by
    rw [← kernelSubobject_arrow', Category.assoc, ← Subobject.ofLE_arrow (hQ k f), Category.assoc,
      cokernel.condition, comp_zero, comp_zero]
  have hl := kernel.lift_ι ((pb Λ y.x).map (hsm (t f) m)) _ hz
  rw [← PreservesKernel.iso_inv_ι (pb Λ y.x) (hsm (t f) m), ← Category.assoc] at hl
  rw [Functor.map_comp, ← Category.assoc, ← hl, Category.assoc, ← Functor.map_comp, key, Functor.map_zero,
    comp_zero]

end TowerClassInjectivity

theorem twB_of_towerStalkInjective (hA : PrimeToEllCoveringRetraction₂ Λ l) (hP : GeometricPointCohomologyStalk Λ) (hS : TowerStalkInjective Λ l) (hC : TwCov Λ l) : ConstructibleLimitFiniteLevel Λ l :=
  constructibleLimitFiniteLevel_of_inj_of_cover Λ l hA (TowerClassInjectivity.twInj_of Λ l hP hS) hC

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
open NearbyCycles.CanonicalArrowCartesianCriterion
noncomputable section
namespace NearbyCycles
variable (Λ : Type) [Field Λ] (l : ℕ)

def TowerStalkColimit : Prop := ∀ ⦃G' G W S : SmallScheme₂⦄ [IsQuasiCompactSeparated G] [IsQuasiCompactSeparated W] [IsQuasiCompactSeparated S] [IsNoetherian S] (ν : G' ⟶ G) (g : G ⟶ W)
  (s : S ⟶ W) (τ : Tow l ν) ⦃B' : D Λ G'⦄ ⦃B : D Λ G⦄ (a : DerivedArrowOver ν 0 B' B), a.IsCartesianOfDegree → Bdd B →
  ∀ (x' : NearbyCyclesData (ν ≫ g) s B') x κ, TwFam Λ l τ a x' x κ →
  ∀ (t : ∀ ⦃k j : τ.I⦄ (_ : k ⟶ j), DerivedArrowOver (𝟙 S) 0 (x k).B₀ (x j).B₀),
    (∀ ⦃k j : τ.I⦄ (f : k ⟶ j), IsCanonicalOverComp (x k) (x j)
      (DerivedArrowOver.tr B (τ.F.map f).left (τ.F.obj j).hom (τ.F.obj k).hom (Over.w (τ.F.map f))) (TowerTransitionMono.trP τ g f) (t f)) →
    ∀ (y : GPt S) (m : ℤ),
      (∀ c : PullbackHypercohomologyAlong x'.B₀ y.x m, ∃ j, ∃ c' : PullbackHypercohomologyAlong (x j).B₀ y.x m, (auxTermNine Λ (κ j) y.x).act c' m = c) ∧
      ∀ j (c : PullbackHypercohomologyAlong (x j).B₀ y.x m), (auxTermNine Λ (κ j) y.x).act c m = 0 →
        ∃ k, ∃ f : k ⟶ j, (auxTermNine Λ (t f) y.x).act c m = 0

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
open NearbyCycles.CanonicalArrowCartesianCriterion
noncomputable section
namespace NearbyCycles
namespace ClassHomBijection
variable {Λ : Type} [Field Λ]
section
variable {X : SmallScheme₂}

def clsHom {M : D Λ X} {n : ℤ} (c : EtaleHypercohomology M n) : done Λ X ⟶ M⟦n⟧ :=
  (derivedPullbackIdIso Λ X).inv.app (done Λ X) ≫ (show (derivedEtalePullback Λ (𝟙 X)).obj (done Λ X) ⟶ M⟦n⟧ from c.hom)

theorem clsHom_bij (M : D Λ X) (n : ℤ) : Function.Bijective (clsHom : EtaleHypercohomology M n → _) :=
  ⟨fun a b h => (cancel_epi _).1 h, fun w => ⟨DerivedArrowOver.mk ((derivedPullbackIdIso Λ X).hom.app (done Λ X) ≫ w),
      by simp [clsHom, DerivedArrowOver.hom, DerivedArrowOver.mk]⟩⟩

theorem clsHom_zero (M : D Λ X) (n : ℤ) : clsHom (0 : EtaleHypercohomology M n) = 0 := by
  have : (show (derivedEtalePullback Λ (𝟙 X)).obj (done Λ X) ⟶ M⟦n⟧ from (0 : EtaleHypercohomology M n).hom) = 0 := rfl
  rw [clsHom, this]
  exact comp_zero

theorem clsHom_act {M N : D Λ X} (s : N ⟶ M) (n : ℤ) (c : EtaleHypercohomology N n) :
    clsHom ((DerivedArrowOver.ofD₀ s).act c n) = clsHom c ≫ s⟦n⟧' := by
  rw [DerivedArrowOver.act_id_map _ _ (zero_add n)]
  have e : (show (derivedEtalePullback Λ (𝟙 X)).obj (done Λ X) ⟶ M⟦n⟧ from ((DerivedArrowOver.ofD₀ s).comp c (𝟙 _) n).hom) =
      (show (derivedEtalePullback Λ (𝟙 X)).obj (done Λ X) ⟶ N⟦n⟧ from c.hom) ≫ s⟦n⟧' := by
    rw [DerivedArrowOver.ofD₀, DerivedArrowOver.ofD_comp_hom _ _ (zero_add n)]
    exact ShiftedHom.comp_mk₀ _ _ _ _
  rw [clsHom, e, clsHom, Category.assoc]

def shiftH (M : D Λ X) (n : ℤ) : (DerivedCategory.homologyFunctor (Sh Λ X) 0).obj (M⟦n⟧) ≅ hs M n :=
  ((DerivedCategory.homologyFunctor (Sh Λ X) 0).shiftIso n 0 n (add_zero n)).app M

theorem shiftH_nat {M N : D Λ X} (s : N ⟶ M) (n : ℤ) :
    (DerivedCategory.homologyFunctor (Sh Λ X) 0).map (s⟦n⟧') ≫ (shiftH M n).hom =
      (shiftH N n).hom ≫ (DerivedCategory.homologyFunctor (Sh Λ X) n).map s :=
  ((DerivedCategory.homologyFunctor (Sh Λ X) 0).shiftIso n 0 n (add_zero n)).hom.naturality s

def thetaB (M : D Λ X) (n : ℤ) (c : EtaleHypercohomology M n) : one Λ X ⟶ hs M n :=
  ProjectiveHomHomologyComparison.thetaA (one Λ X) (M⟦n⟧) (clsHom c) ≫ (shiftH M n).hom

theorem thetaB_zero (M : D Λ X) (n : ℤ) : thetaB M n 0 = 0 := by
  rw [thetaB, clsHom_zero, ProjectiveHomHomologyComparison.thetaA, Functor.map_zero, comp_zero]
  exact zero_comp

theorem thetaB_nat {M N : D Λ X} (s : N ⟶ M) (n : ℤ) (c : EtaleHypercohomology N n) :
    thetaB M n ((DerivedArrowOver.ofD₀ s).act c n) = thetaB N n c ≫ (DerivedCategory.homologyFunctor (Sh Λ X) n).map s := by
  rw [thetaB, thetaB, clsHom_act, ProjectiveHomHomologyComparison.thetaA_comp, Category.assoc, shiftH_nat, Category.assoc]
end

theorem thetaB_bij {Ω : Type} [Field Ω] [IsSepClosed Ω] (M : D Λ (Sp Ω)) (n : ℤ) :
    Function.Bijective (thetaB M n) := by
  have := one_projective_3a Λ (Ω := Ω)
  exact (ProjectiveHomHomologyComparison.bij_post_iso _).comp ((ProjectiveHomHomologyComparison.thetaA_bij _ _).comp (clsHom_bij M n))

end ClassHomBijection
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
open NearbyCycles.CanonicalArrowCartesianCriterion
noncomputable section
namespace NearbyCycles
namespace SheafPullbackDegreeZero
variable {Λ : Type} [Field Λ]

theorem apb_ofD_eq_ofD_map {X T : SmallScheme₂} {K L : D Λ X} (t : L ⟶ K) (a : T ⟶ X) :
    auxTermNine Λ (DerivedArrowOver.ofD₀ t) a = DerivedArrowOver.ofD₀ ((derivedEtalePullback Λ a).map t) := by
  have key : (DerivedArrowOver.ofD₀ ((derivedEtalePullback Λ a).map t)).comp (DerivedArrowOver.cartesianArrow a L) a 0 = (DerivedArrowOver.cartesianArrow a K).comp (DerivedArrowOver.ofD₀ t) a 0 := by
    apply DerivedArrowOver.derivedArrowOver_ext
    unfold DerivedArrowOver.ofD₀
    rw [DerivedArrowOver.ofD_comp_hom _ _ (zero_add 0), DerivedArrowOver.comp_ofD_hom _ _ (add_zero 0)]
    simp [DerivedArrowOver.cartesianArrow, DerivedArrowOver.hom, DerivedArrowOver.mk, ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp_mk₀]
  have spec := Classical.epsilon_spec
    (p := fun β : DerivedArrowOver (𝟙 T) 0 ((derivedEtalePullback Λ a).obj K) ((derivedEtalePullback Λ a).obj L) =>
      β.comp (DerivedArrowOver.cartesianArrow a L) a 0 = (DerivedArrowOver.cartesianArrow a K).comp (DerivedArrowOver.ofD₀ t) a 0) ⟨_, key⟩
  exact ((DerivedArrowOver.cart_isCartesianOfDegree a L).bij (𝟙 T) a (by simp) 0 0 (by simp) _).1 (spec.trans key.symm)

end SheafPullbackDegreeZero

theorem geometricPointCohomologyStalk_holds (Λ : Type) [Field Λ] : GeometricPointCohomologyStalk Λ := by
  intro S y
  refine ⟨fun K n c => ClassHomBijection.thetaB ((derivedEtalePullback Λ y.x).obj K) n c ≫ ((ProjectiveHomHomologyComparison.hIso (pb Λ y.x) n).app K).hom,
    ?_, ?_, ?_⟩
  · intro K n _
    exact (ProjectiveHomHomologyComparison.bij_post_iso _).comp (ClassHomBijection.thetaB_bij _ n)
  · intro K n
    dsimp only
    rw [ClassHomBijection.thetaB_zero]
    exact zero_comp
  · intro K L κ n c
    obtain ⟨t, rfl⟩ := (DerivedArrowOver.ofD₀_bij K L).2 κ
    dsimp only
    rw [SheafPullbackDegreeZero.apb_ofD_eq_ofD_map, ClassHomBijection.thetaB_nat, homologySheafMap_ofDerivedHom, Category.assoc, Category.assoc]
    congr 1
    exact (ProjectiveHomHomologyComparison.hIso (pb Λ y.x) n).hom.naturality t

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
open NearbyCycles.CanonicalArrowCartesianCriterion
noncomputable section
namespace NearbyCycles
namespace TowerStalkInjectivity
variable {Λ : Type} [Field Λ] {l : ℕ}

theorem towerStalkInjective_of_towerStalkColimit (h : TowerStalkColimit Λ l) : TowerStalkInjective Λ l := by
  intro G' G W S _ _ _ _ ν g s τ B' B a ha hB x' x κ fam t ht y _ j m c hc
  exact (h ν g s τ a ha hB x' x κ fam t ht y m).2 j c hc

end TowerStalkInjectivity

variable (Λ : Type) [Field Λ] (l : ℕ)

theorem twCov_of (hS : TowerStalkColimit Λ l) : TwCov Λ l := by
  intro G' G W S _ _ _ _ ν g s τ B' B a ha hB x' x κ fam m Q hQ
  have bx' : Bdd x'.B₀ := TowerClassInjectivity.bdd₀ x' (ha.bdd hB)
  have et : ∀ ⦃k j : τ.I⦄ (f : k ⟶ j), ∃ t, IsCanonicalOverComp (x k) (x j)
      (DerivedArrowOver.tr B (τ.F.map f).left (τ.F.obj j).hom (τ.F.obj k).hom (Over.w (τ.F.map f))) (TowerTransitionMono.trP τ g f) t :=
    fun k j f => exists_can _ _ _ _
  choose t ht using et
  have hp : cokernel.π Q.arrow = 0 := by
    apply sh_ext_small
    intro y _
    rw [Functor.map_zero]
    apply TowerClassInjectivity.pt_zero
    intro s0
    obtain ⟨ψ, hbij, _, hnat⟩ := geometricPointCohomologyStalk_holds Λ y
    obtain ⟨c, rfl⟩ := (hbij _ m bx').2 s0
    obtain ⟨j, c', rfl⟩ := (hS ν g s τ a ha hB x' x κ fam t ht y m).1 c
    have hz : hsm (κ j) m ≫ cokernel.π Q.arrow = 0 := by
      rw [← imageSubobject_arrow_comp (hsm (κ j) m), Category.assoc, ← Subobject.ofLE_arrow (hQ j),
        Category.assoc, cokernel.condition, comp_zero, comp_zero]
    rw [hnat, Category.assoc, ← Functor.map_comp, hz, Functor.map_zero, comp_zero]
  rw [eq_top_iff]
  apply TowerClassInjectivity.le_of_coker
  rw [hp, comp_zero]

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
variable (Λ : Type) [Field Λ] (l : ℕ)

theorem constructibleLimitFiniteLevel_of_stalk (hS : TowerStalkColimit Λ l) [Coef Λ l 1] : ConstructibleLimitFiniteLevel Λ l :=
  twB_of_towerStalkInjective Λ l (primeToEllCoveringRetraction Λ l) (geometricPointCohomologyStalk_holds Λ) (TowerStalkInjectivity.towerStalkInjective_of_towerStalkColimit hS) (twCov_of Λ l hS)

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
namespace StalkComparisonNaturality
variable {Λ : Type} [Field Λ]

theorem th_ex {G W S T R : SmallScheme₂} {p : G ⟶ W} {s : S ⟶ W} {K : D Λ G} (x : NearbyCyclesData p s K) (y : T ⟶ S) (e : T ⟶ R)
    (r : R ⟶ W) (he : e ≫ r = y ≫ s) : ∃ θ : DerivedArrowOver e 0 ((derivedEtalePullback Λ y).obj x.B₀) ((derivedEtalePullback Λ r).obj x.B₁),
      θ.ce ≫ (DerivedArrowOver.cartesianArrow r x.B₁).ce = (DerivedArrowOver.cartesianArrow y x.B₀).ce ≫ x.χ.ce ∧ θ.IsCartesianOfDegree := by
  obtain ⟨θ, hθ⟩ := (DerivedArrowOver.cart_isCartesianOfDegree r x.B₁).ex e 0 ((DerivedArrowOver.cartesianArrow y x.B₀).comp x.χ (y ≫ s) 0) he
  rw [DerivedArrowOver.comp_ce] at hθ
  have hc : ((DerivedArrowOver.cartesianArrow y x.B₀).comp x.χ (y ≫ s) 0).IsCartesianOfDegree := (DerivedArrowOver.cart_isCartesianOfDegree y x.B₀).comp x.hχ _ _
  exact ⟨θ, hθ, DerivedArrowOver.IsCartesianOfDegree.isCartesianOfDegree_of_ce_comp hc (DerivedArrowOver.cart_isCartesianOfDegree r x.B₁) (hθ.trans (DerivedArrowOver.comp_ce _ _ _ _).symm)⟩

theorem th_nat {G₁ G₂ W S T R : SmallScheme₂} {p₁ : G₁ ⟶ W} {p₂ : G₂ ⟶ W} {s : S ⟶ W} {K₁ : D Λ G₁} {K₂ : D Λ G₂}
    {x₁ : NearbyCyclesData p₁ s K₁} {x₂ : NearbyCyclesData p₂ s K₂} {y : T ⟶ S} {e : T ⟶ R} {r : R ⟶ W}
    {θ₁ : DerivedArrowOver e 0 ((derivedEtalePullback Λ y).obj x₁.B₀) ((derivedEtalePullback Λ r).obj x₁.B₁)} {θ₂ : DerivedArrowOver e 0 ((derivedEtalePullback Λ y).obj x₂.B₀) ((derivedEtalePullback Λ r).obj x₂.B₁)}
    (hθ₁ : θ₁.ce ≫ (DerivedArrowOver.cartesianArrow r x₁.B₁).ce = (DerivedArrowOver.cartesianArrow y x₁.B₀).ce ≫ x₁.χ.ce)
    (hθ₂ : θ₂.ce ≫ (DerivedArrowOver.cartesianArrow r x₂.B₁).ce = (DerivedArrowOver.cartesianArrow y x₂.B₀).ce ≫ x₂.χ.ce)
    {κ : DerivedArrowOver (𝟙 S) 0 x₂.B₀ x₁.B₀} {κ₁ : DerivedArrowOver (𝟙 W) 0 x₂.B₁ x₁.B₁} (hκ : κ.ce ≫ x₁.χ.ce = x₂.χ.ce ≫ κ₁.ce)
    (m : ℤ) (c : EtaleHypercohomology ((derivedEtalePullback Λ r).obj x₁.B₁) m) :
    (auxTermNine Λ κ y).act (θ₁.act c m) m = θ₂.act ((auxTermNine Λ κ₁ r).act c m) m := by
  rw [DerivedArrowOver.act_act _ _ _ (Category.id_comp e) (zero_add m) (zero_add m) (add_zero 0),
    DerivedArrowOver.act_act _ _ _ (Category.comp_id e) (zero_add m) (zero_add m) (add_zero 0)]
  congr 1
  apply (DerivedArrowOver.cart_isCartesianOfDegree r x₁.B₁).cancel
  have a1 := congrArg DerivedArrowOver.ce (AbelianDirectSystem.apb_comp_cart₂ κ y)
  have a2 := congrArg DerivedArrowOver.ce (AbelianDirectSystem.apb_comp_cart₂ κ₁ r)
  simp only [DerivedArrowOver.comp_ce] at a1 a2 ⊢
  calc (((auxTermNine Λ κ y).ce ≫ θ₁.ce) ≫ (DerivedArrowOver.cartesianArrow r x₁.B₁).ce)
      = ((auxTermNine Λ κ y).ce ≫ (DerivedArrowOver.cartesianArrow y x₁.B₀).ce) ≫ x₁.χ.ce := by rw [Category.assoc, hθ₁, Category.assoc]
    _ = (DerivedArrowOver.cartesianArrow y x₂.B₀).ce ≫ x₂.χ.ce ≫ κ₁.ce := by rw [a1, Category.assoc, hκ]
    _ = (θ₂.ce ≫ (auxTermNine Λ κ₁ r).ce) ≫ (DerivedArrowOver.cartesianArrow r x₁.B₁).ce := by
        rw [Category.assoc, a2, ← Category.assoc θ₂.ce, hθ₂, Category.assoc]

theorem lm_ex {G W S P R : SmallScheme₂} [IsQuasiCompactSeparated G] [IsQuasiCompactSeparated W] {p : G ⟶ W} {s : S ⟶ W} {K : D Λ G} (x : NearbyCyclesData p s K) (hK : Bdd K)
    {pr₂ : P ⟶ G} {pr₁ : P ⟶ R} {r : R ⟶ W} (sq : IsPullback pr₂ pr₁ p r) (hr : IsProEt r) {KP : D Λ P}
    (ψ : DerivedArrowOver pr₂ 0 KP K) (hψ : ψ.IsCartesianOfDegree) : ∃ lm : DerivedArrowOver pr₁ 0 KP ((derivedEtalePullback Λ r).obj x.B₁),
      lm.ce ≫ (DerivedArrowOver.cartesianArrow r x.B₁).ce = ψ.ce ≫ x.φ.ce ∧ lm.IsPush := by
  obtain ⟨lm, hbc⟩ := exists_isBC sq x.φ ψ (DerivedArrowOver.cartesianArrow r x.B₁) hψ (DerivedArrowOver.cart_isCartesianOfDegree r x.B₁)
  refine ⟨lm, ?_, bcAlong_of_isProEt p r hr lm x.φ ψ _ hbc hK x.hφ⟩
  have := congrArg DerivedArrowOver.ce hbc.w
  simpa only [DerivedArrowOver.comp_ce] using this

theorem lm_nat {G₁ G₂ W S P₁ P₂ R : SmallScheme₂} {p₁ : G₁ ⟶ W} {p₂ : G₂ ⟶ W} {s : S ⟶ W} {K₁ : D Λ G₁} {K₂ : D Λ G₂}
    {x₁ : NearbyCyclesData p₁ s K₁} {x₂ : NearbyCyclesData p₂ s K₂} {r : R ⟶ W} {pr₁ : P₁ ⟶ R} {pr₂ : P₂ ⟶ R} {g₁ : P₁ ⟶ G₁} {g₂ : P₂ ⟶ G₂}
    {KP₁ : D Λ P₁} {KP₂ : D Λ P₂} {ψ₁ : DerivedArrowOver g₁ 0 KP₁ K₁} {ψ₂ : DerivedArrowOver g₂ 0 KP₂ K₂}
    {lm₁ : DerivedArrowOver pr₁ 0 KP₁ ((derivedEtalePullback Λ r).obj x₁.B₁)} {lm₂ : DerivedArrowOver pr₂ 0 KP₂ ((derivedEtalePullback Λ r).obj x₂.B₁)}
    (hl₁ : lm₁.ce ≫ (DerivedArrowOver.cartesianArrow r x₁.B₁).ce = ψ₁.ce ≫ x₁.φ.ce) (hl₂ : lm₂.ce ≫ (DerivedArrowOver.cartesianArrow r x₂.B₁).ce = ψ₂.ce ≫ x₂.φ.ce)
    {u : G₂ ⟶ G₁} {β : DerivedArrowOver u 0 K₂ K₁} {κ₁ : DerivedArrowOver (𝟙 W) 0 x₂.B₁ x₁.B₁} (h1 : x₂.φ.ce ≫ κ₁.ce = β.ce ≫ x₁.φ.ce)
    {c' : P₂ ⟶ P₁} (hc' : c' ≫ pr₁ = pr₂) {βP : DerivedArrowOver c' 0 KP₂ KP₁} (h2 : ψ₂.ce ≫ β.ce = βP.ce ≫ ψ₁.ce)
    (m : ℤ) (c : EtaleHypercohomology ((derivedEtalePullback Λ r).obj x₁.B₁) m) :
    lm₂.act ((auxTermNine Λ κ₁ r).act c m) m = βP.act (lm₁.act c m) m := by
  rw [DerivedArrowOver.act_act _ _ _ (Category.comp_id pr₂) (zero_add m) (zero_add m) (add_zero 0),
    DerivedArrowOver.act_act _ _ _ hc' (zero_add m) (zero_add m) (add_zero 0)]
  congr 1
  apply (DerivedArrowOver.cart_isCartesianOfDegree r x₁.B₁).cancel
  have a2 := congrArg DerivedArrowOver.ce (AbelianDirectSystem.apb_comp_cart₂ κ₁ r)
  simp only [DerivedArrowOver.comp_ce] at a2 ⊢
  calc ((lm₂.ce ≫ (auxTermNine Λ κ₁ r).ce) ≫ (DerivedArrowOver.cartesianArrow r x₁.B₁).ce)
      = (lm₂.ce ≫ (DerivedArrowOver.cartesianArrow r x₂.B₁).ce) ≫ κ₁.ce := by rw [Category.assoc, a2, Category.assoc]
    _ = (ψ₂.ce ≫ β.ce) ≫ x₁.φ.ce := by rw [hl₂, Category.assoc, h1, Category.assoc]
    _ = (βP.ce ≫ lm₁.ce) ≫ (DerivedArrowOver.cartesianArrow r x₁.B₁).ce := by rw [h2, Category.assoc, Category.assoc, hl₁]


theorem ce_comp_eq_of_comp_eq {W X₁ X₂ Y : SmallScheme₂} {e₁ : W ⟶ X₁} {f₁ : X₁ ⟶ Y} {e₂ : W ⟶ X₂} {f₂ : X₂ ⟶ Y} {J : D Λ W}
    {K₁ : D Λ X₁} {K₂ : D Λ X₂} {L : D Λ Y} {φ₁ : DerivedArrowOver e₁ 0 J K₁} {ψ₁ : DerivedArrowOver f₁ 0 K₁ L} {φ₂ : DerivedArrowOver e₂ 0 J K₂}
    {ψ₂ : DerivedArrowOver f₂ 0 K₂ L} {M : W ⟶ Y} {h₁ : e₁ ≫ f₁ = M} {h₂ : e₂ ≫ f₂ = M} {k₁ : (0 : ℤ) + 0 = 0} {k₂ : (0 : ℤ) + 0 = 0}
    (H : φ₁.comp ψ₁ M 0 h₁ k₁ = φ₂.comp ψ₂ M 0 h₂ k₂) : φ₁.ce ≫ ψ₁.ce = φ₂.ce ≫ ψ₂.ce := by
  have := congrArg DerivedArrowOver.ce H
  simpa only [DerivedArrowOver.comp_ce] using this

theorem cancel2 {W X₁ X₂ Y Z : SmallScheme₂} {e₁ : W ⟶ X₁} {f₁ : X₁ ⟶ Y} {e₂ : W ⟶ X₂} {f₂ : X₂ ⟶ Y} {q : Y ⟶ Z}
    {J : D Λ W} {K₁ : D Λ X₁} {K₂ : D Λ X₂} {K : D Λ Y} {L : D Λ Z} (α₁ : DerivedArrowOver e₁ 0 J K₁) (β₁ : DerivedArrowOver f₁ 0 K₁ K)
    (α₂ : DerivedArrowOver e₂ 0 J K₂) (β₂ : DerivedArrowOver f₂ 0 K₂ K) (hm : e₁ ≫ f₁ = e₂ ≫ f₂) {φ : DerivedArrowOver q 0 K L} (hφ : φ.IsCartesianOfDegree)
    (h : α₁.ce ≫ β₁.ce ≫ φ.ce = α₂.ce ≫ β₂.ce ≫ φ.ce) : α₁.ce ≫ β₁.ce = α₂.ce ≫ β₂.ce := by
  have E := hφ.cancel (α := α₁.comp β₁ (e₂ ≫ f₂) 0 hm) (α' := α₂.comp β₂ (e₂ ≫ f₂) 0 rfl)
    (by simp only [DerivedArrowOver.comp_ce, Category.assoc]; exact h)
  exact ce_comp_eq_of_comp_eq E

end StalkComparisonNaturality
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace NearbyCycles
namespace TowerLimitCohomology
variable {l : ℕ}

abbrev dg {G' G : SmallScheme₂} {ν : G' ⟶ G} (τ : Tow l ν) : τ.I ⥤ SmallScheme₂ := τ.F ⋙ Over.forget G

theorem isAffineHom_dg_map {G' G : SmallScheme₂} {ν : G' ⟶ G} (τ : Tow l ν) {i j : τ.I} (a : i ⟶ j) : IsAffineHom ((dg τ).map a) := by
  haveI := (τ.et' a).1
  exact (inferInstance : IsAffineHom (τ.F.map a).left)

theorem obj_aff {G' G : SmallScheme₂} {ν : G' ⟶ G} (τ : Tow l ν) (k : τ.I) : IsAffineHom (τ.F.obj k).hom := by
  haveI := (τ.et k).1
  infer_instance

abbrev dgc {G' G : SmallScheme₂} {ν : G' ⟶ G} (τ : Tow l ν) : Cone (dg τ) := (Over.forget G).mapCone (Cone.mk _ τ.π)

def towerConeIsLimit {G' G : SmallScheme₂} {ν : G' ⟶ G} (τ : Tow l ν) : IsLimit (dgc τ) :=
  isLimitOfPreserves (Over.forget G) τ.lim.some

theorem quasiSeparated_tower_obj {G' G : SmallScheme₂} [IsQuasiCompactSeparated G] {ν : G' ⟶ G} (τ : Tow l ν) (k : τ.I) : IsQuasiCompactSeparated (τ.F.obj k).left :=
  over_isQuasiCompactSeparated_left _ (obj_aff τ k)

theorem aff_top {G' G : SmallScheme₂} {ν : G' ⟶ G} (τ : Tow l ν) : IsAffineHom ν := by
  obtain ⟨i⟩ := IsCofiltered.nonempty (C := τ.I)
  haveI : ∀ {i j : τ.I} (a : i ⟶ j), IsAffineHom ((dg τ).map a) := fun a => isAffineHom_dg_map τ a
  have h1 : IsAffineHom ((dgc τ).π.app i) := isAffineHom_π_app (dg τ) (dgc τ) (towerConeIsLimit τ) i
  have h2 := obj_aff τ i
  have e : (dgc τ).π.app i ≫ (τ.F.obj i).hom = ν := Over.w (τ.π.app i)
  rw [← e]
  exact MorphismProperty.comp_mem (W := @IsAffineHom) _ _ h1 h2

theorem quasiSeparated_tower_top {G' G : SmallScheme₂} [IsQuasiCompactSeparated G] {ν : G' ⟶ G} (τ : Tow l ν) : IsQuasiCompactSeparated G' := by
  have := aff_top τ
  exact isQuasiCompactSeparated_of_isAffineHom ν

theorem quasiSeparated_pullback {X Z : SmallScheme₂} [IsQuasiCompactSeparated X] [Z.IsSeparated] {A : Type} [CommRing A] (f : X ⟶ Z) (r : Sp A ⟶ Z) :
    IsQuasiCompactSeparated (pullback r f) := by
  have : IsAffineHom r := IsAffineHom.of_comp r (terminal.from Z)
  have : IsAffineHom (pullback.snd r f) := MorphismProperty.pullback_snd r f inferInstance
  exact isQuasiCompactSeparated_of_isAffineHom (pullback.snd r f)


section bc
variable {G' G : SmallScheme₂} {ν : G' ⟶ G} (τ : Tow l ν) {l₀ : τ.I} {Y : SmallScheme₂} (v : Y ⟶ (τ.F.obj l₀).left)

def sN : baseChangeDiagram (dg τ) v ⟶ (Functor.const (Over l₀)).obj Y where
  app j := pullback.snd ((dg τ).map j.hom) v
  naturality j k a := (pullback.lift_snd _ _ _).trans (Category.comp_id _).symm

theorem baseChangeCone_app_comp (j : Over l₀) : (baseChangeCone (dg τ) (dgc τ) v).π.app j ≫ (sN τ v).app j = pullback.snd ((dgc τ).π.app l₀) v :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

theorem sq_k {W R : SmallScheme₂} {g : G ⟶ W} {r : R ⟶ W} {pY : Y ⟶ R} (hY : IsPullback v pY ((τ.F.obj l₀).hom ≫ g) r)
    (k : Over l₀) : IsPullback (baseChangeDiagramFst (dg τ) v k) (baseChangeDiagramSnd (dg τ) v k ≫ pY) ((τ.F.obj k.left).hom ≫ g) r := by
  have h1 : IsPullback (baseChangeDiagramFst (dg τ) v k) (baseChangeDiagramSnd (dg τ) v k) ((dg τ).map k.hom) v := IsPullback.of_hasPullback _ _
  have := h1.paste_vert hY
  have e : (dg τ).map k.hom ≫ (τ.F.obj l₀).hom ≫ g = (τ.F.obj k.left).hom ≫ g :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (Over.w (τ.F.map k.hom)))
  convert this using 1
  exact e.symm

theorem sq_top {W R : SmallScheme₂} {g : G ⟶ W} {r : R ⟶ W} {pY : Y ⟶ R} (hY : IsPullback v pY ((τ.F.obj l₀).hom ≫ g) r) :
    IsPullback (pullback.fst ((dgc τ).π.app l₀) v) (pullback.snd ((dgc τ).π.app l₀) v ≫ pY) (ν ≫ g) r := by
  have h1 : IsPullback (pullback.fst ((dgc τ).π.app l₀) v) (pullback.snd ((dgc τ).π.app l₀) v)
    ((dgc τ).π.app l₀) v := IsPullback.of_hasPullback _ _
  have := h1.paste_vert hY
  have e : (dgc τ).π.app l₀ ≫ (τ.F.obj l₀).hom ≫ g = ν ≫ g :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (TowerProjectionNaturality.wj τ l₀))
  convert this using 1
  exact e.symm

variable {Λ : Type} [CommRing Λ] [IsQuasiCompactSeparated Y] (K : D Λ Y) (hK : Bdd K) (m : ℤ)
include hK

theorem exists_res_eq_of_limit (d : PullbackHypercohomologyAlong K (pullback.snd ((dgc τ).π.app l₀) v) m) : ∃ (k : Over l₀) (dk : PullbackHypercohomologyAlong K (baseChangeDiagramSnd (dg τ) v k) m),
    dk.res ((baseChangeCone (dg τ) (dgc τ) v).π.app k) _ (baseChangeCone_app_comp τ v k) = d := by
  haveI : ∀ {i j : τ.I} (a : i ⟶ j), IsAffineHom ((dg τ).map a) := fun a => isAffineHom_dg_map τ a
  have : Nonempty (Over l₀) := ⟨Over.mk (𝟙 l₀)⟩
  have hH := Over.isLimitLiftCone (baseChangeDiagram (dg τ) v) (sN τ v) (baseChangeCone (dg τ) (dgc τ) v) _ (baseChangeCone_app_comp τ v)
    (baseChangeConeIsLimit (dg τ) (dgc τ) (towerConeIsLimit τ) v)
  haveI : ∀ j, IsQuasiCompactSeparated ((Over.lift (baseChangeDiagram (dg τ) v) (sN τ v)).obj j).left := fun j => qsBaseChangeDiagramObj (dg τ) v j
  haveI : ∀ {j k} (a : j ⟶ k), IsAffineHom ((Over.lift (baseChangeDiagram (dg τ) v) (sN τ v)).map a).left :=
    fun a => baseChangeDiagram_aff (dg τ) v a
  obtain ⟨k, dk, h⟩ := lim_surj _ _ hH K hK m d
  exact ⟨k, dk, h⟩

theorem exists_res_eq_zero_of_limit (i : Over l₀) (d : PullbackHypercohomologyAlong K (baseChangeDiagramSnd (dg τ) v i) m)
    (h : d.res ((baseChangeCone (dg τ) (dgc τ) v).π.app i) _ (baseChangeCone_app_comp τ v i) = 0) :
    ∃ (k : Over l₀) (b : k ⟶ i), d.res ((baseChangeDiagram (dg τ) v).map b) (baseChangeDiagramSnd (dg τ) v k) (baseChangeDiagram_map_snd _ _ b) = 0 := by
  haveI : ∀ {i j : τ.I} (a : i ⟶ j), IsAffineHom ((dg τ).map a) := fun a => isAffineHom_dg_map τ a
  have : Nonempty (Over l₀) := ⟨Over.mk (𝟙 l₀)⟩
  have hH := Over.isLimitLiftCone (baseChangeDiagram (dg τ) v) (sN τ v) (baseChangeCone (dg τ) (dgc τ) v) _ (baseChangeCone_app_comp τ v)
    (baseChangeConeIsLimit (dg τ) (dgc τ) (towerConeIsLimit τ) v)
  haveI : ∀ j, IsQuasiCompactSeparated ((Over.lift (baseChangeDiagram (dg τ) v) (sN τ v)).obj j).left := fun j => qsBaseChangeDiagramObj (dg τ) v j
  haveI : ∀ {j k} (a : j ⟶ k), IsAffineHom ((Over.lift (baseChangeDiagram (dg τ) v) (sN τ v)).map a).left :=
    fun a => baseChangeDiagram_aff (dg τ) v a
  obtain ⟨k, b, hb⟩ := lim_inj _ _ hH K hK m i d h
  exact ⟨k, b, hb⟩

end bc

end TowerLimitCohomology
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
open NearbyCycles.CanonicalArrowCartesianCriterion NearbyCycles.StalkComparisonNaturality NearbyCycles.TowerLimitCohomology
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace NearbyCycles
namespace TowerStalkColimitProof
variable {Λ : Type} [Field Λ] {l : ℕ}

theorem hom_act_zero {X Y : SmallScheme₂} {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f 0 K L) (m : ℤ) :
    φ.act (0 : EtaleHypercohomology L m) m = 0 :=
  (φ.actLinearMap m m (zero_add m)).map_zero

theorem hmap {G' G : SmallScheme₂} {ν : G' ⟶ G} (τ : Tow l ν) {l₀ : τ.I} {Y : SmallScheme₂} (v : Y ⟶ (τ.F.obj l₀).left)
    (k : Over l₀) : baseChangeDiagramFst (dg τ) v k ≫ (τ.F.obj k.left).hom = baseChangeDiagramSnd (dg τ) v k ≫ v ≫ (τ.F.obj l₀).hom :=
  calc baseChangeDiagramFst (dg τ) v k ≫ (τ.F.obj k.left).hom = baseChangeDiagramFst (dg τ) v k ≫ ((dg τ).map k.hom ≫ (τ.F.obj l₀).hom) :=
        congrArg _ (Over.w (τ.F.map k.hom)).symm
    _ = (baseChangeDiagramFst (dg τ) v k ≫ (dg τ).map k.hom) ≫ (τ.F.obj l₀).hom := (Category.assoc _ _ _).symm
    _ = (baseChangeDiagramSnd (dg τ) v k ≫ v) ≫ (τ.F.obj l₀).hom := congrArg (· ≫ _) (baseChangeDiagram_condition (dg τ) v k)
    _ = baseChangeDiagramSnd (dg τ) v k ≫ v ≫ (τ.F.obj l₀).hom := Category.assoc _ _ _

theorem pullback_fst_comp_tower {G' G : SmallScheme₂} {ν : G' ⟶ G} (τ : Tow l ν) {l₀ : τ.I} {Y : SmallScheme₂} (v : Y ⟶ (τ.F.obj l₀).left) :
    pullback.fst ((dgc τ).π.app l₀) v ≫ ν = pullback.snd ((dgc τ).π.app l₀) v ≫ v ≫ (τ.F.obj l₀).hom :=
  calc pullback.fst ((dgc τ).π.app l₀) v ≫ ν
        = pullback.fst ((dgc τ).π.app l₀) v ≫ ((dgc τ).π.app l₀ ≫ (τ.F.obj l₀).hom) :=
        congrArg _ (TowerProjectionNaturality.wj τ l₀).symm
    _ = (pullback.fst ((dgc τ).π.app l₀) v ≫ (dgc τ).π.app l₀) ≫ (τ.F.obj l₀).hom := (Category.assoc _ _ _).symm
    _ = (pullback.snd ((dgc τ).π.app l₀) v ≫ v) ≫ (τ.F.obj l₀).hom := congrArg (· ≫ _) pullback.condition
    _ = pullback.snd ((dgc τ).π.app l₀) v ≫ v ≫ (τ.F.obj l₀).hom := Category.assoc _ _ _


theorem main {G' G W S : SmallScheme₂} [IsQuasiCompactSeparated G] [IsQuasiCompactSeparated W] (ν : G' ⟶ G) (g : G ⟶ W) (s : S ⟶ W) (τ : Tow l ν)
    {B' : D Λ G'} {B : D Λ G} (a : DerivedArrowOver ν 0 B' B) (ha : a.IsCartesianOfDegree) (hB : Bdd B) (x' : NearbyCyclesData (ν ≫ g) s B')
    (x : ∀ j, NearbyCyclesData ((τ.F.obj j).hom ≫ g) s ((derivedEtalePullback Λ (τ.F.obj j).hom).obj B)) (κ : ∀ j, DerivedArrowOver (𝟙 S) 0 x'.B₀ (x j).B₀)
    (fam : TwFam Λ l τ a x' x κ) (t : ∀ ⦃k j : τ.I⦄ (_ : k ⟶ j), DerivedArrowOver (𝟙 S) 0 (x k).B₀ (x j).B₀)
    (ht : ∀ ⦃k j : τ.I⦄ (f : k ⟶ j), IsCanonicalOverComp (x k) (x j)
      (DerivedArrowOver.tr B (τ.F.map f).left (τ.F.obj j).hom (τ.F.obj k).hom (Over.w (τ.F.map f))) (TowerTransitionMono.trP τ g f) (t f))
    (y : GPt S) (m : ℤ) (l₀ : τ.I) :
    (∀ c : PullbackHypercohomologyAlong x'.B₀ y.x m, ∃ j, ∃ c' : PullbackHypercohomologyAlong (x j).B₀ y.x m, (auxTermNine Λ (κ j) y.x).act c' m = c) ∧
    ∀ c : PullbackHypercohomologyAlong (x l₀).B₀ y.x m, (auxTermNine Λ (κ l₀) y.x).act c m = 0 →
      ∃ k, ∃ f : k ⟶ l₀, (auxTermNine Λ (t f) y.x).act c m = 0 := by
  obtain ⟨A, _, _, r, ρ, hr, he, -⟩ := exists_strLoc' ({ Ω := y.Ω, x := y.x ≫ s } : GPt W)
  have hz : AcycMap Λ (specMapOfRingHom₂ (ρ.comp (residue A))) := acycMap_sh A ρ
  have qk : ∀ k, IsQuasiCompactSeparated (τ.F.obj k).left := quasiSeparated_tower_obj τ
  have : IsQuasiCompactSeparated G' := quasiSeparated_tower_top τ
  have : IsQuasiCompactSeparated (pullback r ((τ.F.obj l₀).hom ≫ g)) := quasiSeparated_pullback _ r
  have hY : IsPullback (pullback.snd r ((τ.F.obj l₀).hom ≫ g)) (pullback.fst r ((τ.F.obj l₀).hom ≫ g))
      ((τ.F.obj l₀).hom ≫ g) r := (IsPullback.of_hasPullback r _).flip
  set v := pullback.snd r ((τ.F.obj l₀).hom ≫ g) with hv
  set pY := pullback.fst r ((τ.F.obj l₀).hom ≫ g) with hpY
  set KY := (derivedEtalePullback Λ (v ≫ (τ.F.obj l₀).hom)).obj B with hKY'
  have hKY : Bdd KY := (DerivedArrowOver.cart_isCartesianOfDegree _ B).bdd hB
  have hBj : ∀ j, Bdd ((derivedEtalePullback Λ (τ.F.obj j).hom).obj B) := fun j => (DerivedArrowOver.cart_isCartesianOfDegree _ B).bdd hB
  have psi : ∀ k : Over l₀, ∃ ψ : DerivedArrowOver (baseChangeDiagramFst (dg τ) v k) 0 ((derivedEtalePullback Λ (baseChangeDiagramSnd (dg τ) v k)).obj KY)
      ((derivedEtalePullback Λ (τ.F.obj k.left).hom).obj B), ψ.ce ≫ (DerivedArrowOver.cartesianArrow (τ.F.obj k.left).hom B).ce =
        ((DerivedArrowOver.cartesianArrow (baseChangeDiagramSnd (dg τ) v k) KY).comp (DerivedArrowOver.cartesianArrow (v ≫ (τ.F.obj l₀).hom) B)
          (baseChangeDiagramSnd (dg τ) v k ≫ v ≫ (τ.F.obj l₀).hom) 0).ce := fun k =>
    (DerivedArrowOver.cart_isCartesianOfDegree (τ.F.obj k.left).hom B).ex _ 0 _ (hmap τ v k)
  choose ψ hψ using psi
  have hψc : ∀ k, (ψ k).IsCartesianOfDegree := fun k => DerivedArrowOver.IsCartesianOfDegree.isCartesianOfDegree_of_ce_comp
    ((DerivedArrowOver.cart_isCartesianOfDegree _ KY).comp (DerivedArrowOver.cart_isCartesianOfDegree _ B) _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ B) (hψ k)
  obtain ⟨ψ', hψ'⟩ := ha.ex (pullback.fst ((dgc τ).π.app l₀) v) 0
    ((DerivedArrowOver.cartesianArrow (pullback.snd ((dgc τ).π.app l₀) v) KY).comp (DerivedArrowOver.cartesianArrow (v ≫ (τ.F.obj l₀).hom) B)
      (pullback.snd ((dgc τ).π.app l₀) v ≫ v ≫ (τ.F.obj l₀).hom) 0) (pullback_fst_comp_tower τ v)
  have hψ'c : ψ'.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.isCartesianOfDegree_of_ce_comp
    ((DerivedArrowOver.cart_isCartesianOfDegree _ KY).comp (DerivedArrowOver.cart_isCartesianOfDegree _ B) _ _) ha hψ'
  have lmk : ∀ k : Over l₀, ∃ lm : DerivedArrowOver (baseChangeDiagramSnd (dg τ) v k ≫ pY) 0 ((derivedEtalePullback Λ (baseChangeDiagramSnd (dg τ) v k)).obj KY)
      ((derivedEtalePullback Λ r).obj (x k.left).B₁), lm.ce ≫ (DerivedArrowOver.cartesianArrow r (x k.left).B₁).ce = (ψ k).ce ≫ (x k.left).φ.ce ∧ lm.IsPush :=
    fun k => by
      have := qk k.left
      exact lm_ex (x k.left) (hBj k.left) (sq_k τ v hY k) hr (ψ k) (hψc k)
  choose lm hlm hlmp using lmk
  obtain ⟨lm', hlm', hlmp'⟩ := lm_ex x' (ha.bdd hB) (sq_top τ v hY) hr ψ' hψ'c
  have thj : ∀ j, ∃ θ : DerivedArrowOver (specMapOfRingHom₂ (ρ.comp (residue A))) 0 ((derivedEtalePullback Λ y.x).obj (x j).B₀) ((derivedEtalePullback Λ r).obj (x j).B₁),
      θ.ce ≫ (DerivedArrowOver.cartesianArrow r (x j).B₁).ce = (DerivedArrowOver.cartesianArrow y.x (x j).B₀).ce ≫ (x j).χ.ce ∧ θ.IsCartesianOfDegree :=
    fun j => th_ex (x j) y.x _ r he
  choose θ hθ hθc using thj
  obtain ⟨θ', hθ', hθ'c⟩ := th_ex x' y.x _ r he
  have θa : ∀ j, (θ j).Acyc := fun j => hz.acyc (hθc j) ((DerivedArrowOver.cart_isCartesianOfDegree r _).bdd ((x j).hφ.bdd (hBj j)))
  have θa' : θ'.Acyc := hz.acyc hθ'c ((DerivedArrowOver.cart_isCartesianOfDegree r _).bdd (x'.hφ.bdd (ha.bdd hB)))
  have hc'' : ∀ k : Over l₀, (baseChangeCone (dg τ) (dgc τ) v).π.app k ≫ baseChangeDiagramSnd (dg τ) v k ≫ pY =
      pullback.snd ((dgc τ).π.app l₀) v ≫ pY := fun k =>
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pY) (baseChangeCone_app_comp τ v k))
  have H2 : ∀ (k : Over l₀) (b : DerivedArrowOver (τ.π.app k.left).left 0 B' ((derivedEtalePullback Λ (τ.F.obj k.left).hom).obj B)),
      b.comp (DerivedArrowOver.cartesianArrow _ B) ν 0 (TowerProjectionNaturality.wj τ k.left) = a → ψ'.ce ≫ b.ce =
        (DerivedArrowOver.tr KY ((baseChangeCone (dg τ) (dgc τ) v).π.app k) (baseChangeDiagramSnd (dg τ) v k) _ (baseChangeCone_app_comp τ v k)).ce ≫ (ψ k).ce := by
    intro k b hb
    have hb' : b.ce ≫ (DerivedArrowOver.cartesianArrow (τ.F.obj k.left).hom B).ce = a.ce := (DerivedArrowOver.comp_ce _ _ _ _).symm.trans (congrArg DerivedArrowOver.ce hb)
    have t1 : (DerivedArrowOver.tr KY ((baseChangeCone (dg τ) (dgc τ) v).π.app k) (baseChangeDiagramSnd (dg τ) v k) _ (baseChangeCone_app_comp τ v k)).ce ≫
        (DerivedArrowOver.cartesianArrow (baseChangeDiagramSnd (dg τ) v k) KY).ce = (DerivedArrowOver.cartesianArrow (pullback.snd ((dgc τ).π.app l₀) v) KY).ce :=
      (DerivedArrowOver.comp_ce _ _ _ _).symm.trans (congrArg DerivedArrowOver.ce (DerivedArrowOver.tr_comp_cart_eq_cart KY _ _ _ _))
    have hk : (ψ k).ce ≫ (DerivedArrowOver.cartesianArrow (τ.F.obj k.left).hom B).ce =
        (DerivedArrowOver.cartesianArrow (baseChangeDiagramSnd (dg τ) v k) KY).ce ≫ (DerivedArrowOver.cartesianArrow (v ≫ (τ.F.obj l₀).hom) B).ce :=
      (hψ k).trans (DerivedArrowOver.comp_ce _ _ _ _)
    have hp : ψ'.ce ≫ a.ce =
        (DerivedArrowOver.cartesianArrow (pullback.snd ((dgc τ).π.app l₀) v) KY).ce ≫ (DerivedArrowOver.cartesianArrow (v ≫ (τ.F.obj l₀).hom) B).ce :=
      hψ'.trans (DerivedArrowOver.comp_ce _ _ _ _)
    exact cancel2 ψ' b _ (ψ k) (baseChangeConeApp_fst (dg τ) (dgc τ) v k).symm (DerivedArrowOver.cart_isCartesianOfDegree (τ.F.obj k.left).hom B)
      ((congrArg (CategoryStruct.comp _) hb').trans (hp.trans ((congrArg (· ≫ _) t1).symm.trans
        ((Category.assoc _ _ _).trans (congrArg (CategoryStruct.comp _) hk.symm)))))
  refine ⟨fun c => ?_, fun c hc => ?_⟩
  · obtain ⟨a₀, rfl⟩ := (θa' m m (zero_add m)).2 c
    obtain ⟨k, dk, hdk⟩ := exists_res_eq_of_limit τ v KY hKY m (lm'.act a₀ m)
    obtain ⟨ak, rfl⟩ := ((hlmp k).acyc m m (zero_add m)).2 dk
    obtain ⟨b, hb, κ₁, hκ1, hκ2⟩ := fam k.left
    have h1 : x'.φ.ce ≫ κ₁.ce = b.ce ≫ (x k.left).φ.ce := ce_comp_eq_of_comp_eq hκ1
    have hκ : (κ k.left).ce ≫ (x k.left).χ.ce = x'.χ.ce ≫ κ₁.ce := ce_comp_eq_of_comp_eq hκ2
    have nat := lm_nat (hlm k) hlm' h1 (hc'' k) (H2 k b hb) m ak
    have e1 : (auxTermNine Λ κ₁ r).act ak m = a₀ := (hlmp'.acyc m m (zero_add m)).1 (nat.trans hdk)
    exact ⟨k.left, (θ k.left).act ak m, (th_nat (hθ k.left) hθ' hκ m ak).trans (by rw [e1])⟩
  · obtain ⟨a₀, rfl⟩ := ((θa l₀) m m (zero_add m)).2 c
    obtain ⟨b, hb, κ₁, hκ1, hκ2⟩ := fam l₀
    have h1 : x'.φ.ce ≫ κ₁.ce = b.ce ≫ (x l₀).φ.ce := ce_comp_eq_of_comp_eq hκ1
    have hκ : (κ l₀).ce ≫ (x l₀).χ.ce = x'.χ.ce ≫ κ₁.ce := ce_comp_eq_of_comp_eq hκ2
    have h0 : (auxTermNine Λ κ₁ r).act a₀ m = 0 :=
      (θa' m m (zero_add m)).1 ((th_nat (hθ l₀) hθ' hκ m a₀).symm.trans (hc.trans (hom_act_zero θ' m).symm))
    let top : Over l₀ := Over.mk (𝟙 l₀)
    have nat := lm_nat (hlm top) hlm' h1 (hc'' top) (H2 top b hb) m a₀
    have hres : PullbackHypercohomologyAlong.res ((lm top).act a₀ m) ((baseChangeCone (dg τ) (dgc τ) v).π.app top) _ (baseChangeCone_app_comp τ v top) = 0 :=
      nat.symm.trans (by rw [h0]; exact hom_act_zero _ m)
    obtain ⟨k, f, hf⟩ := exists_res_eq_zero_of_limit τ v KY hKY m top _ hres
    obtain ⟨t₁, ht1, ht2⟩ := ht f.left
    have h1' : (x k.left).φ.ce ≫ t₁.ce = (DerivedArrowOver.tr B (τ.F.map f.left).left (τ.F.obj l₀).hom (τ.F.obj k.left).hom
        (Over.w (τ.F.map f.left))).ce ≫ (x l₀).φ.ce := ce_comp_eq_of_comp_eq ht1
    have ht' : (t f.left).ce ≫ (x l₀).χ.ce = (x k.left).χ.ce ≫ t₁.ce := ce_comp_eq_of_comp_eq ht2
    have hc3 : (baseChangeDiagram (dg τ) v).map f ≫ baseChangeDiagramSnd (dg τ) v top ≫ pY = baseChangeDiagramSnd (dg τ) v k ≫ pY :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pY) (baseChangeDiagram_map_snd (dg τ) v f))
    have t1 : (DerivedArrowOver.tr B (τ.F.map f.left).left (τ.F.obj l₀).hom (τ.F.obj k.left).hom (Over.w (τ.F.map f.left))).ce ≫
        (DerivedArrowOver.cartesianArrow (τ.F.obj l₀).hom B).ce = (DerivedArrowOver.cartesianArrow (τ.F.obj k.left).hom B).ce :=
      (DerivedArrowOver.comp_ce _ _ _ _).symm.trans (congrArg DerivedArrowOver.ce (DerivedArrowOver.tr_comp_cart_eq_cart B _ _ _ _))
    have t2 : (DerivedArrowOver.tr KY ((baseChangeDiagram (dg τ) v).map f) (baseChangeDiagramSnd (dg τ) v top) (baseChangeDiagramSnd (dg τ) v k) (baseChangeDiagram_map_snd _ _ f)).ce ≫
        (DerivedArrowOver.cartesianArrow (baseChangeDiagramSnd (dg τ) v top) KY).ce = (DerivedArrowOver.cartesianArrow (baseChangeDiagramSnd (dg τ) v k) KY).ce :=
      (DerivedArrowOver.comp_ce _ _ _ _).symm.trans (congrArg DerivedArrowOver.ce (DerivedArrowOver.tr_comp_cart_eq_cart KY _ _ _ _))
    have hk : (ψ k).ce ≫ (DerivedArrowOver.cartesianArrow (τ.F.obj k.left).hom B).ce =
        (DerivedArrowOver.cartesianArrow (baseChangeDiagramSnd (dg τ) v k) KY).ce ≫ (DerivedArrowOver.cartesianArrow (v ≫ (τ.F.obj l₀).hom) B).ce :=
      (hψ k).trans (DerivedArrowOver.comp_ce _ _ _ _)
    have htop : (ψ top).ce ≫ (DerivedArrowOver.cartesianArrow (τ.F.obj l₀).hom B).ce =
        (DerivedArrowOver.cartesianArrow (baseChangeDiagramSnd (dg τ) v top) KY).ce ≫ (DerivedArrowOver.cartesianArrow (v ≫ (τ.F.obj l₀).hom) B).ce :=
      (hψ top).trans (DerivedArrowOver.comp_ce _ _ _ _)
    have h2' := cancel2 (ψ k) (DerivedArrowOver.tr B (τ.F.map f.left).left (τ.F.obj l₀).hom (τ.F.obj k.left).hom
        (Over.w (τ.F.map f.left)))
      (DerivedArrowOver.tr KY ((baseChangeDiagram (dg τ) v).map f) (baseChangeDiagramSnd (dg τ) v top) (baseChangeDiagramSnd (dg τ) v k) (baseChangeDiagram_map_snd _ _ f)) (ψ top)
      (baseChangeDiagram_map_fst (dg τ) v f).symm (DerivedArrowOver.cart_isCartesianOfDegree (τ.F.obj l₀).hom B)
      ((congrArg (CategoryStruct.comp _) t1).trans (hk.trans ((congrArg (· ≫ _) t2).symm.trans
        ((Category.assoc _ _ _).trans (congrArg (CategoryStruct.comp _) htop.symm)))))
    have nat2 := lm_nat (hlm top) (hlm k) h1' hc3 h2' m a₀
    have e2 : (auxTermNine Λ t₁ r).act a₀ m = 0 :=
      ((hlmp k).acyc m m (zero_add m)).1 (nat2.trans (hf.trans (hom_act_zero _ m).symm))
    exact ⟨k.left, f.left, (th_nat (hθ l₀) (hθ k.left) ht' m a₀).trans (by rw [e2, hom_act_zero])⟩

end TowerStalkColimitProof

theorem twStk (Λ : Type) [Field Λ] (l : ℕ) : TowerStalkColimit Λ l := by
  intro G' G W S _ _ _ _ ν g s τ B' B a ha hB x' x κ fam t ht y m
  exact ⟨(TowerStalkColimitProof.main ν g s τ a ha hB x' x κ fam t ht y m (IsCofiltered.nonempty (C := τ.I)).some).1,
    fun j c hc => (TowerStalkColimitProof.main ν g s τ a ha hB x' x κ fam t ht y m j).2 c hc⟩

end NearbyCycles
end
end
