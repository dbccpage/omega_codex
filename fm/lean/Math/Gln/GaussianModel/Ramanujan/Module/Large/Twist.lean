import Gln.GaussianModel.Ramanujan.Module.Large.DerivedFunctors
import Gln.GaussianModel.Ramanujan.Module.Large.CohomologyLength
import Mathlib.CategoryTheory.Localization.Linear
import Mathlib.CategoryTheory.Shift.Linear

noncomputable section
namespace RamanujanBound.Axes
open CategoryTheory Limits Functor
open HomologicalComplex (single)

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {G' B' σ' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike σ' B'] [AddSubgroupClass σ' B'] {𝒜' : G' → σ'} [GradedRing 𝒜']
  {G'' B'' σ'' : Type} [AddCommGroup G''] [DecidableEq G''] [Ring B''] [SetLike σ'' B''] [AddSubgroupClass σ'' B''] {𝒜'' : G'' → σ''} [GradedRing 𝒜'']
  {r : ℕ} (𝔸 : Axes 𝒜 r) {𝔸' : Axes 𝒜' r} {𝔸'' : Axes 𝒜'' r} (R : Type) [Ring R]

section
variable {R} (T : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜' (ModuleCat.{0} R))

structure Tame (𝔸' : Axes 𝒜' r) : Prop where
  torsion (M) : 𝔸.torsion R M → 𝔸'.torsion R (T.obj M)
  inverts (i M) : Inverts 𝔸.h (𝔸.x i) M → Inverts 𝔸'.h (𝔸'.x i) (T.obj M)

omit [DecidableEq G] [AddSubgroupClass σ B] [GradedRing 𝒜] in
theorem tame_twist (g : G) : 𝔸.Tame (GrMod.twistF 𝒜 (ModuleCat.{0} R) g) 𝔸 :=
  ⟨fun _ h i _ m => (h i _ m).imp fun _ e _ => e _, fun _ _ h _ _ e => h _ _ (by rw [← e, add_assoc])⟩

variable {𝔸}

theorem Hom.tame (φ : Hom 𝔸' 𝔸) : 𝔸.Tame (φ.res R) 𝔸' where
  torsion M h i a m := (h i _ m).imp fun n e b => by
    by_cases k : n • 𝔸'.h + a = b
    · exact congr($(M.restrict_act _ _ φ.mem ((𝔸'.form i).pow_mem n (eq_sub_of_add_eq k))) m).trans (by rw [map_pow, φ.ring_x]; exact e _)
    · rw [GrMod.act_of_ne _ ((𝔸'.form i).pow_mem n rfl) k]; rfl
  inverts i M h a b e := by
    rw [M.restrict_act _ _ φ.mem (eq_sub_of_add_eq e ▸ 𝔸'.mem i), φ.ring_x]
    exact h _ _ (by rw [← e, _root_.map_add, φ.deg_h])

variable {T} [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] {a : G} {a' : G'} {j : ℤ}

attribute [local instance] HasDerivedCategory.standard in
theorem Tame.exists_iso (h : 𝔸.Tame T 𝔸') (e : T.mapHomologicalComplex _ ⋙ PartCohomology 𝒜' R a' j ≅ PartCohomology 𝒜 R a j) :
    ∃ k : T.mapHomologicalComplex _ ⋙ 𝔸'.ComplexHypercohomology R a' j ≅ 𝔸.ComplexHypercohomology R a j, whiskerLeft _ (𝔸'.toH R a' j) ≫ k.hom = e.hom ≫ 𝔸.toH R a j := by
  have key {P H : GradedComplex 𝒜 R ⥤ ModuleCat.{0} R} (τ : P ⟶ H) (u : ∀ K, IsIso (H.map ((𝔸.toCech R).app K))) (v : ∀ K, IsIso (τ.app ((𝔸.cech R).obj K))) :
      ∃ k : H ≅ 𝔸.cech R ⋙ P, ∀ K, τ.app K ≫ k.hom.app K = P.map ((𝔸.toCech R).app K) :=
    ⟨NatIso.ofComponents (G := 𝔸.cech R ⋙ H) (fun K => asIso (H.map ((𝔸.toCech R).app K))) ((whiskerRight (𝔸.toCech R) H).naturality ·) ≪≫
      (NatIso.ofComponents (F := 𝔸.cech R ⋙ P) (G := 𝔸.cech R ⋙ H) (fun K => asIso (τ.app ((𝔸.cech R).obj K))) fun _ => τ.naturality _).symm,
      fun K => (τ.naturality_assoc ((𝔸.toCech R).app K) (CategoryTheory.inv (τ.app _))).symm.trans (by rw [IsIso.hom_inv_id, Category.comp_id])⟩
  obtain ⟨k, hk⟩ := key (𝔸.toH R a j) inferInstance inferInstance
  have i K := (𝔸'.loc R).prop_iff_of_iso (T.mapDerivedCategoryFactors.app K)
  obtain ⟨l, hl⟩ := key (whiskerLeft (T.mapHomologicalComplex _) (𝔸'.toH R a' j)) (fun K => 𝔸'.isIso_HC ((𝔸.isoMod_toCech K).map T h.torsion) ..)
    fun K => 𝔸'.saturated_of_loc ((i _).1 (𝔸.cech_induction ((𝔸'.loc R).inverseImage T.mapDerivedCategory)
      (fun k _ c => (i _).2 (𝔸'.loc_of_inverts (𝔸'.form k) (fun _ t => t k) fun n => h.inverts k _ (c n))) K)) a' j
  refine ⟨l ≪≫ isoWhiskerLeft _ e ≪≫ k.symm, (cancel_mono k.hom).1 ?_⟩
  ext K : 2
  simpa [hk] using (hl K =≫ _).trans (e.hom.naturality ((𝔸.toCech R).app K))

theorem Tame.arrowIso (h : 𝔸.Tame T 𝔸') (e : T.mapHomologicalComplex _ ⋙ PartCohomology 𝒜' R a' j ≅ PartCohomology 𝒜 R a j) (K) :
    Nonempty (Arrow.mk ((𝔸'.toH R a' j).app ((T.mapHomologicalComplex _).obj K)) ≅ .mk ((𝔸.toH R a j).app K)) :=
  have ⟨k, w⟩ := h.exists_iso e; ⟨Arrow.isoMk' _ _ (e.app K) (k.app K) (NatTrans.congr_app w K).symm⟩

theorem saturated_twist {g K} : 𝔸.Saturated ((twistComplex 𝒜 R g).obj K) a ↔ 𝔸.Saturated K (a + g) :=
  forall_congr' fun _ => (MorphismProperty.isomorphisms _).arrow_mk_iso_iff ((𝔸.tame_twist g).arrowIso (a := a + g) (a' := a) (.refl _) K).some

theorem Hom.saturated_res_iff (φ : Hom 𝔸' 𝔸) {K} : 𝔸'.Saturated (((φ.res R).mapHomologicalComplex _).obj K) a' ↔ 𝔸.Saturated K (φ.deg a') :=
  forall_congr' fun _ => (MorphismProperty.isomorphisms _).arrow_mk_iso_iff (φ.tame.arrowIso (a := φ.deg a') (a' := a') (.refl _) K).some

theorem good_twist {g} {M : GrMod 𝒜 (ModuleCat.{0} R)} : 𝔸.Good (M.twist g) a ↔ 𝔸.Good M (a + g) :=
  have e := (HomologicalComplex.singleMapHomologicalComplex (GrMod.twistF 𝒜 _ g) (.up ℤ) 0).app M
  .trans ⟨(·.of_iso e.symm), (·.of_iso e)⟩ saturated_twist

theorem Hom.good_res_iff (φ : Hom 𝔸' 𝔸) {M} : 𝔸'.Good ((φ.res R).obj M) a' ↔ 𝔸.Good M (φ.deg a') :=
  have e := (HomologicalComplex.singleMapHomologicalComplex (φ.res R) (.up ℤ) 0).app M
  .trans ⟨(·.of_iso e.symm), (·.of_iso e)⟩ φ.saturated_res_iff

def toH₀Iso (M) : Arrow.mk ((𝔸.toH₀ R a).app M) ≅ .mk ((𝔸.toH R a 0).app ((single _ _ 0).obj M)) :=
  Arrow.isoMk' _ _ ((singleIso 𝒜 R a).app M).symm (.refl _) (Category.comp_id _).symm

def Hom.toH₀ResIso (φ : Hom 𝔸' 𝔸) (a' M) : Arrow.mk ((𝔸'.toH₀ R a').app ((φ.res R).obj M)) ≅ .mk ((𝔸.toH₀ R (φ.deg a')).app M) :=
  have e := ((HomologicalComplex.singleMapHomologicalComplex (φ.res R) (.up ℤ) 0).app M).symm
  toH₀Iso _ ≪≫ Arrow.isoMk' _ _ (mapIso _ e) (mapIso _ e) ((𝔸'.toH R a' 0).naturality e.hom) ≪≫
    (φ.tame.arrowIso (a := φ.deg a') (a' := a') (.refl _) _).some ≪≫ (toH₀Iso M).symm

def Hom.HypercohomologyIso (φ : Hom 𝔸' 𝔸) (a' j) : (φ.res R).mapHomologicalComplex _ ⋙ 𝔸'.ComplexHypercohomology R a' j ≅ 𝔸.ComplexHypercohomology R (φ.deg a') j :=
  (φ.tame.exists_iso (a := φ.deg a') (a' := a') (.refl _)).choose

def HypercohomologyTwist (𝔸 : Axes 𝒜 r) (g a j) : twistComplex 𝒜 R g ⋙ 𝔸.ComplexHypercohomology R a j ≅ 𝔸.ComplexHypercohomology R (a + g) j := ((𝔸.tame_twist g).exists_iso (a := a + g) (a' := a) (.refl _)).choose
end

variable [BigLength R]

instance (g) : Derives 𝔸 𝔸 (GrMod.twistF 𝒜 (ModuleCat.{0} R) g) := ⟨fun {E} h a j => (objectLength_congr ((𝔸.HypercohomologyTwist g a j).app E.as)).trans (h ..)⟩

def twist (g : G) : 𝔸.Large R ⥤ 𝔸.Large R := derive 𝔸 𝔸 (GrMod.twistF 𝒜 _ g)

def twistIso (g : G) : 𝔸.twist R g ≅ derive 𝔸 𝔸 (GrMod.twistF 𝒜 _ g) := .refl _

instance (g) : (𝔸.twist R g).CommShift ℤ := inferInstanceAs ((derive ..).CommShift ℤ)
instance (g) : (𝔸.twist R g).IsTriangulated := inferInstanceAs (derive ..).IsTriangulated

def twistQ (g : G) : 𝔸.Q R ⋙ 𝔸.twist R g ≅ twistComplex 𝒜 R g ⋙ 𝔸.Q R := deriveQ ..

def twistOf (g : G) : 𝔸.of R ⋙ 𝔸.twist R g ≅ GrMod.twistF 𝒜 _ g ⋙ 𝔸.of R := deriveOf ..

variable {𝔸 R} in
def Model.twist (g : G) : Model (𝔸.twist R g) (twistComplex 𝒜 R g) := ⟨𝔸.twistQ R g⟩

def twistZero : 𝔸.twist R 0 ≅ 𝟭 _ := (Model.twist 0).liftIso .id (NatIso.mapHomologicalComplex (twistZeroF ..) _)

def twistAdd (a b c : G) (h : a + b = c) : 𝔸.twist R a ⋙ 𝔸.twist R b ≅ 𝔸.twist R c := deriveComp _ _ _ (twistAddF _ _ a b c h)

instance (g) : (𝔸.twist R g).IsEquivalence :=
  .mk' (𝔸.twist R (-g)) (𝔸.twistAdd R _ _ 0 (by simp) ≪≫ 𝔸.twistZero R).symm (𝔸.twistAdd R _ _ 0 (by simp) ≪≫ 𝔸.twistZero R)

variable {𝔸 R} in
theorem Model.hrank_map {Φ : 𝔸.Large R ⥤ 𝔸'.Large R} {T} (m : Model Φ T) {a a' j} (e : T ⋙ 𝔸'.ComplexHypercohomology R a' j ≅ 𝔸.ComplexHypercohomology R a j) {E F} (f : E ⟶ F) :
    Large.hrank (Φ.map f) a' j = Large.hrank f a j :=
  Large.rk_ext _ _ (fun f => (RankFn.congr _ (Arrow.isoOfNatIso m.iso (.mk f))).trans ((Large.hrank_largeLocalisation_map ..).trans (Large.imageLength_natIso e f))) f

@[simp] theorem hrank_twist (g : G) {E F : 𝔸.Large R} (f : E ⟶ F) (a j) : Large.hrank ((𝔸.twist R g).map f) a j = Large.hrank f (a + g) j :=
  (Model.twist g).hrank_map (𝔸.HypercohomologyTwist ..) f

@[simp] theorem cohomologyLength_twist₂ (g : G) (E : 𝔸.Large R) (a j) : ((𝔸.twist R g).obj E).hl a j = E.hl (a + g) j := by
  rw [Large.hl, ← CategoryTheory.Functor.map_id, hrank_twist, Large.hl]

def mul (x : Subring.center B) (a b : G) : 𝔸.twist R a ⟶ 𝔸.twist R b := deriveMap _ _ (twistMultiplication _ _ x a b)

def toTwist (x : Subring.center B) (g : G) : 𝟭 _ ⟶ 𝔸.twist R g := Model.id.lift (.twist g) ((toTwistF _ _ x g).mapHomologicalComplex _)

def center (x : Subring.center B) : 𝟭 (𝔸.Large R) ⟶ 𝟭 _ := Model.id.lift .id ((centerF _ _ x).mapHomologicalComplex _)

namespace Strict
variable {𝔸 R} {E : 𝔸.Large R} {K : GradedComplex 𝒜 R} (i : E ≅ (𝔸.Q R).obj K) {x : Subring.center B} {a b c : G}

theorem mul : Strict ((Model.twist a).on i) ((Model.twist b).on i) ((𝔸.mul R x a b).app E) (((twistMultiplication _ _ x a b).mapHomologicalComplex _).app K) := Model.strict ..

theorem toTwist : Strict i ((Model.twist a).on i) ((𝔸.toTwist R x a).app E) (((toTwistF _ _ x a).mapHomologicalComplex _).app K) := by
  have := Model.id.strict (.twist a) ((toTwistF _ _ x a).mapHomologicalComplex _) i
  rwa [Model.id_on] at this

theorem twistZero : Strict i ((Model.twist 0).on i) ((𝔸.twistZero R).inv.app E) (((twistZeroF ..).inv.mapHomologicalComplex _).app K) := by
  have := Model.id.strict (.twist 0) ((twistZeroF ..).inv.mapHomologicalComplex _) i
  rwa [Model.id_on] at this

theorem twistAdd {h} : Strict ((Model.twist b).on ((Model.twist a).on i)) ((Model.twist c).on i) ((𝔸.twistAdd R a b c h).hom.app E)
    (((twistAddF _ _ a b c h).hom.mapHomologicalComplex _).app K) := by
  have := ((Model.twist a).comp (.twist b)).strict (.twist c) ((twistAddF _ _ a b c h).hom.mapHomologicalComplex _) i
  rwa [Model.comp_on] at this

end Strict

section
variable (x y : Subring.center B) {a b c a' b' g : G} (E : 𝔸.Large R) (K : GradedComplex 𝒜 R) (M : GrMod 𝒜 (ModuleCat.{0} R))

instance : NatTrans.CommShift (𝔸.mul R x a b) ℤ := inferInstanceAs (NatTrans.CommShift (deriveMap ..) ℤ)

instance : NatTrans.CommShift (𝔸.toTwist R x g) ℤ :=
  Model.commShift _ _ _ Model.commShift_id (inferInstanceAs (NatTrans.CommShift (deriveQ ..).hom ℤ)) ⟨fun _ => rfl⟩

instance : NatTrans.CommShift (𝔸.center R x) ℤ := Model.commShift _ _ _ Model.commShift_id Model.commShift_id ⟨fun _ => rfl⟩

theorem mul_of_add : 𝔸.mul R (x + y) a b = 𝔸.mul R x a b + 𝔸.mul R y a b :=
  NatTrans.ext <| funext fun E => (Strict.mul E.complexIso).ext (.add (.mul _) (.mul _)) fun n _ => ((E.cx.X n).act ..).map_add ..

theorem toTwist_add : 𝔸.toTwist R (x + y) g = 𝔸.toTwist R x g + 𝔸.toTwist R y g :=
  NatTrans.ext <| funext fun E => (Strict.toTwist E.complexIso).ext (.add (.toTwist _) (.toTwist _)) fun n _ => ((E.cx.X n).act ..).map_add ..

@[simp] theorem mul_of_one : 𝔸.mul R 1 a a = 𝟙 _ := NatTrans.ext <| funext fun E => (Strict.mul E.complexIso).ext (.id _) fun n _ => (E.cx.X n).act_one _

theorem toTwist_eq : 𝔸.toTwist R x g = (𝔸.twistZero R).inv ≫ 𝔸.mul R x 0 g :=
  NatTrans.ext <| funext fun E => (Strict.toTwist E.complexIso).ext (.comp (.twistZero _) (.mul _)) fun n d => (one_comp_act (E.cx.X n) (add_zero d).symm _).symm

@[reassoc] theorem mul_comp (h : x.1 ∈ 𝒜 (b - a)) : (𝔸.mul R x a b).app E ≫ (𝔸.mul R y b c).app E = (𝔸.mul R (x * y) a c).app E :=
  mul_comm y x ▸ ((Strict.mul E.complexIso).comp (.mul _)).ext (.mul _) fun n d => (E.cx.X n).act_comp (a := d + a) (b := d + b) (by simpa) ..

@[reassoc] theorem toTwist_comp (h : x.1 ∈ 𝒜 a) : (𝔸.toTwist R x a).app E ≫ (𝔸.mul R y a b).app E = (𝔸.toTwist R (x * y) b).app E := by
  simp [toTwist_eq, mul_comp, h]

@[reassoc] theorem twist_map_mul (h : a + g = a') (h' : b + g = b') : (𝔸.twist R g).map ((𝔸.mul R x a b).app E) ≫ (𝔸.twistAdd R b g b' h').hom.app E =
    (𝔸.twistAdd R a g a' h).hom.app E ≫ (𝔸.mul R x a' b').app E :=
  (((Strict.mul E.complexIso).map (.twist g)).comp (.twistAdd _)).ext (.comp (.twistAdd _) (.mul _)) fun n d =>
    (act_comp_one (E.cx.X n) (show d + g + b = d + b' by grind) _).trans (one_comp_act _ (show d + g + a = d + a' by grind) _).symm

@[reassoc] theorem mul_twist (h : g + a = a') (h' : g + b = b') : (𝔸.mul R x a b).app ((𝔸.twist R g).obj E) ≫ (𝔸.twistAdd R g b b' h').hom.app E =
    (𝔸.twistAdd R g a a' h).hom.app E ≫ (𝔸.mul R x a' b').app E :=
  ((Strict.mul _).comp (.twistAdd E.complexIso)).ext (.comp (.twistAdd _) (.mul _)) fun n d =>
    (act_comp_one (E.cx.X n) (show d + b + g = d + b' by grind) _).trans (one_comp_act _ (show d + a + g = d + a' by grind) _).symm

@[reassoc] theorem twist_map_toTwist (h : g + a = b) :
    (𝔸.twist R a).map ((𝔸.toTwist R x g).app E) ≫ (𝔸.twistAdd R g a b h).hom.app E = (𝔸.mul R x a b).app E :=
  (((Strict.toTwist E.complexIso).map (.twist a)).comp (.twistAdd _)).ext (.mul _) fun n d => act_comp_one (E.cx.X n) (show d + a + g = d + b by grind) _

@[reassoc] theorem toTwist_twist (h : a + g = b) :
    (𝔸.toTwist R x g).app ((𝔸.twist R a).obj E) ≫ (𝔸.twistAdd R a g b h).hom.app E = (𝔸.mul R x a b).app E :=
  ((Strict.toTwist _).comp (.twistAdd E.complexIso)).ext (.mul _) fun n d => act_comp_one (E.cx.X n) (show d + g + a = d + b by grind) _

@[reassoc] theorem mul_Q : (𝔸.mul R x a b).app ((𝔸.Q R).obj K) ≫ (𝔸.twistQ R b).hom.app K =
    (𝔸.twistQ R a).hom.app K ≫ (𝔸.Q R).map (((twistMultiplication 𝒜 _ x a b).mapHomologicalComplex _).app K) := deriveMap_Q ..

@[reassoc] theorem toTwist_Q : (𝔸.toTwist R x g).app ((𝔸.Q R).obj K) ≫ (𝔸.twistQ R g).hom.app K =
    (𝔸.Q R).map (((toTwistF 𝒜 _ x g).mapHomologicalComplex _).app K) :=
  (Model.id.lift_Q (.twist g) _ K).trans ((Category.id_comp _ =≫ _).trans (Category.id_comp _))

open HomologicalComplex in
@[reassoc] theorem toTwist_of : (𝔸.toTwist R x g).app ((𝔸.of R).obj M) ≫ (𝔸.twistOf R g).hom.app M = (𝔸.of R).map ((toTwistF 𝒜 _ x g).app M) :=
  (toTwist_Q_assoc ..).trans (((𝔸.Q R).map_comp ..).symm.trans ((𝔸.Q R).congr_map (to_single_hom_ext rfl)))

theorem center_Q : (𝔸.center R x).app ((𝔸.Q R).obj K) = (𝔸.Q R).map (((centerF 𝒜 _ x).mapHomologicalComplex _).app K) := by
  have := Model.id.strict .id ((centerF 𝒜 _ x).mapHomologicalComplex _) (.refl ((𝔸.Q R).obj K))
  rw [Model.id_on] at this
  exact (Category.comp_id _).symm.trans (this.trans (Category.id_comp _))

theorem center_of : (𝔸.center R x).app ((𝔸.of R).obj M) = (𝔸.of R).map ((centerF 𝒜 _ x).app M) :=
  (𝔸.center_Q R x ((single _ _ 0).obj M)).trans ((𝔸.Q R).congr_map (HomologicalComplex.to_single_hom_ext rfl))
end

section
open scoped ModuleCat.Algebra
variable (K : Type) [Field K] [Algebra K R]

instance : Linear K (𝔸.Large R) := Localization.linear K (𝔸.LargeLocalisation R) (𝔸.null R).trW
instance : (𝔸.LargeLocalisation R).Linear K := Localization.functor_linear ..
instance (n : ℤ) : (shiftFunctor (𝔸.Large R) n).Linear K := Shift.linear_of_localization K (𝔸.LargeLocalisation R) (𝔸.null R).trW n

theorem linear_derive (T : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜' (ModuleCat.{0} R)) [T.Additive] [Derives 𝔸 𝔸' T] (_ : T.Linear K) : (derive 𝔸 𝔸' T).Linear K :=
  (Localization.functor_linear_iff (𝔸.LargeLocalisation R) (𝔸.null R).trW K (T.mapHomotopyCategory _ ⋙ 𝔸'.LargeLocalisation R) (descend 𝔸 𝔸' (T.mapHomotopyCategory _))).1 inferInstance

instance (g) : (𝔸.twist R g).Linear K := linear_derive _ _ _ _ ⟨fun _ _ => rfl⟩
end

namespace Hom
variable {𝔸} (φ : Hom 𝔸' 𝔸)

instance : Derives 𝔸 𝔸' (φ.res R) := ⟨fun {E} h a j => (objectLength_congr ((φ.HypercohomologyIso a j).app E.as)).trans (h ..)⟩

def push (φ : Hom 𝔸' 𝔸) (R : Type) [Ring R] [BigLength R] : 𝔸.Large R ⥤ 𝔸'.Large R := derive 𝔸 𝔸' (φ.res R)

instance : (φ.push R).CommShift ℤ := inferInstanceAs ((derive ..).CommShift ℤ)
instance : (φ.push R).IsTriangulated := inferInstanceAs (derive ..).IsTriangulated

open scoped ModuleCat.Algebra in
instance (K : Type) [Field K] [Algebra K R] : (φ.push R).Linear K := linear_derive _ _ _ _ ⟨fun _ _ => rfl⟩

@[simp] theorem hrank_push {E F : 𝔸.Large R} (f : E ⟶ F) (a j) : Large.hrank ((φ.push R).map f) a j = Large.hrank f (φ.deg a) j :=
  (model 𝔸 𝔸' (φ.res R)).hrank_map (φ.HypercohomologyIso ..) f

@[simp] theorem cohomologyLength_push₂ (E : 𝔸.Large R) (a j) : ((φ.push R).obj E).hl a j = E.hl (φ.deg a) j := by
  rw [Large.hl, ← CategoryTheory.Functor.map_id, hrank_push, Large.hl]

variable (R : Type) [Ring R] [BigLength R]

def pushIso : φ.push R ≅ derive 𝔸 𝔸' (φ.res R) := .refl _

def localisationCompPushIso : 𝔸.Q R ⋙ φ.push R ≅ (φ.res R).mapHomologicalComplex _ ⋙ 𝔸'.Q R := deriveQ ..

def pushOf : 𝔸.of R ⋙ φ.push R ≅ φ.res R ⋙ 𝔸'.of R := deriveOf ..

protected def model : Model (φ.push R) ((φ.res R).mapHomologicalComplex _) := ⟨φ.localisationCompPushIso R⟩

abbrev isoMk' {C : Type*} [Category C] [Preadditive C] {M N : GrMod 𝒜 C} (e : ∀ a, M.obj a ≅ N.obj a)
    (h : ∀ a b, ∀ x ∈ 𝒜 (b - a), M.act a b x ≫ (e b).hom = (e a).hom ≫ N.act a b x) : M ≅ N := GrMod.isoMk e (GrMod.homMk (fun a => (e a).hom) h).comm

omit [DecidableEq G] [AddSubgroupClass σ B] [GradedRing 𝒜] in
theorem cast_comm {C : Type*} [Category C] [Preadditive C] (M : GrMod 𝒜 C) {a a' b b' f f' x y} (h : a = a') (h' : b = b') (e : f = M.act a b x)
    (e' : f' = M.act a' b' y) (w : x = y) : f ≫ (castIso M h').hom = (castIso M h).hom ≫ f' := by subst_vars; simp

def resTwist (a : G') (b : G) (h : φ.deg a = b) : GrMod.twistF 𝒜 _ b ⋙ φ.res R ≅ φ.res R ⋙ GrMod.twistF 𝒜' _ a :=
  have e c : φ.deg c + b = φ.deg (c + a) := by simp [h]
  NatIso.ofComponents (fun M => isoMk' (fun c => castIso M (e c)) fun c d _ m => cast_comm M (e c) (e d) ((M.twist b).restrict_act _ _ φ.mem m)
    (M.restrict_act _ _ φ.mem (by simpa)) rfl) fun f => GrMod.hom_ext fun _ => (f.comm ..).symm

def pushTwist (a : G') (b : G) (h : φ.deg a = b) : 𝔸.twist R b ⋙ φ.push R ≅ φ.push R ⋙ 𝔸'.twist R a :=
  ((Model.twist b).comp (φ.model R)).liftIso ((φ.model R).comp (.twist a)) (NatIso.mapHomologicalComplex (φ.resTwist R a b h) _)

def pushComp (ψ : Hom 𝔸'' 𝔸') (χ : Hom 𝔸'' 𝔸) (hd : ∀ a, φ.deg (ψ.deg a) = χ.deg a) (hr : ∀ x, φ.ring (ψ.ring x) = χ.ring x) :
    φ.push R ⋙ ψ.push R ≅ χ.push R := deriveComp _ _ _ <|
  NatIso.ofComponents (fun M => isoMk' (fun c => castIso M (hd c)) fun c d x m => cast_comm M (hd c) (hd d)
    ((((φ.res R).obj M).restrict_act _ _ ψ.mem m).trans (M.restrict_act _ _ φ.mem (ψ.deg.map_sub .. ▸ ψ.mem _ _ m)))
    (M.restrict_act _ _ χ.mem m) (hr x)) fun f => GrMod.hom_ext fun _ => (f.comm ..).symm

def pushId (φ : Hom 𝔸 𝔸) (R : Type) [Ring R] [BigLength R] (hd : ∀ a, φ.deg a = a) (hr : ∀ x, φ.ring x = x) : φ.push R ≅ 𝟭 _ :=
  deriveIso 𝔸 𝔸 (NatIso.ofComponents (fun M => isoMk' (fun c => castIso M (hd c)) fun c d x m => cast_comm M (hd c) (hd d)
    (M.restrict_act _ _ φ.mem m) rfl (hr x)) fun f => GrMod.hom_ext fun _ => (f.comm ..).symm) ≪≫ deriveId 𝔸

theorem strict_pushTwist {a b} (h : φ.deg a = b) {E K} (i : E ≅ (𝔸.Q R).obj K) : Strict ((φ.model R).on ((Model.twist b).on i))
    ((Model.twist a).on ((φ.model R).on i)) ((φ.pushTwist R a b h).hom.app E) (((φ.resTwist R a b h).hom.mapHomologicalComplex _).app K) := by
  have := ((Model.twist b).comp (φ.model R)).strict ((φ.model R).comp (.twist a)) ((φ.resTwist R a b h).hom.mapHomologicalComplex _) i
  rwa [Model.comp_on, Model.comp_on] at this

@[reassoc] theorem push_toTwist {a : G'} {b : G} (h : φ.deg a = b) {x : Subring.center B'} {y : Subring.center B} (hx : x.1 ∈ 𝒜' a)
    (e : φ.ring x = y) (E) : (φ.push R).map ((𝔸.toTwist R y b).app E) ≫ (φ.pushTwist R a b h).hom.app E = (𝔸'.toTwist R x a).app ((φ.push R).obj E) :=
  (((Strict.toTwist E.complexIso).map (φ.model R)).comp (φ.strict_pushTwist R h _)).ext (.toTwist _) fun n d =>
    (act_comp_one (E.cx.X n) (show φ.deg d + b = φ.deg (d + a) by simp [h]) _).trans (e ▸ ((E.cx.X n).restrict_act _ _ φ.mem (a := d) (b := d + a) (by simpa)).symm)

end Hom

attribute [irreducible] twist Hom.push

end RamanujanBound.Axes
