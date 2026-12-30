import Gln.GaussianModel.Ramanujan.Module.Large.Category
import Mathlib.CategoryTheory.Localization.Adjunction

noncomputable section
namespace RamanujanBound.Axes
open CategoryTheory Limits Functor
set_option backward.isDefEq.respectTransparency false

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {G' B' σ' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike σ' B'] [AddSubgroupClass σ' B'] {𝒜' : G' → σ'} [GradedRing 𝒜']
  {G'' B'' σ'' : Type} [AddCommGroup G''] [DecidableEq G''] [Ring B''] [SetLike σ'' B''] [AddSubgroupClass σ'' B''] {𝒜'' : G'' → σ''} [GradedRing 𝒜'']
  {r r' r'' : ℕ} (𝔸 : Axes 𝒜 r) (𝔸' : Axes 𝒜' r') (𝔸'' : Axes 𝒜'' r'') {R R' R'' : Type} [Ring R] [BigLength R] [Ring R'] [BigLength R']
  [Ring R''] [BigLength R'']

section
variable {𝔸 𝔸' 𝔸''}

structure Model (Φ : 𝔸.Large R ⥤ 𝔸'.Large R') (T : GradedComplex 𝒜 R ⥤ GradedComplex 𝒜' R') where
  iso : 𝔸.Q R ⋙ Φ ≅ T ⋙ 𝔸'.Q R'

variable {X Y Z : 𝔸.Large R} {K L M : GradedComplex 𝒜 R} {i : X ≅ (𝔸.Q R).obj K} {i' : Y ≅ (𝔸.Q R).obj L} {i'' : Z ≅ (𝔸.Q R).obj M} {α β : X ⟶ Y} {f g : K ⟶ L}
  {Φ Φ' Φ'' : 𝔸.Large R ⥤ 𝔸'.Large R'} {T T' T'' : GradedComplex 𝒜 R ⥤ GradedComplex 𝒜' R'} {Ψ : 𝔸'.Large R' ⥤ 𝔸''.Large R''} {U : GradedComplex 𝒜' R' ⥤ GradedComplex 𝒜'' R''}

def Strict (i : X ≅ (𝔸.Q R).obj K) (i' : Y ≅ (𝔸.Q R).obj L) (α : X ⟶ Y) (f : K ⟶ L) : Prop := α ≫ i'.hom = i.hom ≫ (𝔸.Q R).map f

def Large.cx (X : 𝔸.Large R) : GradedComplex 𝒜 R := X.exists_Q.choose

def Large.complexIso (X : 𝔸.Large R) : X ≅ (𝔸.Q R).obj X.cx := eqToIso X.exists_Q.choose_spec.symm

def Model.on (m : Model Φ T) (i : X ≅ (𝔸.Q R).obj K) : Φ.obj X ≅ (𝔸'.Q R').obj (T.obj K) := Φ.mapIso i ≪≫ m.iso.app K

namespace Strict

theorem id (i : X ≅ (𝔸.Q R).obj K) : Strict i i (𝟙 _) (𝟙 _) := by simp [Strict]

theorem of (i : X ≅ (𝔸.Q R).obj K) (j : Y ≅ (𝔸.Q R).obj L) (f) : Strict i j (i.hom ≫ (𝔸.Q R).map f ≫ j.inv) f := by simp [Strict]

theorem comp (h : Strict i i' α f) {β g} (h' : Strict i' i'' β g) : Strict i i'' (α ≫ β) (f ≫ g) := by
  unfold Strict at *; rw [Category.assoc, h', reassoc_of% h, map_comp]; rfl

theorem add (h : Strict i i' α f) (h' : Strict i i' β g) : Strict i i' (α + β) (f + g) := by
  unfold Strict at *; rw [Preadditive.add_comp, h, h', Functor.map_add, Preadditive.comp_add]

theorem neg (h : Strict i i' α f) : Strict i i' (-α) (-f) := by
  unfold Strict at *; rw [Preadditive.neg_comp, h, Functor.map_neg, Preadditive.comp_neg]

theorem zero : Strict i i' 0 0 := by simp [Strict]

theorem sum {ι : Type*} (s : Finset ι) {α : ι → (X ⟶ Y)} {f : ι → (K ⟶ L)} (h : ∀ k, Strict i i' (α k) (f k)) : Strict i i' (∑ k ∈ s, α k) (∑ k ∈ s, f k) := by
  unfold Strict at *; simp only [Preadditive.sum_comp, h, Functor.map_sum, Preadditive.comp_sum]

theorem map (h : Strict i i' α f) (m : Model Φ T) : Strict (m.on i) (m.on i') (Φ.map α) (T.map f) :=
  (Φ.map_comp_assoc ..).symm.trans <| by
    rw [show α ≫ _ = _ from h, map_comp_assoc]; exact (congrArg _ (m.iso.hom.naturality f)).trans (Category.assoc ..).symm

theorem eq (h : Strict i i' α f) (h' : Strict i i' β g) (e : f = g) : α = β := (cancel_mono i'.hom).1 (h.trans (e ▸ h'.symm))

theorem ext (h : Strict i i' α f) (h' : Strict i i' β g) (e : ∀ n a, (f.f n).app a = (g.f n).app a) : α = β :=
  h.eq h' (HomologicalComplex.hom_ext _ _ fun n => GrMod.hom_ext (e n))

end Strict

namespace Model
variable (m : Model Φ T) (m' : Model Φ' T') (τ : T ⟶ T')

protected def id : Model (𝟭 (𝔸.Large R)) (𝟭 _) := ⟨rightUnitor _ ≪≫ (leftUnitor _).symm⟩

def comp (l : Model Ψ U) : Model (Φ ⋙ Ψ) (T ⋙ U) := ⟨isoWhiskerRight m.iso Ψ ≪≫ isoWhiskerLeft T l.iso⟩

theorem id_on (i : X ≅ (𝔸.Q R).obj K) : Model.id.on i = i := by ext; simp [on, Model.id]

theorem comp_on (l : Model Ψ U) (i : X ≅ (𝔸.Q R).obj K) : (m.comp l).on i = l.on (m.on i) := by ext; simp [on, comp]

def lift : Φ ⟶ Φ' := Localization.liftNatTrans (𝔸.LargeLocalisation R) (𝔸.null R).trW (𝔸.LargeLocalisation R ⋙ Φ) (𝔸.LargeLocalisation R ⋙ Φ') Φ Φ'
  (Quotient.natTransLift _ (m.iso.hom ≫ whiskerRight τ _ ≫ m'.iso.inv))

theorem lift_app (K) : (m.lift m' τ).app ((𝔸.Q R).obj K) = m.iso.hom.app K ≫ (𝔸'.Q R').map (τ.app K) ≫ m'.iso.inv.app K :=
  (Localization.liftNatTrans_app ..).trans ((Category.id_comp _).trans (Category.comp_id _))

theorem lift_Q (K) : (m.lift m' τ).app ((𝔸.Q R).obj K) ≫ m'.iso.hom.app K = m.iso.hom.app K ≫ (𝔸'.Q R').map (τ.app K) := by
  rw [lift_app]; simp

theorem strict (i : X ≅ (𝔸.Q R).obj K) : Strict (m.on i) (m'.on i) ((m.lift m' τ).app X) (τ.app K) :=
  ((m.lift m' τ).naturality_assoc _ _).symm.trans ((congrArg _ (m.lift_Q m' τ K)).trans (Category.assoc ..).symm)

attribute [irreducible] lift

def liftIso (e : T ≅ T') : Φ ≅ Φ' where
  hom := m.lift m' e.hom
  inv := m'.lift m e.inv
  hom_inv_id := by ext X; exact ((m.strict m' _ X.complexIso).comp (strict ..)).eq (.id _) (by simp)
  inv_hom_id := by ext X; exact ((m'.strict m _ X.complexIso).comp (strict ..)).eq (.id _) (by simp)

theorem commShift [Φ.CommShift ℤ] [Φ'.CommShift ℤ] [T.CommShift ℤ] [T'.CommShift ℤ] (h : NatTrans.CommShift m.iso.hom ℤ)
    (h' : NatTrans.CommShift m'.iso.hom ℤ) (t : NatTrans.CommShift τ ℤ) : NatTrans.CommShift (m.lift m' τ) ℤ := ⟨fun n => by
  have : NatTrans.CommShift (whiskerLeft (𝔸.Q R) (m.lift m' τ)) ℤ := by
    rw [show whiskerLeft _ (m.lift m' τ) = m.iso.hom ≫ whiskerRight τ _ ≫ m'.iso.inv from NatTrans.ext (funext (m.lift_app m' τ))]; infer_instance
  ext X
  obtain ⟨K, rfl⟩ := X.exists_Q
  have := NatTrans.shift_app_comm (whiskerLeft (𝔸.Q R) (m.lift m' τ)) n K
  rw [commShiftIso_comp_hom_app (𝔸.Q R), commShiftIso_comp_hom_app (𝔸.Q R), Category.assoc] at this
  exact (cancel_epi (Φ.map (((𝔸.Q R).commShiftIso n).hom.app K))).1 (this.trans ((m.lift m' τ).naturality_assoc _ _).symm)⟩

theorem commShift_id : NatTrans.CommShift (Model.id (𝔸 := 𝔸) (R := R)).iso.hom ℤ :=
  inferInstanceAs (NatTrans.CommShift ((rightUnitor _).hom ≫ (leftUnitor _).inv) ℤ)

end Model
end

class KeepsNull (F : GradedHomotopyCategory 𝒜 R ⥤ GradedHomotopyCategory 𝒜' R') : Prop where
  null {E} : 𝔸.null R E → 𝔸'.null R' (F.obj E)

section
variable (F F' : GradedHomotopyCategory 𝒜 R ⥤ GradedHomotopyCategory 𝒜' R') [F.CommShift ℤ] [F.IsTriangulated] [KeepsNull 𝔸 𝔸' F]
  [F'.CommShift ℤ] [F'.IsTriangulated] [KeepsNull 𝔸 𝔸' F']

def descend : 𝔸.Large R ⥤ 𝔸'.Large R' := Localization.lift (W := (𝔸.null R).trW) (F ⋙ 𝔸'.LargeLocalisation R')
  (fun _ _ _ ⟨_, _, w, t, z⟩ => (IsTri.map ⟨w, t⟩ (F ⋙ 𝔸'.LargeLocalisation R')).isIso_left.2 (isZero_Qh_iff.2 (KeepsNull.null z))) (𝔸.LargeLocalisation R)

instance : Localization.Lifting (𝔸.LargeLocalisation R) (𝔸.null R).trW (F ⋙ 𝔸'.LargeLocalisation R') (descend 𝔸 𝔸' F) := Localization.liftingLift ..

def descendIso : 𝔸.LargeLocalisation R ⋙ descend 𝔸 𝔸' F ≅ F ⋙ 𝔸'.LargeLocalisation R' := Localization.Lifting.iso _ (𝔸.null R).trW _ _

instance : (descend 𝔸 𝔸' F).CommShift ℤ := commShiftOfLocalization (𝔸.LargeLocalisation R) (𝔸.null R).trW ℤ (F ⋙ 𝔸'.LargeLocalisation R') _
instance : NatTrans.CommShift (descendIso 𝔸 𝔸' F).hom ℤ := NatTrans.commShift_iso_hom_of_localization ..
instance : (descend 𝔸 𝔸' F).IsTriangulated := isTriangulated_of_precomp_iso (descendIso 𝔸 𝔸' F)

variable {F F'}

def descendMap (τ : F ⟶ F') : descend 𝔸 𝔸' F ⟶ descend 𝔸 𝔸' F' :=
  Localization.liftNatTrans (𝔸.LargeLocalisation R) (𝔸.null R).trW _ _ _ _ (whiskerRight τ (𝔸'.LargeLocalisation R'))

@[reassoc] theorem descendMap_Qh (τ : F ⟶ F') (E) : (descendMap 𝔸 𝔸' τ).app ((𝔸.LargeLocalisation R).obj E) ≫ (descendIso 𝔸 𝔸' F').hom.app E =
    (descendIso 𝔸 𝔸' F).hom.app E ≫ (𝔸'.LargeLocalisation R').map (τ.app E) := by simp [descendMap, descendIso]

instance (τ : F ⟶ F') [NatTrans.CommShift τ ℤ] : NatTrans.CommShift (descendMap 𝔸 𝔸' τ) ℤ := ⟨fun n => by
  have : NatTrans.CommShift (whiskerLeft (𝔸.LargeLocalisation R) (descendMap 𝔸 𝔸' τ)) ℤ := by
    rw [show whiskerLeft _ (descendMap 𝔸 𝔸' τ) = (descendIso 𝔸 𝔸' F).hom ≫ whiskerRight τ _ ≫ (descendIso 𝔸 𝔸' F').inv by
      ext; simp [descendMap, descendIso]]; infer_instance
  refine Localization.natTrans_ext (𝔸.LargeLocalisation R) (𝔸.null R).trW fun K => ?_
  have := NatTrans.shift_app_comm (whiskerLeft (𝔸.LargeLocalisation R) (descendMap 𝔸 𝔸' τ)) n K
  rw [commShiftIso_comp_hom_app, commShiftIso_comp_hom_app, Category.assoc] at this
  exact (cancel_epi ((descend 𝔸 𝔸' F).map (((𝔸.LargeLocalisation R).commShiftIso n).hom.app K))).1 (this.trans (NatTrans.naturality_assoc (descendMap 𝔸 𝔸' τ) _ _).symm)⟩

def descendAdj {U : GradedHomotopyCategory 𝒜' R' ⥤ GradedHomotopyCategory 𝒜 R} [U.CommShift ℤ] [U.IsTriangulated] [KeepsNull 𝔸' 𝔸 U] (a : F ⊣ U) :
    descend 𝔸 𝔸' F ⊣ descend 𝔸' 𝔸 U :=
  letI : CatCommSq F (𝔸.LargeLocalisation R) (𝔸'.LargeLocalisation R') (descend 𝔸 𝔸' F) := ⟨(descendIso ..).symm⟩
  letI : CatCommSq U (𝔸'.LargeLocalisation R') (𝔸.LargeLocalisation R) (descend 𝔸' 𝔸 U) := ⟨(descendIso ..).symm⟩
  a.localization (𝔸.LargeLocalisation R) (𝔸.null R).trW (𝔸'.LargeLocalisation R') (𝔸'.null R').trW _ _
end

attribute [irreducible] descend

variable (T T' : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜' (ModuleCat.{0} R')) [T.Additive] [T'.Additive]

abbrev Derives := KeepsNull 𝔸 𝔸' (T.mapHomotopyCategory (.up ℤ))

theorem derives_iff : Derives 𝔸 𝔸' T ↔ ∀ K, IsZero ((𝔸.Q R).obj K) → IsZero ((𝔸'.Q R').obj ((T.mapHomologicalComplex _).obj K)) :=
  ⟨fun h _ z => isZero_Qh_iff.2 (h.null (isZero_Qh_iff.1 z)), fun h => ⟨fun {E} z => isZero_Qh_iff.1 (h E.as (isZero_Qh_iff.2 z))⟩⟩

theorem derives_of_exact [T.PreservesHomology] (h : ∀ M, 𝔸.negligible R M → 𝔸'.negligible R' (T.obj M)) : Derives 𝔸 𝔸' T :=
  (derives_iff ..).2 fun _ z => isZero_Q_iff.2 (Serre.Within.map (P := 𝔸.negligible R) (isZero_Q_iff.1 z) T h)

instance : Derives 𝔸 𝔸 (𝟭 (GrMod 𝒜 (ModuleCat.{0} R))) := ⟨id⟩

variable [Derives 𝔸 𝔸' T] [Derives 𝔸 𝔸' T']

def derive : 𝔸.Large R ⥤ 𝔸'.Large R' := descend 𝔸 𝔸' (T.mapHomotopyCategory _)

instance : (derive 𝔸 𝔸' T).CommShift ℤ := inferInstanceAs ((descend ..).CommShift ℤ)
instance : (derive 𝔸 𝔸' T).IsTriangulated := inferInstanceAs (descend ..).IsTriangulated

def deriveQ : 𝔸.Q R ⋙ derive 𝔸 𝔸' T ≅ T.mapHomologicalComplex _ ⋙ 𝔸'.Q R' :=
  Functor.associator .. ≪≫ isoWhiskerLeft _ (descendIso 𝔸 𝔸' (T.mapHomotopyCategory _)) ≪≫ (Functor.associator ..).symm ≪≫
    isoWhiskerRight (T.mapHomotopyCategoryFactors _) _ ≪≫ Functor.associator ..

instance : NatTrans.CommShift (deriveQ 𝔸 𝔸' T).hom ℤ := inferInstanceAs <| NatTrans.CommShift
  ((Functor.associator ..).hom ≫ whiskerLeft (HomotopyCategory.quotient _ _) (descendIso 𝔸 𝔸' (T.mapHomotopyCategory _)).hom ≫ (Functor.associator ..).inv ≫
    whiskerRight (T.mapHomotopyCategoryFactors _).hom _ ≫ (Functor.associator ..).hom) ℤ

def model : Model (derive 𝔸 𝔸' T) (T.mapHomologicalComplex _) := ⟨deriveQ 𝔸 𝔸' T⟩

def deriveOf : 𝔸.of R ⋙ derive 𝔸 𝔸' T ≅ T ⋙ 𝔸'.of R' :=
  isoWhiskerLeft (HomologicalComplex.single _ _ 0) (deriveQ 𝔸 𝔸' T) ≪≫ isoWhiskerRight (HomologicalComplex.singleMapHomologicalComplex T _ 0) (𝔸'.Q R')

def deriveId : derive 𝔸 𝔸 (𝟭 (GrMod 𝒜 (ModuleCat.{0} R))) ≅ 𝟭 _ := (model ..).liftIso .id (mapHomologicalComplexIdIso ..)

variable {T T'}

def deriveMap (τ : T ⟶ T') : derive 𝔸 𝔸' T ⟶ derive 𝔸 𝔸' T' := (model ..).lift (model ..) (τ.mapHomologicalComplex _)

instance (τ : T ⟶ T') : NatTrans.CommShift (deriveMap 𝔸 𝔸' τ) ℤ :=
  Model.commShift _ _ _ (inferInstanceAs (NatTrans.CommShift (deriveQ ..).hom ℤ)) (inferInstanceAs (NatTrans.CommShift (deriveQ ..).hom ℤ)) inferInstance

@[reassoc] theorem deriveMap_Q (τ : T ⟶ T') (K) : (deriveMap 𝔸 𝔸' τ).app ((𝔸.Q R).obj K) ≫ (deriveQ 𝔸 𝔸' T').hom.app K =
    (deriveQ 𝔸 𝔸' T).hom.app K ≫ (𝔸'.Q R').map ((τ.mapHomologicalComplex _).app K) := (model 𝔸 𝔸' T).lift_Q (model 𝔸 𝔸' T') ..

open HomologicalComplex in
theorem single_natural {A A' : Type*} [Category A] [Abelian A] [Category A'] [Abelian A'] {T T' : A ⥤ A'} [T.Additive] [T'.Additive] (τ : T ⟶ T') (M) :
    (τ.mapHomologicalComplex (.up ℤ)).app ((single _ _ 0).obj M) ≫ (singleMapHomologicalComplex T' _ 0).hom.app M =
      (singleMapHomologicalComplex T _ 0).hom.app M ≫ (single _ _ 0).map (τ.app M) :=
  to_single_hom_ext (by simp [single_map_f_self])

@[reassoc] theorem deriveMap_of (τ : T ⟶ T') (M) : (deriveMap 𝔸 𝔸' τ).app ((𝔸.of R).obj M) ≫ (deriveOf 𝔸 𝔸' T').hom.app M =
    (deriveOf 𝔸 𝔸' T).hom.app M ≫ (𝔸'.of R').map (τ.app M) := (deriveMap_Q_assoc ..).trans <|
  (congrArg _ (((𝔸'.Q R').map_comp ..).symm.trans (((𝔸'.Q R').congr_map (single_natural τ M)).trans ((𝔸'.Q R').map_comp ..)))).trans (Category.assoc ..).symm

@[simps] def deriveIso (e : T ≅ T') : derive 𝔸 𝔸' T ≅ derive 𝔸 𝔸' T' :=
  { (model 𝔸 𝔸' T).liftIso (model 𝔸 𝔸' T') (NatIso.mapHomologicalComplex e _) with hom := deriveMap 𝔸 𝔸' e.hom, inv := deriveMap 𝔸 𝔸' e.inv }

def deriveComp {U : GrMod 𝒜' (ModuleCat.{0} R') ⥤ GrMod 𝒜'' (ModuleCat.{0} R'')} [U.Additive] [Derives 𝔸' 𝔸'' U]
    {V : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜'' (ModuleCat.{0} R'')} [V.Additive] [Derives 𝔸 𝔸'' V] (e : T ⋙ U ≅ V) :
    derive 𝔸 𝔸' T ⋙ derive 𝔸' 𝔸'' U ≅ derive 𝔸 𝔸'' V := ((model 𝔸 𝔸' T).comp (model 𝔸' 𝔸'' U)).liftIso (model 𝔸 𝔸'' V) (NatIso.mapHomologicalComplex e _)

def deriveAdj {U : GrMod 𝒜' (ModuleCat.{0} R') ⥤ GrMod 𝒜 (ModuleCat.{0} R)} [U.Additive] [Derives 𝔸' 𝔸 U] (a : T ⊣ U) :
    derive 𝔸 𝔸' T ⊣ derive 𝔸' 𝔸 U :=
  let t := model 𝔸 𝔸' T
  let u := model 𝔸' 𝔸 U
  let η := Model.id.lift (t.comp u) (a.unit.mapHomologicalComplex _)
  let ε := (u.comp t).lift .id (a.counit.mapHomologicalComplex _)
  have h {X K} (i : X ≅ (𝔸.Q R).obj K) : Strict i (u.on (t.on i)) (η.app X) ((a.unit.mapHomologicalComplex _).app K) := by
    simpa only [Model.id_on, Model.comp_on] using Model.id.strict (t.comp u) (a.unit.mapHomologicalComplex _) i
  have k {X K} (i : X ≅ (𝔸'.Q R').obj K) : Strict (t.on (u.on i)) i (ε.app X) ((a.counit.mapHomologicalComplex _).app K) := by
    simpa only [Model.id_on, Model.comp_on] using (u.comp t).strict .id (a.counit.mapHomologicalComplex _) i
  ⟨η, ε, fun X => (((h X.complexIso).map t).comp (k _)).eq (.id _) (HomologicalComplex.hom_ext _ _ fun _ => a.left_triangle_components _),
    fun X => ((h (u.on X.complexIso)).comp ((k X.complexIso).map u)).eq (.id _) (HomologicalComplex.hom_ext _ _ fun n => a.right_triangle_components (X.cx.X n))⟩

end RamanujanBound.Axes
