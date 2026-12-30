import Gln.Reciprocity.AllWeights.HomologicalAlgebra.CohomologyWithOperators.FunctorIsogenies
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.ProjectiveResolutions
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.AdicCompletion
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PoincareLemma.ChangeOfCategory

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory CategoryTheory.Abelian PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.CoefA

variable {C C' C'' : Type 1} [Category.{0} C] [Category.{0} C'] [Category.{0} C''] {q : ℕ}

def po {P X Y : Fab C} (x : Ext.{2} P X q) (u : X ⟶ Y) : Ext.{2} P Y q := x.comp (Ext.mk₀ u) (add_zero q)

def rz (G : C' ⥤ C) {Y : Fab C} (x : Ext.{2} (ZZ C) Y q) : Ext.{2} (ZZ C') (G ⋙ Y) q := extWhiskerHom G x

theorem extPostcomp_extPostcomp {P X Y Z : Fab C} (x : Ext.{2} P X q) (u : X ⟶ Y) (v : Y ⟶ Z) : po (po x u) v = po x (u ≫ v) :=
  post_post x u v

theorem extPostcomp_id {P X : Fab C} (x : Ext.{2} P X q) : po x (𝟙 X) = x := Ext.comp_mk₀_id x

theorem extPostcomp_bijective {P X Y : Fab C} (u : X ⟶ Y) (h : ∀ c, Function.Bijective (u.app c)) :
    Function.Bijective fun x : Ext.{2} P X q => po x u := by
  have : ∀ c, IsIso (u.app c) := fun c => (ConcreteCategory.isIso_iff_bijective _).2 (h c)
  have := NatIso.isIso_of_isIso_app u
  refine Function.bijective_iff_has_inverse.2 ⟨fun y => po y (inv u), fun x => ?_, fun y => ?_⟩
  · change po (po x u) (inv u) = x
    rw [extPostcomp_extPostcomp, IsIso.hom_inv_id, extPostcomp_id]
  · change po (po y (inv u)) u = y
    rw [extPostcomp_extPostcomp, IsIso.inv_hom_id, extPostcomp_id]

theorem extRestrict_extPostcomp (G : C' ⥤ C) {X Y : Fab C} (x : Ext.{2} (ZZ C) X q) (u : X ⟶ Y) :
    rz G (po x u) = po (rz G x) (Functor.whiskerLeft G u) := extWhiskerHom_postcomp G x u

theorem extRestrict_extRestrict (G : C' ⥤ C) (G' : C'' ⥤ C') {Y : Fab C} (x : Ext.{2} (ZZ C) Y q) : rz G' (rz G x) = rz (G' ⋙ G) x :=
  (extRestrict_comp G G' q _ x).symm

theorem extRestrict_id {Y : Fab C} (x : Ext.{2} (ZZ C) Y q) : rz (𝟭 C) x = x := extRestrict_id₂ q _ x

theorem whiskerRight_constantInt {G₁ G₂ : C' ⥤ C} (τ : G₁ ⟶ G₂) : Functor.whiskerRight τ (ZZ C) = 𝟙 (ZZ C') :=
  NatTrans.ext (funext fun _ => (CategoryTheory.uliftFunctor.{1} ⋙ AddCommGrpCat.free).map_id PUnit)

theorem ext_whiskerRight_constantInt_comp {G₁ G₂ : C' ⥤ C} (τ : G₁ ⟶ G₂) {Y : Fab C'} (x : Ext.{2} (G₂ ⋙ ZZ C) Y q) :
    (Ext.mk₀ (Functor.whiskerRight τ (ZZ C))).comp x (zero_add q) = x :=
  (congrArg (fun t : G₁ ⋙ ZZ C ⟶ G₂ ⋙ ZZ C => (Ext.mk₀ t).comp x (zero_add q)) (whiskerRight_constantInt τ)).trans (Ext.mk₀_id_comp x)

theorem extPostcomp_extRestrict_whiskerRight {G₁ G₂ : C' ⥤ C} (τ : G₁ ⟶ G₂) {Y : Fab C} (x : Ext.{2} (ZZ C) Y q) :
    po (rz G₁ x) (Functor.whiskerRight τ Y) = rz G₂ x :=
  (CrystallinePoincareLemma.CrystallineGluing.ext_nat τ q x).trans (ext_whiskerRight_constantInt_comp τ _)

theorem square (G : C' ⥤ C) (T : C ⥤ C) (T' : C' ⥤ C') (κ : G ⋙ T ⟶ T' ⋙ G) {E : Fab C} {E' : Fab C'} (a : T ⋙ E ⟶ E)
    (a' : T' ⋙ E' ⟶ E') (u : G ⋙ E ⟶ E')
    (h : ∀ c, a.app (G.obj c) ≫ u.app c = E.map (κ.app c) ≫ u.app (T'.obj c) ≫ a'.app c) (x : Ext.{2} (ZZ C) E q) :
    po (rz G (po (rz T x) a)) u = po (rz T' (po (rz G x) u)) a' := by
  rw [extRestrict_extPostcomp, extRestrict_extPostcomp, extPostcomp_extPostcomp, extPostcomp_extPostcomp, extRestrict_extRestrict, extRestrict_extRestrict, ← extPostcomp_extRestrict_whiskerRight κ]
  exact (congrArg (po (rz (G ⋙ T) x)) (NatTrans.ext (funext h))).trans (extPostcomp_extPostcomp _ _ _).symm

theorem square' (T : C ⥤ C) {E E' : Fab C} (a : T ⋙ E ⟶ E) (a' : T ⋙ E' ⟶ E') (u : E ⟶ E')
    (h : a ≫ u = Functor.whiskerLeft T u ≫ a') (x : Ext.{2} (ZZ C) E q) : po (po (rz T x) a) u = po (rz T (po x u)) a' := by
  rw [extRestrict_extPostcomp, extPostcomp_extPostcomp, extPostcomp_extPostcomp, h]

theorem extRestrict_extPostcomp_of_unit {L : C ⥤ C'} {G : C' ⥤ C} (η : 𝟭 C ⟶ L ⋙ G) {E : Fab C} {E' : Fab C'} (u : G ⋙ E ⟶ E') (v : E ⟶ L ⋙ E')
    (h : ∀ c, E.map (η.app c) ≫ u.app (L.obj c) = v.app c) (x : Ext.{2} (ZZ C) E q) : rz L (po (rz G x) u) = po x v := by
  rw [extRestrict_extPostcomp, extRestrict_extRestrict, ← extPostcomp_extRestrict_whiskerRight η, extRestrict_id]
  exact (extPostcomp_extPostcomp _ _ _).trans (congrArg (po x) (NatTrans.ext (funext h)))

variable {R : Type} [CommRing R]

theorem extRestrict_bijective_of_adjunction {L : C ⥤ C'} {G : C' ⥤ C} (adj : L ⊣ G) (F : C' ⥤ ModuleCat.{0} R) :
    Function.Bijective fun x : Ext.{2} (ZZ C') ((ab R).obj F) q => rz L x := by
  have h := PerfectRingCohomology.adj C C' L G adj (ZZ C) R F q
  have e : (fun x : FunctorExtGroup (G ⋙ ZZ C) F q => FunctorExtGroup.pb (P' := ZZ C) (P := L ⋙ G ⋙ ZZ C) (Functor.whiskerRight adj.unit (ZZ C)) (FunctorExtGroup.res L x)) =
      fun x : Ext.{2} (ZZ C') ((ab R).obj F) q => rz L x := funext fun x => ext_whiskerRight_constantInt_comp adj.unit (rz L x)
  rw [e] at h
  exact h

theorem bijective_of_adj {F : C ⥤ ModuleCat.{0} R} {F' : C' ⥤ ModuleCat.{0} R} {L : C ⥤ C'} {G : C' ⥤ C} (adj : L ⊣ G)
    (u : G ⋙ (ab R).obj F ⟶ (ab R).obj F')
    (bij : ∀ c, Function.Bijective (((ab R).obj F).map (adj.unit.app c) ≫ u.app (L.obj c))) :
    Function.Bijective fun x : Ext.{2} (ZZ C) ((ab R).obj F) q => po (rz G x) u := by
  let v₁ : (ab R).obj F ⟶ L ⋙ G ⋙ (ab R).obj F := Functor.whiskerRight adj.unit ((ab R).obj F)
  refine (Function.Bijective.of_comp_iff' (extRestrict_bijective_of_adjunction adj F') _).1 ?_
  have e := funext (extRestrict_extPostcomp_of_unit (q := q) adj.unit u (v₁ ≫ Functor.whiskerLeft L u) fun _ => rfl)
  have h := extPostcomp_bijective (q := q) (P := ZZ C) (v₁ ≫ Functor.whiskerLeft L u) bij
  rw [← e] at h
  exact h

theorem map_map {P : Fab C} {F F' F'' : C ⥤ ModuleCat.{0} R} (u : F ⟶ F') (v : F' ⟶ F'') (x : FunctorExtGroup P F q) :
    FunctorExtGroup.map v (FunctorExtGroup.map u x) = FunctorExtGroup.map (u ≫ v) x := (FunctorExtGroup.mapA_comp u v x).symm

theorem isogeny {P : Fab C} {F F' : C ⥤ ModuleCat.{0} R} (u : F ⟶ F') (a : R) (inj : ∀ c x, (u.app c).hom x = 0 → a • x = 0)
    (surj : ∀ c y, ∃ x, (u.app c).hom x = a • y) :
    (∀ x : FunctorExtGroup P F q, FunctorExtGroup.map u x = 0 → (a * a) • x = 0) ∧ ∀ y : FunctorExtGroup P F' q, ∃ x, FunctorExtGroup.map u x = (a * a) • y := by
  obtain ⟨r, h₁, h₂⟩ := exists_inv u a inj surj
  refine ⟨fun x hx => ?_, fun y => ⟨FunctorExtGroup.map r y, ?_⟩⟩
  · rw [FunctorExtGroup.smul_def, ← h₁, ← map_map, hx, map_zero]
  · rw [map_map, h₂, ← FunctorExtGroup.smul_def]

theorem sum_comp {ι : Type} [Fintype ι] {P : Fab C} {F F' : C ⥤ ModuleCat.{0} R} (φ : ι → (F ⟶ F')) (r : ι → (F' ⟶ F)) (a : R)
    (h : ∀ c x, ∑ j, (r j).app c ((φ j).app c x) = a • x) (x : FunctorExtGroup P F q) : ∑ j, FunctorExtGroup.map (r j) (FunctorExtGroup.map (φ j) x) = a • x := by
  rw [FunctorExtGroup.smul_def, ← sum_eq φ r a h, FunctorExtGroup.map_sum']
  exact Finset.sum_congr rfl fun j _ => map_map _ _ _

theorem elements_bijective {h h' : C ⥤ Type} (f : h ⟶ h') (bij : ∀ c, Function.Bijective (f.app c)) (F : C ⥤ ModuleCat.{0} R) :
    Function.Bijective fun x : FunctorExtGroup (ZZ h'.Elements) (CategoryOfElements.π h' ⋙ F) q =>
      FunctorExtGroup.map (P := ZZ h.Elements) (𝟙 (CategoryOfElements.π h ⋙ F)) (FunctorExtGroup.res (NatTrans.mapElements f) (P := ZZ h'.Elements) x) := by
  have := isEquivalence_mapElements f bij
  have b : Function.Bijective (FunctorExtGroup.map (P := ZZ h.Elements) (q := q) (𝟙 (CategoryOfElements.π h ⋙ F))) :=
    Function.bijective_iff_has_inverse.2 ⟨id, fun x => FunctorExtGroup.mapA_id x, fun x => FunctorExtGroup.mapA_id x⟩
  exact b.comp (PerfectRingCohomology.eqv _ _ (NatTrans.mapElements f) (ZZ h'.Elements) R (CategoryOfElements.π h' ⋙ F) q)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.CoefA
