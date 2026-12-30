import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.ProjectiveResolutions
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.AdicCompletion

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

namespace Edge

open CategoryTheory.Abelian

variable {C : Type 1} [Category.{0} C] {S : Type} [CommRing S]

def post {P : Fab C} {F F' : C ⥤ ModuleCat.{0} S} (e : (ab S).obj F ⟶ (ab S).obj F') {q : ℕ} (x : FunctorExtGroup P F q) :
    FunctorExtGroup P F' q := Ext.comp (X := P) x (Ext.mk₀ e) (add_zero q)

theorem post_pre {P P' : Fab C} {F F' : C ⥤ ModuleCat.{0} S} (e : (ab S).obj F ⟶ (ab S).obj F') {a q n : ℕ}
    (c : Ext.{2} P' P a) (hn : a + q = n) (x : FunctorExtGroup P F q) : post e (FunctorExtGroup.pre c hn x) = FunctorExtGroup.pre c hn (post e x) :=
  Ext.comp_assoc_of_third_deg_zero c x _ hn

theorem hom_post {P : Fab C} {F F' : C ⥤ ModuleCat.{0} S} (e : (ab S).obj F ⟶ (ab S).obj F') (x : FunctorExtGroup P F 0) :
    FunctorExtGroup.hom (post e x) = FunctorExtGroup.hom x ≫ e := by
  obtain ⟨u, rfl⟩ := FunctorExtGroup.hom.symm.surjective x
  rw [AddEquiv.apply_symm_apply, ← AddEquiv.eq_symm_apply]
  exact Ext.mk₀_comp_mk₀ _ _

theorem ev_post {h : C ⥤ Type 1} {F F' : C ⥤ ModuleCat.{0} S} (e : (ab S).obj F ⟶ (ab S).obj F') (c : C)
    (y : h.obj c) (x : FunctorExtGroup (Z1.obj h) F 0) :
    FunctorExtGroup.ev c y (post e x) = ULift.down (e.app c (ULift.up (FunctorExtGroup.ev c y x))) :=
  congrArg (fun u : Z1.obj h ⟶ (ab S).obj F' => ULift.down (u.app c (FreeAbelianGroup.of y))) (hom_post e x)

theorem post_edge (r : Res C) {F F' : C ⥤ ModuleCat.{0} S} (e : (ab S).obj F ⟶ (ab S).obj F') (q : ℕ)
    (z : ((r.resolutionCouple F).row 0).Z q) (z' : ((r.resolutionCouple F').row 0).Z q) (h : post (P := r.X q) e z.1 = z'.1) :
    post (P := r.Z 0) e ((r.resolutionCouple F).edge q (((r.resolutionCouple F).row 0).cl q z)) =
      (r.resolutionCouple F').edge q (((r.resolutionCouple F').row 0).cl q z') := by
  obtain ⟨a, rfl⟩ := ((r.resolutionCouple F).cyc q).surjective z
  obtain ⟨a', rfl⟩ := ((r.resolutionCouple F').cyc q).surjective z'
  have k : post (P := r.Z q) e a = a' :=
    (r.resolutionCouple F').inj q ((post_pre e (Ext.mk₀ (r.π q)) (zero_add 0) a).symm.trans h)
  refine (congrArg (post (P := r.Z 0) e) (((r.resolutionCouple F).edge_cl q a).trans (r.D_eq F q 0 q _ a))).trans ?_
  refine Eq.trans ?_ (((r.resolutionCouple F').edge_cl q a').trans (r.D_eq F' q 0 q _ a')).symm
  exact (post_pre e _ _ a).trans (congrArg _ k)

variable (F : C ⥤ ModuleCat.{0} S) (G : C ⥤ C) {h : C ⥤ Type} (u : h ⟶ ptF C)
  (hu : ∀ c, Function.Surjective (u.app c)) (t : h ⟶ G ⋙ h)

theorem square : u ≫ (𝟙 (ptF C) : ptF C ⟶ G ⋙ ptF C) = t ≫ G.whiskerLeft u := by
  ext c y; rfl

def change : Couple.Hom (RingHom.id S) ((nerve u hu).resolutionCouple F) ((nerve u hu).resolutionCouple (G ⋙ F)) :=
  ((nerve u hu).resolutionCoupleRestrict G F).comp ((nerveResolutionHom Φ₀ u hu u hu G t (𝟙 (ptF C)) (square G u t)).resolutionCouplePullback (G ⋙ F))

theorem change_e (q : ℕ) (x : FunctorExtGroup (FreeAbelianFunctor.obj (ptF C)) F q) : (change F G u hu t).e q 0 x = FunctorExtGroup.res G x :=
  (congrArg (fun v : FreeAbelianFunctor.obj (ptF C) ⟶ FreeAbelianFunctor.obj (ptF C) => FunctorExtGroup.pb (F := G ⋙ F) v (FunctorExtGroup.res G x))
    (FreeAbelianFunctor.map_id (ptF C))).trans (FunctorExtGroup.pullback_id₂ (P := FreeAbelianFunctor.obj (ptF C)) (F := G ⋙ F) (FunctorExtGroup.res G x))

theorem change_ev (q : ℕ) (x : FunctorExtGroup (Z1.obj (cechNerveTuples u q ⋙ uliftFunctor.{1})) F 0) (c : C) (y : (cechNerveTuples u q).obj c) :
    FunctorExtGroup.ev (h := cechNerveTuples u q ⋙ uliftFunctor.{1}) (F := G ⋙ F) c ⟨y⟩ ((change F G u hu t).f 0 q x) =
      FunctorExtGroup.ev (h := cechNerveTuples u q ⋙ uliftFunctor.{1}) (F := F) (G.obj c)
        ⟨(cechNerveMap u u G t (𝟙 (ptF C)) (square G u t) q).app c y⟩ x :=
  (FunctorExtGroup.functorExtGroup_eval_pullback (h := G ⋙ cechNerveTuples u q ⋙ uliftFunctor.{1}) (h' := cechNerveTuples u q ⋙ uliftFunctor.{1}) (F := G ⋙ F)
    (Functor.whiskerRight (cechNerveMap u u G t (𝟙 (ptF C)) (square G u t) q) uliftFunctor.{1}) c ⟨y⟩
    (FunctorExtGroup.res G x)).trans (FunctorExtGroup.ev_res (h := cechNerveTuples u q ⋙ uliftFunctor.{1}) G c _ x)

end Edge

theorem pull_edge {C : Type 1} [Category.{0} C] {S : Type} [CommRing S] (F : C ⥤ ModuleCat.{0} S) (G : C ⥤ C)
    (e : G ⋙ (ab S).obj F ⟶ (ab S).obj F) {h : C ⥤ Type} (u : h ⟶ ptF C) (hu : ∀ c, Function.Surjective (u.app c)) (t : h ⟶ G ⋙ h)
    (q : ℕ) (z z' : (((nerve u hu).resolutionCouple F).row 0).Z q)
    (eq : ∀ (c : C) (y : (cechNerveTuples u q).obj c) (y' : (cechNerveTuples u q).obj (G.obj c)), (∀ i, y'.1 i = t.app c (y.1 i)) →
      e.app c ⟨FunctorExtGroup.ev (h := cechNerveTuples u q ⋙ uliftFunctor.{1}) (F := F) (G.obj c) ⟨y'⟩ z.1⟩ =
        ⟨FunctorExtGroup.ev (h := cechNerveTuples u q ⋙ uliftFunctor.{1}) (F := F) c ⟨y⟩ z'.1⟩) :
    pull G e q (((nerve u hu).resolutionCouple F).edge q ((((nerve u hu).resolutionCouple F).row 0).cl q z)) =
      ((nerve u hu).resolutionCouple F).edge q ((((nerve u hu).resolutionCouple F).row 0).cl q z') := by
  refine Eq.trans ?_ (Edge.post_edge (nerve u hu) (F := G ⋙ F) e q (((Edge.change F G u hu t).row 0).z q z) z' ?_)
  · exact congrArg (Edge.post (P := FreeAbelianFunctor.obj (ptF C)) (F := G ⋙ F) e)
      ((Edge.change_e F G u hu t q _).symm.trans ((Edge.change F G u hu t).edge q _))
  · refine FunctorExtGroup.ev_ext (h := cechNerveTuples u q ⋙ uliftFunctor.{1}) fun c y => ?_
    refine (Edge.ev_post (h := cechNerveTuples u q ⋙ uliftFunctor.{1}) (F := G ⋙ F) e c y _).trans ?_
    refine (congrArg (fun w => ULift.down (e.app c (ULift.up w))) (Edge.change_ev F G u hu t q z.1 c y.down)).trans ?_
    exact congrArg ULift.down (eq c y.down _ fun _ => rfl)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
