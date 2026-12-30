import Gln.Reciprocity.AllWeights.HomologicalAlgebra.CohomologyWithOperators.ChangeOfCoefficients

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory CategoryTheory.Abelian PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.CoefA

variable {C C' : Type 1} [Category.{0} C] [Category.{0} C'] {R : Type} [CommRing R] {σ : R →+* R}

def act (T : C ⥤ C) (F : C ⥤ ModuleCat.{0} R) (a : ∀ c, (T ⋙ F).obj c →ₛₗ[σ] F.obj c)
    (n : ∀ {c c'} (u : c ⟶ c') x, a c' ((T ⋙ F).map u x) = F.map u (a c x)) (q : ℕ) : FunctorExtGroup (ZZ C) F q →ₛₗ[σ] FunctorExtGroup (ZZ C) F q :=
  (FunctorExtGroup.semilinearMap₂ (P := ZZ C) _ (semiMk_semi a n)).comp (FunctorExtGroup.res T (P := ZZ C) (F := F) (q := q))

def lin (G : C' ⥤ C) (F : C ⥤ ModuleCat.{0} R) (F' : C' ⥤ ModuleCat.{0} R) (u : G ⋙ F ⟶ F') (q : ℕ) :
    FunctorExtGroup (ZZ C) F q →ₗ[R] FunctorExtGroup (ZZ C') F' q :=
  (FunctorExtGroup.map (P := ZZ C') u).comp (FunctorExtGroup.res G (P := ZZ C) (F := F) (q := q))

theorem lin_act (G : C' ⥤ C) (T : C ⥤ C) (T' : C' ⥤ C') (κ : G ⋙ T ⟶ T' ⋙ G) (F : C ⥤ ModuleCat.{0} R) (F' : C' ⥤ ModuleCat.{0} R)
    (a : ∀ c, (T ⋙ F).obj c →ₛₗ[σ] F.obj c) (n : ∀ {c c'} (u : c ⟶ c') x, a c' ((T ⋙ F).map u x) = F.map u (a c x))
    (a' : ∀ c, (T' ⋙ F').obj c →ₛₗ[σ] F'.obj c) (n' : ∀ {c c'} (u : c ⟶ c') x, a' c' ((T' ⋙ F').map u x) = F'.map u (a' c x))
    (u : G ⋙ F ⟶ F') (h : ∀ c (x : F.obj (T.obj (G.obj c))), u.app c (a (G.obj c) x) = a' c (u.app (T'.obj c) (F.map (κ.app c) x)))
    (q : ℕ) (x : FunctorExtGroup (ZZ C) F q) : lin G F F' u q (act T F a n q x) = act T' F' a' n' q (lin G F F' u q x) :=
  square (q := q) G T T' κ (E := (ab R).obj F) (E' := (ab R).obj F') (semiMk a n) (semiMk a' n') ((ab R).map u)
    (fun c => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun y => congrArg ULift.up (h c y.down))) x

theorem map_act (T : C ⥤ C) (F F' : C ⥤ ModuleCat.{0} R)
    (a : ∀ c, (T ⋙ F).obj c →ₛₗ[σ] F.obj c) (n : ∀ {c c'} (u : c ⟶ c') x, a c' ((T ⋙ F).map u x) = F.map u (a c x))
    (a' : ∀ c, (T ⋙ F').obj c →ₛₗ[σ] F'.obj c) (n' : ∀ {c c'} (u : c ⟶ c') x, a' c' ((T ⋙ F').map u x) = F'.map u (a' c x))
    (u : F ⟶ F') (h : ∀ c x, u.app c (a c x) = a' c (u.app (T.obj c) x)) (q : ℕ) (x : FunctorExtGroup (ZZ C) F q) :
    FunctorExtGroup.map u (act T F a n q x) = act T F' a' n' q (FunctorExtGroup.map u x) :=
  square' (q := q) T (E := (ab R).obj F) (E' := (ab R).obj F') (semiMk a n) (semiMk a' n') ((ab R).map u)
    (NatTrans.ext (funext fun c => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun y => congrArg ULift.up (h c y.down)))) x

theorem smul_act (T : C ⥤ C) (F : C ⥤ ModuleCat.{0} R)
    (a : ∀ c, (T ⋙ F).obj c →ₛₗ[σ] F.obj c) (n : ∀ {c c'} (u : c ⟶ c') x, a c' ((T ⋙ F).map u x) = F.map u (a c x))
    (a' : ∀ c, (T ⋙ F).obj c →ₛₗ[σ] F.obj c) (n' : ∀ {c c'} (u : c ⟶ c') x, a' c' ((T ⋙ F).map u x) = F.map u (a' c x))
    (r : R) (h : ∀ c x, a' c x = r • a c x) (q : ℕ) (x : FunctorExtGroup (ZZ C) F q) : act T F a' n' q x = r • act T F a n q x := by
  have e : semiMk a' n' = semiMk a n ≫ (ab R).map (r • 𝟙 F) :=
    NatTrans.ext (funext fun c => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun y => congrArg ULift.up (h c y.down)))
  exact (congrArg (po (q := q) (rz T (Y := (ab R).obj F) x)) e).trans (extPostcomp_extPostcomp _ _ _).symm

theorem lin_bijective {F : C ⥤ ModuleCat.{0} R} {F' : C' ⥤ ModuleCat.{0} R} {L : C ⥤ C'} {G : C' ⥤ C} (adj : L ⊣ G) (u : G ⋙ F ⟶ F')
    (bij : ∀ c, Function.Bijective fun x : F.obj c => u.app (L.obj c) (F.map (adj.unit.app c) x)) (q : ℕ) :
    Function.Bijective fun x : FunctorExtGroup (ZZ C) F q => FunctorExtGroup.map (P := ZZ C') u (FunctorExtGroup.res G (P := ZZ C) x) :=
  bijective_of_adj (q := q) adj ((ab R).map u) fun c => Equiv.ulift.symm.bijective.comp ((bij c).comp Equiv.ulift.bijective)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.CoefA
