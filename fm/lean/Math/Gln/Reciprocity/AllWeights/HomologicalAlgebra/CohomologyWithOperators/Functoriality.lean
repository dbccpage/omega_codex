import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.CohomologyWithOperators
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.TateSenTheory.IsogenySumTwist
import Gln.Reciprocity.AllWeights.HomologicalAlgebra.CohomologyWithOperators.SemilinearOperators
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PoincareLemma.ChangeOfCategory

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

variable {X X' : Site p}

theorem Coef.Map.lin_act {K : Coef X} {K' : Coef X'} (m : K.Map K') (q : ℕ) (g : Γ p) (x : (K.H q).X) :
    m.lin q ((K.H q).act g x) = (K'.H q).act g (m.lin q x) :=
  CoefA.lin_act m.G (X.tw g) (X'.tw g) (m.κ g) K.F K'.F (K.a g) (K.nat g) (K'.a g) (K'.nat g) m.u (m.comm g) q x

def Coef.Map.H {K : Coef X} {K' : Coef X'} (m : K.Map K') (q : ℕ) : (K.H q).Hom (K'.H q) := ⟨m.lin q, m.lin_act q⟩

theorem Coef.Hom.map_act {K K' : Coef X} (m : K.Hom K') (q : ℕ) (g : Γ p) (x : (K.H q).X) :
    FunctorExtGroup.map (P := ZZ X.C) m.u ((K.H q).act g x) = (K'.H q).act g (FunctorExtGroup.map (P := ZZ X.C) m.u x) :=
  CoefA.map_act (X.tw g) K.F K'.F (K.a g) (K.nat g) (K'.a g) (K'.nat g) m.u (m.comm g) q x

def Coef.Hom.H {K K' : Coef X} (m : K.Hom K') (q : ℕ) : (K.H q).Hom (K'.H q) := ⟨FunctorExtGroup.map (P := ZZ X.C) m.u, m.map_act q⟩

def Coef.Hom.on {K K' : Coef (testObjectSite p)} (m : K.Hom K') (P : Pts p) : (K.on P).Hom (K'.on P) where
  u := Functor.whiskerLeft _ m.u
  comm g c x := m.comm g c.1 x

theorem bijective_of_adj {C C' : Type 1} [Category.{0} C] [Category.{0} C'] {R : Type} [CommRing R] {F : C ⥤ ModuleCat.{0} R}
    {F' : C' ⥤ ModuleCat.{0} R} {L : C ⥤ C'} {G : C' ⥤ C} (adj : L ⊣ G) (u : G ⋙ F ⟶ F')
    (bij : ∀ c, Function.Bijective fun x : F.obj c => u.app (L.obj c) (F.map (adj.unit.app c) x)) (q : ℕ) :
    Function.Bijective fun x : FunctorExtGroup (ZZ C) F q => FunctorExtGroup.map (P := ZZ C') u (FunctorExtGroup.res G (P := ZZ C) x) :=
  CoefA.lin_bijective adj u bij q

theorem Coef.Hom.isoUp {K K' : Coef X} (m : K.Hom K') {e : ℕ} (h : ∀ c, DeRhamComparison.IsoUp p e (m.u.app c).hom) (q : ℕ) :
    DeRhamComparison.IsoUp p (2 * e) (m.H q).f := by
  have k := CoefA.isogeny (P := ZZ X.C) (q := q) m.u ((p : Ainf p) ^ e) (fun c => (h c).1) fun c => (h c).2
  rw [← pow_add, ← two_mul] at k
  exact k

theorem Coef.Hom.sum_comp {ι : Type} [Fintype ι] {K K' : Coef X} (φ : ι → K.Hom K') (r : ι → K'.Hom K) (a : Ainf p)
    (h : ∀ c x, ∑ j, (r j).u.app c ((φ j).u.app c x) = a • x) (q : ℕ) (x : (K.H q).X) :
    ∑ j, ((r j).H q).f (((φ j).H q).f x) = a • x :=
  CoefA.sum_comp (P := ZZ X.C) (fun j => (φ j).u) (fun j => (r j).u) a h x

theorem Coef.twist_act (K : Coef X) (j : ℤ) (q : ℕ) (g : Γ p) (x : (K.H q).X) :
    ((K.twist j).H q).act g x = (AinfSetting p).c g j • (K.H q).act g x :=
  CoefA.smul_act (X.tw g) K.F (K.a g) (K.nat g) ((K.twist j).a g) ((K.twist j).nat g) ((AinfSetting p).c g j) (fun _ _ => rfl) q x

theorem hasTwist_twist {K : ℕ → Coef X} {i : ℤ} {q : ℕ} (h : HasTwist i fun n => (K n).H q) (j : ℤ) :
    HasTwist (i + j) fun n => ((K n).twist j).H q :=
  (h.twist j).map (fun n => ⟨LinearMap.id (M := ((K n).H q).X), fun g x => ((K n).twist_act j q g x).symm⟩)
    ⟨0, fun _ => isoUp_of_bijective Function.bijective_id⟩

def Pts.Hom.res {P Q : Pts p} (v : P.Hom Q) (K : Coef (testObjectSite p)) : (K.on Q).Map (K.on P) where
  G := NatTrans.mapElements v.f
  u := 𝟙 (CategoryOfElements.π P.h ⋙ K.F)
  κ g :=
    { app c := ⟨𝟙 (c.1.tw g), (Q.h.map_id_apply _ _).trans (v.t g c.1 c.2).symm⟩
      naturality _ _ _ := CategoryTheory.Functor.Elements.hom_ext rfl }
  comm g c x := congrArg (K.a g c.1) (K.F.map_id_apply _ x).symm

theorem Pts.Hom.bijective {P Q : Pts p} (v : P.Hom Q) (bij : ∀ c, Function.Bijective (v.f.app c)) (K : Coef (testObjectSite p)) (q : ℕ) :
    Function.Bijective ((v.res K).H q).f :=
  CoefA.elements_bijective v.f bij K.F

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
