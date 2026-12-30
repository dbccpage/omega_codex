import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.CohomologyWithOperators
import Gln.Reciprocity.AllWeights.HomologicalAlgebra.CohomologyWithOperators.Subquotients

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

variable {X : Site p}

def Coef.bar (K : Coef X) : DeRhamComparison.Cx.{1} (AinfSetting p) where
  X q := { X := (barCochainComplex K.F).X q, act g := (barMap (X.tw g) (K.a g) (K.nat g)).f q }
  d q := ⟨(barCochainComplex K.F).d q, fun g x => ((barMap (X.tw g) (K.a g) (K.nat g)).comm q x).symm⟩
  dd := (barCochainComplex K.F).dd

def Coef.Sub.barCochainSubmodule {K : Coef X} (U : K.Sub) (q : ℕ) : Submodule (Ainf p) (K.bar.X q).X :=
  Submodule.pi Set.univ fun s : Fin (q + 1) ⥤ X.C => U.W (s.obj (Fin.last q))

theorem Bar.d_apply {C : Type 1} [Category.{0} C] {R : Type} [CommRing R] (F : C ⥤ ModuleCat.{0} R) (q : ℕ)
    (x : ∀ s : Fin (q + 1) ⥤ C, F.obj (s.obj (Fin.last q))) (s : Fin (q + 2) ⥤ C) :
    (barCochainComplex F).d q x s = ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) • barCochainFace F q i x s :=
  (congrFun (PerfectRingCohomology.Cx.alt_d (barCochainFace F) (barCochainFace_barCochainFace F) q x) s).trans (Finset.sum_apply _ _ _)

theorem Bar.face_mem {K : Coef X} (U : K.Sub) (q : ℕ) (x : (K.bar.X q).X) (hx : x ∈ U.barCochainSubmodule q) (i : Fin (q + 2))
    (s : Fin (q + 2) ⥤ X.C) : barCochainFace K.F q i x s ∈ U.W (s.obj (Fin.last (q + 1))) :=
  U.map (s.map (homOfLE (Fin.le_last (i.succAbove (Fin.last q))))) (x (fc (cf i) ⋙ s)) (hx (fc (cf i) ⋙ s) trivial)

theorem Coef.Sub.barCochainSubmodule_stable {K : Coef X} (U : K.Sub) (q : ℕ) : (K.bar.X q).Stable (U.barCochainSubmodule q) := fun g x hx s _ =>
  U.act g (s.obj (Fin.last q)) (x (s ⋙ X.tw g)) (hx (s ⋙ X.tw g) trivial)

theorem Coef.Sub.d_mem_barCochainSubmodule {K : Coef X} (U : K.Sub) (q : ℕ) : ∀ x ∈ U.barCochainSubmodule q, (K.bar.d q).f x ∈ U.barCochainSubmodule (q + 1) := fun x hx s _ => by
  have h : ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) • barCochainFace K.F q i x s ∈ U.W (s.obj (Fin.last (q + 1))) :=
    sum_mem fun i _ => zsmul_mem (Bar.face_mem U q x hx i s) _
  exact (congrArg (· ∈ U.W (s.obj (Fin.last (q + 1)))) (Bar.d_apply K.F q x s)).mpr h

def Coef.Sub.bar {K : Coef X} (U : K.Sub) : K.bar.Sub := ⟨U.barCochainSubmodule, U.barCochainSubmodule_stable, U.d_mem_barCochainSubmodule⟩

def Coef.Sub.on {K : Coef (testObjectSite p)} (U : K.Sub) (P : Pts p) : (K.on P).Sub :=
  ⟨fun c => U.W c.1, fun u => U.map u.1, fun g c => U.act g c.1⟩

theorem Coef.exists_bar (K : Coef X) (q : ℕ) : ∃ e : (K.H q).Hom (K.bar.H q), Function.Bijective e.f := by
  let ι : ↥(K.bar.top.W q ⊓ (K.bar.bot.W (q + 1)).comap (K.bar.d q).f) →ₗ[Ainf p] (barCochainComplex K.F).Z q :=
    Submodule.inclusion fun _ hx => (Submodule.mem_bot (Ainf p)).1 hx.2
  refine Bar.exists_bijective_cohomologySubquotient_of_surjective (M := K.H q) K.bar.top K.bar.bot q ((barEqv K.F q).toLinearMap ∘ₗ (barCochainComplex K.F).cl q ∘ₗ ι)
    (fun y => ?_) (fun z => ?_) fun g z _ => ?_
  · obtain ⟨y, rfl⟩ := (barEqv K.F q).surjective y
    obtain ⟨z, rfl⟩ := (barCochainComplex K.F).cl_surj q y
    exact ⟨⟨z.1, trivial, (Submodule.mem_bot (Ainf p)).2 z.2⟩, rfl⟩
  · refine ((barEqv K.F q).map_eq_zero_iff.trans ((barCochainComplex K.F).cl_eq_zero (ι z))).trans ?_
    have e : K.bar.bot.W q ⊔ K.bar.top.bd q = (barCochainComplex K.F).B q := by
      refine (bot_sup_eq _).trans ?_
      cases q with
      | zero => rfl
      | succ q => exact Submodule.map_top ((barCochainComplex K.F).d q)
    exact (iff_of_eq (congrArg (z.1 ∈ ·) e)).symm
  · exact barEqv_nat (X.tw g) (K.a g) (K.nat g) q ((barCochainComplex K.F).cl q (ι z))

def Bar.proj {K : Coef X} (U V : K.Sub) (q : ℕ) : U.bar.W q →ₗ[Ainf p] ((Coef.sq U V).bar.X q).X where
  toFun x := fun s : Fin (q + 1) ⥤ X.C =>
    ((V.W (s.obj (Fin.last q))).submoduleOf (U.W (s.obj (Fin.last q)))).mkQ ⟨x.1 s, x.2 s trivial⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Bar.proj_eq_zero {K : Coef X} (U V : K.Sub) (q : ℕ) (x : U.bar.W q) (s : Fin (q + 1) ⥤ X.C) :
    Bar.proj U V q x s = 0 ↔ x.1 s ∈ V.W (s.obj (Fin.last q)) := by
  let y : U.W (s.obj (Fin.last q)) := ⟨x.1 s, x.2 s trivial⟩
  exact Submodule.Quotient.mk_eq_zero ((V.W (s.obj (Fin.last q))).submoduleOf (U.W (s.obj (Fin.last q)))) (x := y)

theorem Bar.exists_sq {K : Coef X} (U V : K.Sub) (q : ℕ) :
    ∃ e : ((Coef.sq U V).H q).Hom (Cx.QuotientComplexCohomology U.bar V.bar q), Function.Bijective e.f := by
  refine Bar.trans (Coef.exists_bar _ q) (Bar.of_quot U.bar V.bar (Bar.proj U V) (fun q y => ?_) (fun q x => ?_) (fun _ _ _ => rfl)
    (fun q x => funext fun s => ?_) q)
  · choose z hz using fun s : Fin (q + 1) ⥤ X.C =>
      Submodule.Quotient.mk_surjective ((V.W (s.obj (Fin.last q))).submoduleOf (U.W (s.obj (Fin.last q)))) (y s)
    exact ⟨⟨fun s => (z s).1, fun s _ => (z s).2⟩, funext hz⟩
  · exact ⟨fun h s _ => (Bar.proj_eq_zero U V q x s).1 (congrFun h s),
      fun h => funext fun s => (Bar.proj_eq_zero U V q x s).2 (h s trivial)⟩
  · refine Eq.trans ?_ (Bar.d_apply (Coef.sq U V).F q (Bar.proj U V q x) s).symm
    let y (i : Fin (q + 2)) : U.W (s.obj (Fin.last (q + 1))) := ⟨barCochainFace K.F q i x.1 s, Bar.face_mem U q x.1 x.2 i s⟩
    let m := ((V.W (s.obj (Fin.last (q + 1)))).submoduleOf (U.W (s.obj (Fin.last (q + 1))))).mkQ
    refine (congrArg m (Subtype.ext ?_ : _ = ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) • y i)).trans ?_
    · exact (Bar.d_apply K.F q x.1 s).trans (map_sum (U.W (s.obj (Fin.last (q + 1)))).subtype (fun i : Fin (q + 2) => (-1 : ℤ) ^ (i : ℕ) • y i) _).symm
    · exact (map_sum m _ _).trans (Finset.sum_congr rfl fun i _ => map_zsmul m _ _)

theorem Coef.exists_bar_sq {K : Coef (testObjectSite p)} (U V : K.Sub) (le : ∀ c, V.W c ≤ U.W c) (P : Pts p) (q : ℕ) :
    ∃ e : (((Coef.sq U V).on P).H q).Hom (Cx.QuotientComplexCohomology (U.on P).bar (V.on P).bar q), Function.Bijective e.f := 
  Bar.exists_sq (U.on P) (V.on P) q

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
