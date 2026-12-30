import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.SiteCoefficients
import Gln.Reciprocity.AllWeights.HomologicalAlgebra.CohomologyWithOperators.SimplexCochains

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Cech

variable {p : ℕ} [Fact p.Prime] {Y P Q : Pts p}

abbrev ElementsCochain (K : Coef (testObjectSite p)) (P : Pts p) (q : ℕ) : Type 1 := ∀ s : Fin (q + 1) ⥤ P.h.Elements, K.F.obj (s.obj (Fin.last q)).1

def res (w : P.Hom Q) {K : Coef (testObjectSite p)} {q : ℕ} (x : ElementsCochain K Q q) : ElementsCochain K P q := fun s => x (s ⋙ CategoryOfElements.map w.f)

def act (g : Γ p) {K : Coef (testObjectSite p)} {q : ℕ} (x : ElementsCochain K P q) : ElementsCochain K P q := fun s => K.a g (s.obj (Fin.last q)).1 (x (s ⋙ P.tw g))

theorem res_act (w : P.Hom Q) (g : Γ p) {K : Coef (testObjectSite p)} {q : ℕ} (x : ElementsCochain K Q q) : res w (act g x) = act g (res w x) :=
  funext fun s => congrArg (K.a g (s.obj (Fin.last q)).1)
    (mk_congr (P := Q.h) (fun c => K.F.obj c) (Fin.last q) x (s ⋙ CategoryOfElements.π P.h ⋙ twF g)
      (fun i => Q.t g _ (w.f.app _ (s.obj i).2)) (fun i => w.f.app _ (P.t g _ (s.obj i).2))
      (fun u => (((s ⋙ CategoryOfElements.map w.f) ⋙ Q.tw g).map u).2)
      (fun u => (((s ⋙ P.tw g) ⋙ CategoryOfElements.map w.f).map u).2) (funext fun i => (w.t g _ (s.obj i).2).symm))

variable (v : Y.Hom P)

def pr (a : ℕ) : (v.pow a).Hom P where
  f :=
    { app _ := TypeCat.ofHom fun z => z.1.1
      naturality _ _ _ := rfl }
  t _ _ _ := rfl

def face (a : ℕ) (i : Fin (a + 2)) : (v.pow (a + 1)).Hom (v.pow a) where
  f :=
    { app _ := TypeCat.ofHom fun z => ⟨(z.1.1, fun k => z.1.2 (i.succAbove k)), fun _ => z.2 _⟩
      naturality _ _ _ := rfl }
  t _ _ _ := rfl

variable {v} {a q : ℕ}

def ch (t : Fin (q + 1) ⥤ P.h.Elements) (l : Fin (a + 1) → Lift v.f t) : Fin (q + 1) ⥤ (v.pow a).h.Elements :=
  mk (t ⋙ CategoryOfElements.π P.h) (fun i => ⟨((t.obj i).2, fun k => (l k).y i), fun k => (l k).lies i⟩)
    fun u => Subtype.ext (Prod.ext (t.map u).2 (funext fun k => (l k).nat u))

def base (s : Fin (q + 1) ⥤ (v.pow a).h.Elements) : Fin (q + 1) ⥤ P.h.Elements := s ⋙ CategoryOfElements.map (pr v a).f

def lifts (s : Fin (q + 1) ⥤ (v.pow a).h.Elements) (k : Fin (a + 1)) : Lift v.f (base s) where
  y i := (s.obj i).2.1.2 k
  nat u := congrArg (fun z => z.1.2 k) (s.map u).2
  lies i := (s.obj i).2.2 k

variable {K : Coef (testObjectSite p)}

def val (x : ElementsCochain K (v.pow a) q) (t : Fin (q + 1) ⥤ P.h.Elements) (l : Fin (a + 1) → Lift v.f t) :
    K.F.obj (t.obj (Fin.last q)).1 := x (ch t l)

theorem val_ext {x x' : ElementsCochain K (v.pow a) q} (h : ∀ t l, val x t l = val x' t l) : x = x' :=
  funext fun s => h (base s) (lifts s)

theorem exists_val (f : ∀ t : Fin (q + 1) ⥤ P.h.Elements, (Fin (a + 1) → Lift v.f t) → K.F.obj (t.obj (Fin.last q)).1) :
    ∃ x : ElementsCochain K (v.pow a) q, val x = f :=
  ⟨fun s => f (base s) (lifts s), rfl⟩

theorem val_zero (t : Fin (q + 1) ⥤ P.h.Elements) (l : Fin (a + 1) → Lift v.f t) : val (K := K) 0 t l = 0 := rfl

theorem val_res_proj (x : ElementsCochain K P q) (t : Fin (q + 1) ⥤ P.h.Elements) (l : Fin (a + 1) → Lift v.f t) :
    val (res (pr v a) x) t l = x t := rfl

def dc (x : ElementsCochain K (v.pow a) q) : ElementsCochain K (v.pow (a + 1)) q := fun s => ∑ i : Fin (a + 2), (-1 : ℤ) ^ (i : ℕ) • res (face v a i) x s

theorem val_cechDifferential (x : ElementsCochain K (v.pow a) q) (t : Fin (q + 1) ⥤ P.h.Elements) : val (dc x) t = sd (val x t) := rfl

theorem sd_val {x : ElementsCochain K (v.pow a) q} (h : dc x = 0) (t : Fin (q + 1) ⥤ P.h.Elements) (l) : sd (val x t) l = 0 := by
  rw [← val_cechDifferential, h, val_zero]

variable (onto : ∀ c, Function.Surjective (v.f.app c))
include onto

theorem res_inj : Function.Injective (res (pr v 0) : ElementsCochain K P q → _) := fun x x' h =>
  funext fun t => by
    obtain ⟨y⟩ := Lift.nonempty v.f onto t
    rw [← val_res_proj (a := 0) x t fun _ => y, h, val_res_proj]

theorem res_ex : Function.Exact (res (pr v 0) : ElementsCochain K P q → _) dc := fun x => by
  constructor
  · intro h
    refine ⟨fun t => val x t fun _ => (Lift.nonempty v.f onto t).some, val_ext fun t l => ?_⟩
    exact (val_res_proj _ t l).trans (eq_const (sd_val h t) _ l)
  · rintro ⟨y, rfl⟩
    refine val_ext fun t l => ?_
    rw [val_cechDifferential, val_zero, sd_zero, val_res_proj, val_res_proj, sub_self]

theorem exact_cechDifferential : Function.Exact (dc : ElementsCochain K (v.pow a) q → _) dc := fun x => by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := exists_val (a := a) fun t m => val x t (cons (Lift.nonempty v.f onto t).some m)
    refine ⟨y, val_ext fun t l => ?_⟩
    rw [val_cechDifferential, hy]
    exact eq_sd (sd_val h t) _ l
  · rintro ⟨y, rfl⟩
    refine val_ext fun t l => ?_
    rw [val_cechDifferential, val_cechDifferential, val_zero, sd_sd]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Cech
