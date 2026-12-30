import Gln.Reciprocity.AllWeights.HomologicalAlgebra.CohomologyWithOperators.BarComplex
import Gln.Reciprocity.AllWeights.HomologicalAlgebra.CohomologyWithOperators.CechRows

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

namespace Cech

variable {Y P Q : Pts p}

def pullbackBarCochains (w : P.Hom Q) (K : Coef (testObjectSite p)) : PerfectRingCohomology.Cx.Hom (RingHom.id (Ainf p)) (barCochainComplex (K.on Q).F) (barCochainComplex (K.on P).F) :=
  barMap (CategoryOfElements.map w.f) (F := (K.on Q).F) (F' := (K.on P).F) (fun c => (LinearMap.id : K.F.obj c.1 →ₗ[Ainf p] K.F.obj c.1))
    fun _ _ => rfl

def pull (w : P.Hom Q) (K : Coef (testObjectSite p)) (q : ℕ) : ((K.on Q).bar.X q).Hom ((K.on P).bar.X q) where
  f := (pullbackBarCochains w K).f q
  comm g x := res_act w g (K := K) (q := q) x

theorem pull_d (w : P.Hom Q) (K : Coef (testObjectSite p)) (q : ℕ) (x : ((K.on Q).bar.X q).X) :
    (pull w K (q + 1)).f (((K.on Q).bar.d q).f x) = ((K.on P).bar.d q).f ((pull w K q).f x) := (pullbackBarCochains w K).comm q x

theorem pull_mem (w : P.Hom Q) {K : Coef (testObjectSite p)} (U : K.Sub) (q : ℕ) (x : ((K.on Q).bar.X q).X) (h : x ∈ (U.on Q).bar.W q) :
    (pull w K q).f x ∈ (U.on P).bar.W q := fun s _ => h (s ⋙ CategoryOfElements.map w.f) trivial

def ev (K : Coef (testObjectSite p)) {q : ℕ} (s : Fin (q + 1) ⥤ P.h.Elements) : ((K.on P).bar.X q).X →+ K.F.obj (s.obj (Fin.last q)).1 where
  toFun x := (show ElementsCochain K P q from x) s
  map_zero' := rfl
  map_add' _ _ := rfl

def δ (v : Y.Hom P) (a q : ℕ) (K : Coef (testObjectSite p)) : ((K.on (v.pow a)).bar.X q).Hom ((K.on (v.pow (a + 1))).bar.X q) :=
  alt fun i => pull (face v a i) K q

variable {v : Y.Hom P} {a q : ℕ} {K : Coef (testObjectSite p)}

theorem δ_eq (x : ((K.on (v.pow a)).bar.X q).X) : @Eq (ElementsCochain K (v.pow (a + 1)) q) ((δ v a q K).f x) (dc (K := K) (v := v) (a := a) (q := q) x) :=
  funext fun s : Fin (q + 1) ⥤ (v.pow (a + 1)).h.Elements => map_alt (fun i => pull (face v a i) K q) (ev K s) x

variable (onto : ∀ c, Function.Surjective (v.f.app c))
include onto

theorem inj : Function.Injective (pull (pr v 0) K q).f := res_inj (K := K) (q := q) onto

theorem ex₀ : Function.Exact (pull (pr v 0) K q).f (δ v 0 q K).f := fun x =>
  ⟨fun h => (res_ex (K := K) (q := q) onto x).1 ((δ_eq x).symm.trans h), fun h => (δ_eq x).trans ((res_ex (K := K) (q := q) onto x).2 h)⟩

theorem ex : Function.Exact (δ v a q K).f (δ v (a + 1) q K).f := fun x =>
  ⟨fun h => ((exact_cechDifferential (K := K) (a := a) (q := q) onto x).1 ((δ_eq x).symm.trans h)).imp fun y hy => (δ_eq y).trans hy,
    fun h => (δ_eq x).trans ((exact_cechDifferential (K := K) (a := a) (q := q) onto x).2 (h.imp fun y hy => (δ_eq y).symm.trans hy))⟩

end Cech

theorem exists_cech {Y P : Pts p} (v : Y.Hom P) (onto : ∀ c, Function.Surjective (v.f.app c)) (K : Coef (testObjectSite p)) {k : ℕ} (W : ℕ → K.Sub)
    (zero : ∀ c, (W 0).W c = ⊤) (le : ∀ j c, (W (j + 1)).W c ≤ (W j).W c) (last : ∀ c, (W k).W c = ⊥) :
    ∃ D : DoubleComplexDecalage.{1} (AinfSetting p) k, D.B = (K.on P).bar ∧ ∀ a j j' q,
      Cx.QuotientComplexCohomology (D.W a j) (D.W a j') q = Cx.QuotientComplexCohomology ((W j).on (v.pow a)).bar ((W j').on (v.pow a)).bar q :=
  ⟨{  B := (K.on P).bar
      K a := (K.on (v.pow a)).bar
      ε q := Cech.pull (Cech.pr v 0) K q
      h a q := Cech.δ v a q K
      ε_d := Cech.pull_d _ K
      h_d a := Cech.alt_d (fun q i => Cech.pull (Cech.face v a i) K q) fun q _ => Cech.pull_d _ K q
      inj _ := Cech.inj onto
      ex₀ _ := Cech.ex₀ onto
      ex _ _ := Cech.ex onto
      W a j := ((W j).on (v.pow a)).bar
      h_mem _ j q x hx := Cech.alt_mem _ fun _ => Cech.pull_mem _ (W j) q x hx
      W_zero _ q := eq_top_iff.2 fun _ _ s _ => (zero (s.obj (Fin.last q)).1).ge trivial
      W_le _ j _ _ hx s _ := le j _ (hx s trivial)
      W_last _ q := eq_bot_iff.2 fun _ hx => funext fun s => (last (s.obj (Fin.last q)).1).le (hx s trivial) },
    rfl, fun _ _ _ _ => rfl⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
