import Gln.GaussianModel.SteinbergRankThree.Labels.Formulas.SlowlyVaryingFamilies
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.Defs
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Half Filter Matrix Lin.Sub
open scoped Kronecker

variable [Datum] {σ : Scale} {V : σ → Type} {κ κ' P Q : Type} [Finite κ] [Finite κ'] [Leaf P] [Leaf Q] {K : Lin} [Tensor K] [AdicAction σ K]
  {S T : Set Site} {φ : Q → P} {R : Chart V} {μ : ∀ i, (P → Cl) → Matrix (V i) (V i) Cl} {o : σ → ℕ} {J : Chart fun i => Jet P (o i)} {z : P}

namespace Formula

section
variable {ι ι' : σ → Type} [∀ i, DecidableEq (ι' i)] {A : Chart ι} {B : Chart ι'} (e : ordMap K B (fun _ => 1) = 1)
include e

theorem kronecker_one (d) (a : ∀ i, Matrix (ι i) (ι i) Cl) : (ordMap K (A.tens B d) fun i => a i ⊗ₖ 1) = ordMap K A a := by
  by_cases h : Ordinary a
  · exact ordMap_kronecker_one e d h
  rw [ordMap_of_not _ h, ordMap_of_not]
  refine fun k => h ⟨k.1.imp fun _ k => ?_, k.2.imp fun _ k => ?_⟩ <;> filter_upwards [k, nonempty_of_chart_one e] with i k ⟨w⟩ u v <;>
    simpa using k (u, w) (v, w)

theorem actOn_left (d d' c) (z : ∀ i, μ i 0 = 0) (m : P → ∀ i, Matrix (ι i) (ι i) Cl) :
    ordMap K (R.tens (A.tens B d) d') (actOn μ fun z i => m z i ⊗ₖ 1) = ordMap K (R.tens A c) (actOn μ m) := by
  have k : Disjoint (R.tens A c).sites B.sites := by simp_all
  rw [← ordMap_tens_assoc R A B c k, ← kronecker_one e k]; congr 1
  ext i u v; by_cases h : u.2 = v.2 <;> simp [actOn, Matrix.one_apply, h, ← Pi.zero_def, z]

theorem actOn_right (d d' c) (z : ∀ i, μ i 0 = 0) (m : P → ∀ i, Matrix (ι i) (ι i) Cl) :
    ordMap K (R.tens (B.tens A d) d') (actOn μ fun z i => 1 ⊗ₖ m z i) = ordMap K (R.tens A c) (actOn μ m) := by
  have b : Disjoint R.sites B.sites := by simp_all
  have k : Disjoint (R.tens B b).sites A.sites := by simp_all
  have l : Disjoint (A.tens R c.symm).sites B.sites := by simp [b, d.symm]
  rw [← ordMap_tens_assoc R B A b k, ← ordMap_tens_comm _ _ k, ← ordMap_tens_assoc A R B c.symm l, ← ordMap_tens_comm _ _ c, ← kronecker_one e l]
  congr 1
  ext i u v; by_cases h : u.2 = v.2 <;> simp [actOn, Matrix.one_apply, h, ← Pi.zero_def, z]

end

variable (F : Formula κ P K) (G : Formula κ' P K)

variable (P) in
def const (X : K.Sub κ) : Formula κ P K where
  Basis _ := Unit
  chart := .unit σ
  Index := Empty
  mat _ _ _ := 0
  analytic _ := .zero
  slow := .const (.of_forall fun _ => inferInstance) _
  chart_one := ordMap_unit
  expr := ⟨Empty, id, X.comap .snd, by simp⟩

def relImage {X : K.Sub (κ ⊕ κ')} (h : On (↑F.chart.sites)ᶜ X) : Formula κ' P K :=
  ⟨F.toProblem, F.chart_one, F.expr.α, F.expr.g, X.relComp F.expr.K, Class.relComp _ h F.expr.const⟩

def map (f : Mat κ κ') : Formula κ' P K := F.relImage (X := relOfMat f) (Class.relOfMat _)

def comap (f : Mat κ' κ) : Formula κ' P K := F.relImage (X := (relOfMat f).relSymm) (Class.relSymm _ (Class.relOfMat _))

structure Apart : Prop where
  left : F.Within (↑G.chart.sites)ᶜ
  right : G.Within (↑F.chart.sites)ᶜ

variable {F} in
theorem Within.disjoint (h : F.Within (↑R.sites)ᶜ) : Disjoint R.sites F.chart.sites := Finset.disjoint_right.2 fun _ m => h.chart m

def prod (h : F.Apart G) : Formula (κ ⊕ κ') P K where
  Basis i := F.Basis i × G.Basis i
  chart := F.chart.tens G.chart h.right.disjoint
  Index := F.Index ⊕ G.Index
  mat := Sum.elim (fun j z i => F.mat j z i ⊗ₖ 1) fun j z i => 1 ⊗ₖ G.mat j z i
  analytic := by rintro (j | j); exacts [(F.analytic j).kronecker .one, IsAnalytic.one.kronecker (G.analytic j)]
  slow := F.slow.tens G.slow F.analytic G.analytic (nonempty_of_chart_one F.chart_one) (nonempty_of_chart_one G.chart_one)
  chart_one := chart_one_tens F.chart_one G.chart_one _
  expr := ⟨F.expr.α ⊕ G.expr.α, Sum.map F.expr.g G.expr.g,
    (F.expr.K.relProd G.expr.K).relComp (relOfMat (.pull (Equiv.sumSigmaDistrib fun _ => Unit ⊕ Unit).symm)), by
      rw [Chart.tens_sites, Finset.coe_union, Set.compl_union]
      exact Class.relComp _ (Class.relProd _ (On.inter F.expr.const h.left.expr) (On.inter h.right.expr G.expr.const)) (Class.relOfMat _)⟩

def move (g : Equiv.Perm Site) : Formula κ P K :=
  ⟨{ F.toProblem with chart := F.chart.move g }, chart_one_move F.chart_one g, F.expr.α, F.expr.g, perm g F.expr.K, by
    simpa only [Chart.move_sites, Finset.coe_image, Equiv.image_compl] using On.image F.expr.const g⟩

def comp (h : IsProjection φ) : Formula κ Q K :=
  ⟨⟨F.Basis, F.chart, F.Index, fun j z => F.mat j (φ z), fun j => (F.analytic j).comp h.isFn.choose_spec,
    F.slow.comp F.analytic h (nonempty_of_chart_one F.chart_one)⟩, F.chart_one, F.expr⟩

theorem exists_within : ∃ S : Set Site, S.Countable ∧ F.Within S :=
  let ⟨_, c, o⟩ := exists_on F.expr.K
  ⟨_, c.union F.chart.sites.countable_toSet, Set.subset_union_right, On.inl o⟩

variable {F G}

theorem Within.mono (h : F.Within S) (l : S ⊆ T) : F.Within T := ⟨h.chart.trans l, On.mono h.expr l⟩

theorem Within.on_value (h : F.Within S) (z) : On S (F.value z) := Class.relImage _ h.expr (Class.sigma _ fun _ => On.mono (on_ordMap ..) h.chart)

theorem Within.on_onSpace (h : F.Within S) : On (S ∪ R.sites) (F.onSpace R μ) := by
  unfold onSpace; split
  · exact Class.relImage _ (On.inl h.expr) (Class.sigma _ fun _ => On.mono (on_ordMap ..) (by simpa using h.chart.trans Set.subset_union_left))
  · in_class

@[simp] theorem sites_const (X : K.Sub κ) : (const P X).chart.sites = ∅ := rfl
theorem within_const {X : K.Sub κ} (h : On S X) : (const P X).Within S := ⟨by simp, Class.comap _ h⟩

theorem eval_const (X : K.Sub κ) (A) : (const P X).expr.eval (.id _) A = X := by
  have {ι : Type} [Finite ι] (Y : K.Sub ι) : (X.comap .snd).relImage Y = X := by
    ext; simp only [mem_relImage, rel_comap_snd]; exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨0, zero_mem _, h⟩⟩
  exact this _

@[simp] theorem value_const (X : K.Sub κ) : (const P X).value z = X := eval_const ..
@[simp] theorem onSpace_const (X : K.Sub κ) : (const P X).onSpace R μ = X := by rw [onSpace, dite_eq_left (by simp), eval_const]
@[simp] theorem jets_const (X : K.Sub κ) : (const P X).jets J z = X := onSpace_const X

@[simp] theorem sites_relImage {X : K.Sub (κ ⊕ κ')} (h : On _ X) : (F.relImage h).chart.sites = F.chart.sites := rfl

theorem Within.relImage (w : F.Within S) {X : K.Sub (κ ⊕ κ')} (h : On _ X) (k : On S X) : (F.relImage h).Within S := ⟨w.chart, Class.relComp _ k w.expr⟩

theorem eval_relImage {X : K.Sub (κ ⊕ κ')} (h : On _ X) (A) : (F.relImage h).expr.eval (.id _) A = X.relImage (F.expr.eval (.id _) A) :=
  relImage_relComp (S := X) (R := F.expr.K) ..

@[simp] theorem value_relImage {X : K.Sub (κ ⊕ κ')} (h : On _ X) : (F.relImage h).value z = X.relImage (F.value z) := eval_relImage ..

theorem onSpace_relImage {X : K.Sub (κ ⊕ κ')} (h : On _ X) (d : Disjoint R.sites F.chart.sites) :
    (F.relImage h).onSpace R μ = X.relImage (F.onSpace R μ) := by
  rw [onSpace.eq_1 F, dite_eq_left d]; exact (dite_eq_left d).trans (eval_relImage ..)

theorem jets_relImage {X : K.Sub (κ ⊕ κ')} (h : On _ X) (d : Disjoint J.sites F.chart.sites) : (F.relImage h).jets J z = X.relImage (F.jets J z) :=
  onSpace_relImage h d

@[simp] theorem sites_map (f : Mat κ κ') : (F.map f).chart.sites = F.chart.sites := rfl
theorem Within.map (w : F.Within S) (f : Mat κ κ') : (F.map f).Within S := w.relImage _ (Class.relOfMat _)
@[simp] theorem value_map (f : Mat κ κ') : (F.map f).value z = (F.value z).map f := (value_relImage _).trans (by simp)

theorem onSpace_map (f : Mat κ κ') (d : Disjoint R.sites F.chart.sites) : (F.map f).onSpace R μ = (F.onSpace R μ).map f :=
  (onSpace_relImage _ d).trans (by simp)

theorem jets_map (f : Mat κ κ') (d : Disjoint J.sites F.chart.sites) : (F.map f).jets J z = (F.jets J z).map f := onSpace_map f d

@[simp] theorem sites_comap (f : Mat κ' κ) : (F.comap f).chart.sites = F.chart.sites := rfl
theorem Within.comap (w : F.Within S) (f : Mat κ' κ) : (F.comap f).Within S := w.relImage _ (Class.relSymm _ (Class.relOfMat _))
@[simp] theorem value_comap (f : Mat κ' κ) : (F.comap f).value z = (F.value z).comap f := (value_relImage _).trans (by simp)

theorem onSpace_comap (f : Mat κ' κ) (d : Disjoint R.sites F.chart.sites) : (F.comap f).onSpace R μ = (F.onSpace R μ).comap f :=
  (onSpace_relImage _ d).trans (by simp)

theorem jets_comap (f : Mat κ' κ) (d : Disjoint J.sites F.chart.sites) : (F.comap f).jets J z = (F.jets J z).comap f := onSpace_comap f d

@[simp] theorem sites_prod (h) : (F.prod G h).chart.sites = F.chart.sites ∪ G.chart.sites := rfl

theorem Within.prod (w : F.Within S) (w' : G.Within S) (h) : (F.prod G h).Within S :=
  ⟨by simp [w.chart, w'.chart], Class.relComp _ (Class.relProd _ w.expr w'.expr) (Class.relOfMat _)⟩

theorem eval_prod (h) {A : F.Index ⊕ G.Index → K.Sub (Unit ⊕ Unit)} {B C} (b : ∀ j, A (.inl j) = B j) (c : ∀ j, A (.inr j) = C j) :
    (F.prod G h).expr.eval (.id _) A = (F.expr.eval (.id _) B).prod (G.expr.eval (.id _) C) := by
  have k (X : F.expr.α ⊕ G.expr.α → K.Sub (Unit ⊕ Unit)) : (sigma X).map (.pull (Equiv.sumSigmaDistrib fun _ => Unit ⊕ Unit).symm) =
      (sigma fun a => X (.inl a)).prod (sigma fun a => X (.inr a)) := by rw [← reindex_eq_map]; ext; simp
  show ((F.expr.K.relProd G.expr.K).relComp (relOfMat _)).relImage (sigma fun a => A (Sum.map F.expr.g G.expr.g a)) = _
  simp [k, b, c, Expr.eval]

@[simp] theorem value_prod (h) : (F.prod G h).value z = (F.value z).prod (G.value z) :=
  eval_prod h (fun _ => congrArg _ (kronecker_one G.chart_one h.right.disjoint _))
    fun j => congrArg _ (ordMap_one_kronecker F.chart_one h.right.disjoint ((G.analytic j).ordinary z))

theorem onSpace_prod (h) (d : Disjoint R.sites F.chart.sites) (d' : Disjoint R.sites G.chart.sites) (e : ∀ i, μ i 0 = 0) :
    (F.prod G h).onSpace R μ = (F.onSpace R μ).prod (G.onSpace R μ) := by
  unfold onSpace; rw [dite_eq_left d, dite_eq_left d', dite_eq_left (by simp [d, d'])]
  exact eval_prod h (fun _ => congrArg _ (actOn_left G.chart_one h.right.disjoint _ _ e _))
    fun j => congrArg _ (actOn_right F.chart_one h.right.disjoint _ _ e _)

theorem jets_prod (h) (d : Disjoint J.sites F.chart.sites) (d' : Disjoint J.sites G.chart.sites) :
    (F.prod G h).jets J z = (F.jets J z).prod (G.jets J z) := onSpace_prod h d d' fun _ => jetMul_zero

@[simp] theorem sites_move (g) : (F.move g).chart.sites = F.chart.sites.image g := rfl

theorem Within.move (w : F.Within S) (g : Equiv.Perm Site) : (F.move g).Within (g '' S) :=
  ⟨by rw [sites_move, Finset.coe_image]; exact Set.image_mono w.chart, On.image w.expr g⟩

theorem eval_move (g) (R : Chart V) (a : F.Index → ∀ i, Matrix (V i) (V i) Cl) :
    ((F.move g).expr.eval (.id _) fun j => (ordMap K (R.move g) (a j)).graph) = perm g (F.expr.eval (.id _) fun j => (ordMap K R (a j)).graph) := by
  show (perm g F.expr.K).relImage (sigma fun b => (ordMap K (R.move g) (a (F.expr.g b))).graph) = _
  simp [Expr.eval, ← perm_ordMap]

@[simp] theorem value_move (g) : (F.move g).value z = perm g (F.value z) := eval_move g F.chart _

theorem onSpace_move {g : Equiv.Perm Site} (f : ∀ s ∈ R.sites, g s = s) : (F.move g).onSpace R μ = perm g (F.onSpace R μ) := by
  have e : R.sites.image g = R.sites := by rw [Finset.image_congr (g := id) f, Finset.image_id]
  have k : Disjoint R.sites (F.move g).chart.sites ↔ Disjoint R.sites F.chart.sites := by rw [← Finset.disjoint_image (t := F.chart.sites) g.injective, e]; rfl
  unfold onSpace
  by_cases d : Disjoint R.sites F.chart.sites
  · have : (R.tens F.chart d).move g = R.tens (F.chart.move g) (k.2 d) := by
      simp only [Chart.tens, Chart.move, Finset.image_union, e, Chart.mk.injEq, heq_eq_eq, true_and]
      funext i u c s
      by_cases m : s ∈ R.sites
      · simp [m, g.symm_apply_eq.2 (f s m).symm]
      · have : g.symm s ∉ R.sites := fun h => m (by rwa [← f _ h, g.apply_symm_apply] at h)
        simp [m, this]
    rw [dite_eq_left d, dite_eq_left (k.2 d), ← eval_move, this]; rfl
  · rw [dite_eq_right d, dite_eq_right (mt k.1 d)]; simp

theorem jets_move {g : Equiv.Perm Site} (f : ∀ s ∈ J.sites, g s = s) : (F.move g).jets J z = perm g (F.jets J z) := onSpace_move f

@[simp] theorem sites_comp (h : IsProjection φ) : (F.comp h).chart.sites = F.chart.sites := rfl
theorem Within.comp (w : F.Within S) (h : IsProjection φ) : (F.comp h).Within S := ⟨w.chart, w.expr⟩
@[simp] theorem value_comp (h : IsProjection φ) (z) : (F.comp h).value z = F.value (φ z) := rfl

variable {𝕜 : Coef} {φ ψ : P → P}

theorem _root_.SteinbergRankThree.ordMap_jetPull_inverse [IsOrder o] (e : ordMap K J (fun _ => 1) = 1) (a : IsFn 𝕜 φ) (b : IsFn 𝕜 ψ) (l : ∀ z, ψ (φ z) = z) :
    ordMap K J (fun i => jetPull (o i) φ z) * ordMap K J (fun i => jetPull (o i) ψ (φ z)) = 1 := by
  rw [← ordMap_mul J (ordinary_jetPull a z) (ordinary_jetPull b _)]; simpa only [jetPull_inverse a b l]

theorem _root_.SteinbergRankThree.isUnit_ordMap_jetPull [IsOrder o] (e : ordMap K J (fun _ => 1) = 1) (a : IsFn 𝕜 φ) (b : IsFn 𝕜 ψ) (l : ∀ z, ψ (φ z) = z) :
    IsUnit (ordMap K J fun i => jetPull (o i) φ z) := isUnit_iff_exists.2 ⟨_, ordMap_jetPull_inverse e a b l, by
  rw [← ordMap_mul J (ordinary_jetPull b _) (ordinary_jetPull a z)]; simpa only [mul_eq_one_comm.1 (jetPull_inverse a b l)]⟩

theorem isPacking_of_isUnit {p : K.Map Unit Unit} (u : IsUnit p) : IsPacking p.graph := by
  obtain ⟨q, a, b⟩ := isUnit_iff_exists.1 u
  refine ⟨⟨⊤, ?_⟩, top_unique fun y _ => ⟨Sum.elim (q y) y, Lin.Map.mem_graph.2 (DFunLike.congr_fun a y), by simp⟩,
    bot_unique fun v ⟨g, z⟩ => ?_, bot_unique fun v ⟨g, z⟩ => ?_⟩
  · rw [pow_top]; exact top_unique fun x _ => ⟨Sum.elim x (p x), Lin.Map.mem_graph.2 rfl, by simp⟩
  all_goals
    have e := Lin.Map.mem_graph.1 g ▸ map_eq_zero_iff p (Function.LeftInverse.injective (g := q) (DFunLike.congr_fun b)) (x := fun i => v (.inl i))
    change v ∈ Lin.Sub.ker _ at z
    simp_all [funext_iff]

theorem turn_graph {p q f f' : K.Map Unit Unit} (e : p * q = 1) (h : p * f = f' * p) : turn p.graph f.graph = f'.graph := by
  replace h (x) : p (f x) = f' (p x) := DFunLike.congr_fun h x
  replace e (x) : p (q x) = x := DFunLike.congr_fun e x
  have c (f : K.Map Unit Unit) (x) : x ∈ f.graph ↔ f (fun _ => x (.inl ())) = fun _ => x (.inr ()) := Lin.Map.mem_graph
  ext y; simp only [mem_turn, c, Sum.forall, Unique.forall_iff, Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun ⟨x, u, v, w⟩ => by rw [← v, ← w, ← u, h], fun k => ?_⟩
  exact ⟨Sum.elim (q fun _ => y (.inl ())) (f (q fun _ => y (.inl ()))), rfl, e _, (h _).trans (by rwa [e])⟩

theorem jets_comp [IsOrder o] (h : IsProjection φ) (e : ordMap K J (fun _ => 1) = 1) (w : F.Within (↑J.sites)ᶜ) (a : IsFn 𝕜 φ) (b : IsFn 𝕜 ψ)
    (l : ∀ z, ψ (φ z) = z) : (F.comp h).jets J z = turn (ordMap K J fun i => jetPull (o i) φ z).graph (F.jets J (φ z)) := by
  have d := w.disjoint
  have p := isPacking_of_isUnit (isUnit_ordMap_jetPull (z := z) e a b l)
  have u : Ordinary fun i => jetPull (o i) φ z ⊗ₖ (1 : Matrix (F.Basis i) (F.Basis i) Cl) := (ordinary_jetPull a z).kronecker .one
  have k (j) : turnEmb p (ordMap K (J.tens F.chart d) (actOn (fun i => jetMul (o i) (φ z)) (F.mat j))).graph =
      (ordMap K (J.tens F.chart d) (actOn (fun i => jetMul (o i) z) fun y => F.mat j (φ y))).graph := by
    refine (Maass.turnEmb_apply p).trans (turn_graph (ordMap_jetPull_inverse e a b l) ?_)
    rw [← kronecker_one F.chart_one d, ← ordMap_mul _ u ((F.analytic j).ordinary_jets _), ← ordMap_mul _ (((F.analytic j).comp a).ordinary_jets _) u]
    simp only [jetPull_actOn a (F.analytic j).fnMat]
  rw [← Maass.turnEmb_apply p]; refine (dite_eq_left d).trans ?_
  rw [jets, onSpace, dite_eq_left d]
  simp only [Expr.eval, Hom.map_relImage, (turnEmb p).map_sigma, k]
  exact congrArg₂ _ (turnEmb_of_indep p (On.indep_compl (on_ordMap ..) w.expr).symm).symm rfl

end Formula
end SteinbergRankThree
