import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.DeFinettiRanks
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic
import Gln.GaussianModel.Foundations.Classes.Transport
import Gln.GaussianModel.Foundations.Ultralimits.SiteAction

noncomputable section

namespace SteinbergRankThree.Bundles.DeFinettiTheory

open GaussianFoundations Lin.Sub Equiv
open GaussianFoundations.Laurent (Op)

variable {M N : Lin} {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν] {R R' : Set (Op M)} {S T : Set Site}

def toMap (r : Op M) : M.Map Unit Unit := ⟨fun x _ => r (x ()), r.graph, by simp [Laurent.unit_fun_eq]⟩

@[simp] theorem toMap_apply (r : Op M) (x) : toMap r x = fun _ => r (x ()) := rfl

@[simp] theorem graph_toMap (r : Op M) : (toMap r).graph = r.graph := by
  ext x; rw [← Sum.elim_comp_inl_inr x]
  exact Lin.Map.rel_graph.trans (Laurent.unit_fun_eq.trans Op.rel_graph.symm)

inductive Over (R : Set (Op M)) : ∀ {ι κ : Type} [Finite ι] [Finite κ], M.Map ι κ → Prop
  | ofMat {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) : Over R (.ofMat f)
  | op {r} : r ∈ R → Over R (toMap r)
  | comp {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {f : M.Map κ μ} {g : M.Map ι κ} : Over R f → Over R g → Over R (f.comp g)
  | prod {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν] {f : M.Map ι μ} {g : M.Map κ ν} : Over R f → Over R g → Over R (f.prod g)
  | right {ι κ : Type} [Finite ι] [Finite κ] (α : Type) [Finite α] {f : M.Map ι κ} : Over R f → Over R (f.right α)

namespace Over

variable {f : M.Map ι μ} {g : M.Map κ ν} (h : Over R f)
include h

theorem left (α : Type) [Finite α] : Over R (f.left α) := (ofMat _).comp ((h.right α).comp (.ofMat _))

theorem pair {g : M.Map ι ν} (k : Over R g) : Over R (f.pair g) := (h.prod k).comp (.ofMat _)

theorem map (φ : Hom M N) {R' : Set (Op N)} (l : ∀ r ∈ R, r.map φ ∈ R') : Over R' (φ.onMap f) := by
  induction h with
  | op m => convert op (l _ m); exact Lin.Map.graph_injective (by rw [← φ.map_graph, graph_toMap, graph_toMap, Op.graph_map])
  | _ => simp; constructor <;> assumption

theorem mono (l : R ⊆ R') : Over R' f := by
  induction h with
  | op m => exact .op (l m)
  | _ => constructor <;> assumption

theorem mem {A : AddSubgroup (κ → M.M)} (s : ∀ r ∈ R, ∀ x ∈ A, (fun k => r (x k)) ∈ A) {x : ι → κ → M.M} (m : ∀ i, x i ∈ A) (j) :
    (fun k => f (x · k) j) ∈ A := by
  induction h with
  | ofMat f =>
    convert (f.app (fun i => (⟨x i, m i⟩ : A)) j).2 with k
    exact f.app_natural ((Pi.evalAddMonoidHom _ k).comp A.subtype) (fun i => ⟨x i, m i⟩) j
  | op r => exact s _ r _ (m ())
  | comp _ _ a b => exact a (b m) j
  | prod _ _ a b => cases j; exacts [a (fun _ => m _) _, b (fun _ => m _) _]
  | right _ _ a => simpa using a (fun i => m (j.1, i)) j.2

theorem natural (c : ∀ r ∈ R, ∀ x l, g (fun k => r (x k)) l = r (g x l)) (x : ι → κ → M.M) (j l) :
    g (fun k => f (x · k) j) l = f (fun i => g (x i) l) j :=
  congrFun (Lin.Map.mem_graph.1 (h.mem (A := g.graph.group) (x := fun i => Sum.elim (x i) (g (x i)))
    (fun r m y e => Lin.Map.mem_graph.2 (funext fun l => by rw [c r m, Lin.Map.mem_graph.1 e])) (fun _ => Lin.Map.mem_graph.2 rfl) j)) l

theorem commute (k : Over R' g) (c : ∀ r ∈ R, ∀ r' ∈ R', Commute r r') (x : ι → κ → M.M) (j l) :
    g (fun k => f (x · k) j) l = f (fun i => g (x i) l) j :=
  h.natural (fun r m y l => (k.natural (g := toMap r) (fun r' m' z _ => congr($(c r m r' m') (z ()))) (fun k _ => y k) l ()).symm) x j l

end Over

def diag (P : μ → M.Sub Unit) : M.Sub μ := (Lin.Sub.pi P).reindex (.prodPUnit μ)

@[simp] theorem mem_diag {P : μ → M.Sub Unit} {x} : x ∈ diag P ↔ ∀ k, (fun _ => x k) ∈ P k := by simp [diag]

theorem diag_sup (P Q : μ → M.Sub Unit) : diag (fun k => P k ⊔ Q k) = diag P ⊔ diag Q := by
  ext x; simp only [mem_diag, Lin.Sub.mem_sup]
  refine ⟨fun h => ?_, fun ⟨a, p, b, q, e⟩ k => ⟨_, p k, _, q k, e ▸ rfl⟩⟩
  choose a p b q e using h
  exact ⟨(a · ()), p, (b · ()), q, funext fun k => congrFun (e k) ()⟩

structure IsoOver (R : Set (Op M)) (f : M.Map ι μ) : Prop where
  out : Over R f
  inv : ∃ g : M.Map μ ι, Over R g ∧ (∀ x, g (f x) = x) ∧ ∀ x, f (g x) = x

namespace IsoOver

variable {f : M.Map ι μ} {g : M.Map κ ν}

theorem one : IsoOver R (.ofMat (1 : Mat ι ι)) := ⟨.ofMat _, _, .ofMat 1, by simp⟩

theorem exists_shear (h : Over R f) : ∃ g : M.Map (ι ⊕ μ) (ι ⊕ μ), IsoOver R g ∧
    ∀ x, g x = Sum.elim (fun i => x (.inl i)) fun k => f (fun i => x (.inl i)) k - x (.inr k) := by
  have := (Over.ofMat .fst).pair ((Over.ofMat (.fst - .snd)).comp (h.prod (.ofMat (1 : Mat μ μ))))
  exact ⟨_, ⟨this, _, this, by simp [funext_iff]⟩, by simp [funext_iff]⟩

variable (h : IsoOver R f)
include h

theorem bijective : Function.Bijective f := let ⟨g, _, e⟩ := h.inv; Function.bijective_iff_has_inverse.2 ⟨g, e⟩

theorem mono (l : R ⊆ R') : IsoOver R' f := ⟨h.1.mono l, h.2.imp fun _ => And.imp_left (·.mono l)⟩

theorem comp {g : M.Map κ ι} (k : IsoOver R g) : IsoOver R (f.comp g) :=
  let ⟨_, a, e⟩ := h.inv; let ⟨_, b, d⟩ := k.inv; ⟨h.1.comp k.1, _, b.comp a, by simp [e, d]⟩

theorem prod (k : IsoOver R g) : IsoOver R (f.prod g) :=
  let ⟨_, a, e⟩ := h.inv; let ⟨_, b, d⟩ := k.inv; ⟨h.1.prod k.1, _, a.prod b, by simp [e, d, funext_iff]⟩

theorem right (α : Type) [Finite α] : IsoOver R (f.right α) := let ⟨_, a, e⟩ := h.inv; ⟨h.1.right α, _, a.right α, by simp [e]⟩

theorem left (α : Type) [Finite α] : IsoOver R (f.left α) := let ⟨_, a, e⟩ := h.inv; ⟨h.1.left α, _, a.left α, by simp [e]⟩

theorem map (φ : Hom M N) {R' : Set (Op N)} (l : ∀ r ∈ R, r.map φ ∈ R') : IsoOver R' (φ.onMap f) := by
  obtain ⟨g, a, e, d⟩ := h.inv
  refine ⟨h.1.map φ l, _, a.map φ l, fun x => ?_, fun x => ?_⟩
  · simpa using congr(φ.onMap $(show g.comp f = 1 from Lin.Map.ext (by simpa)) x)
  · simpa using congr(φ.onMap $(show f.comp g = 1 from Lin.Map.ext (by simpa)) x)

theorem mem_iff {P : M.Sub Unit} (s : ∀ r ∈ R, ∀ x ∈ P, (fun k => r (x k)) ∈ P) (x : ι → M.M) :
    (∀ k, (fun _ => f x k) ∈ P) ↔ ∀ i, (fun _ => x i) ∈ P := by
  obtain ⟨g, a, e, -⟩ := h.inv
  exact ⟨fun m i => e x ▸ a.mem (A := P.group) s m i, h.1.mem (A := P.group) s⟩

end IsoOver

variable [Sited M]

variable (M) in
structure System where
  gen : Set Site → Set (Op M)
  test : Set Site → Set (M.Sub Unit)
  gen_mono : Monotone gen
  test_mono : Monotone test
  gen_copy {S : Set Site} (g : Perm Site) : ∀ r ∈ gen S, g • r ∈ gen (g '' S)
  test_copy {S : Set Site} (g : Perm Site) : ∀ P ∈ test S, perm g P ∈ test (g '' S)
  top (S : Set Site) : ⊤ ∈ test S
  bot (S : Set Site) : ⊥ ∈ test S
  commute {S T : Set Site} : Disjoint S T → ∀ r ∈ gen S, ∀ r' ∈ gen T, Commute r r'
  stable {S T : Set Site} {P} : Disjoint S T → P ∈ test T → ∀ r ∈ gen S, ∀ x ∈ P, (fun k => r (x k)) ∈ P
  apart {S T : Set Site} {P Q} : Disjoint S T → P ∈ test S → Q ∈ test T → P ⊓ Q ∈ test (S ∪ T) ∧ P ⊔ Q ∈ test (S ∪ T) ∧ rk (P ⊓ Q) = rk P * rk Q

namespace System

variable (Y : System M)

def Rep (S : Set Site) (X : M.Sub ι) : Prop :=
  ∃ (μ : Type) (_ : Finite μ) (f : M.Map ι μ) (P : _), IsoOver (Y.gen S) f ∧ (∀ k, P k ∈ Y.test S) ∧ X = f.preimage (diag P)

namespace Rep

variable {Y} {X : M.Sub ι} {Z : M.Sub κ} (h : Y.Rep S X)
include h

theorem mono (l : S ⊆ T) : Y.Rep T X :=
  let ⟨μ, _, f, P, i, t, e⟩ := h; ⟨μ, ‹_›, f, P, i.mono (Y.gen_mono l), fun k => Y.test_mono l (t k), e⟩

theorem copy (g : Perm Site) : Y.Rep (g '' S) (perm g X) := by
  obtain ⟨μ, _, f, P, i, t, rfl⟩ := h
  exact ⟨μ, ‹_›, _, _, i.map (perm g).toHom (Y.gen_copy g), fun k => Y.test_copy g _ (t k), by simp [diag]⟩

theorem preimage {g : M.Map κ ι} (k : IsoOver (Y.gen S) g) : Y.Rep S (g.preimage X) :=
  let ⟨μ, _, _, P, i, t, e⟩ := h; ⟨μ, ‹_›, _, P, i.comp k, t, by simp [e]⟩

theorem prod (k : Y.Rep S Z) : Y.Rep S (X.prod Z) := by
  obtain ⟨μ, _, f, P, i, t, rfl⟩ := h
  obtain ⟨ν, _, g, Q, j, u, rfl⟩ := k
  exact ⟨_, inferInstance, _, Sum.elim P Q, i.prod j, Sum.rec t u, by ext; simp⟩

theorem tens (k : Y.Rep T Z) (d : Disjoint S T) : Y.Rep (S ∪ T) (X.tens Z) ∧ Y.Rep (S ∪ T) (X.left κ ⊔ Z.right ι) ∧ Free X Z := by
  obtain ⟨μ, _, f, P, i, t, rfl⟩ := h
  obtain ⟨ν, _, g, Q, j, u, rfl⟩ := k
  have iso : IsoOver (Y.gen (S ∪ T)) _ := ((i.mono (Y.gen_mono le_sup_left)).left ν).comp ((j.mono (Y.gen_mono le_sup_right)).right ι)
  have a : (f.preimage (diag P)).left κ = ((f.left ν).comp (g.right ι)).preimage (diag fun p => P p.1) := by
    ext x; simpa [← i.1.commute j.1 (Y.commute d), j.mem_iff (Y.stable d.symm (t _))] using forall_comm
  have b : (g.preimage (diag Q)).right ι = ((f.left ν).comp (g.right ι)).preimage (diag fun p => Q p.2) := by
    ext x; simpa [forall_comm (α := μ), i.mem_iff (Y.stable d (u _))] using forall_comm
  have c : (f.preimage (diag P)).tens (g.preimage (diag Q)) = ((f.left ν).comp (g.right ι)).preimage (diag fun p => P p.1 ⊓ Q p.2) := by
    rw [Lin.Sub.tens, a, b]; ext; simp [forall_and]
  have v (p : μ × ν) := Y.apart d (t p.1) (u p.2)
  refine ⟨⟨_, _, _, _, iso, fun p => (v p).1, c⟩, ⟨_, _, _, _, iso, fun p => (v p).2.1, ?_⟩, ?_⟩
  · simp only [a, b, diag_sup, ← Lin.Map.image_inv _ _ iso.bijective, Lin.Map.image_sup]
  have r {ι μ : Type} [Finite ι] [Finite μ] [Fintype μ] {R} {f : M.Map ι μ} (i : IsoOver R f) (P) : rk (f.preimage (diag P)) = ∑ k, rk (P k) := by
    rw [← f.rk_image_eq _ i.bijective.1, Lin.Map.image_preimage, (Lin.Map.surjective_iff _).1 i.bijective.2]; simp [diag]
  cases nonempty_fintype μ; cases nonempty_fintype ν
  rw [Free, c, r iso, r i, r j, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Finset.sum_congr rfl fun p _ => (v p).2.2

end Rep

theorem rep_diag {P : μ → M.Sub Unit} (t : ∀ k, P k ∈ Y.test S) : Y.Rep S (diag P) := ⟨μ, ‹_›, _, P, .one, t, by simp⟩

theorem rep_top : Y.Rep S (⊤ : M.Sub ι) := by convert Y.rep_diag fun _ : ι => Y.top S; ext; simp

theorem rep_bot : Y.Rep S (⊥ : M.Sub ι) := by convert Y.rep_diag fun _ : ι => Y.bot S; ext; simp [funext_iff]

theorem rep_test {P} (t : P ∈ Y.test S) : Y.Rep S P := by convert Y.rep_diag fun _ : Unit => t; ext; simp [Unique.forall_iff]

variable {Y} in
theorem Rep.graph {X : M.Sub ι} (h : Y.Rep S X) {f : M.Map ι μ} (o : Over (Y.gen S) f) : Y.Rep S (X.comap .fst ⊓ f.graph) := by
  obtain ⟨g, i, e⟩ := IsoOver.exists_shear o
  convert (h.prod Y.rep_bot).preimage i; ext; simp [e, Lin.Map.mem_graph, funext_iff, sub_eq_zero]

def exact : Exact M where
  Mem X := ∃ S, S.Countable ∧ Y.Rep S X
  top := ⟨∅, by simp, Y.rep_top⟩
  copy g := fun ⟨_, c, h⟩ => ⟨_, c.image g, h.copy g⟩
  prod := fun ⟨_, c, h⟩ ⟨_, d, k⟩ => ⟨_, c.union d, (h.mono le_sup_left).prod (k.mono le_sup_right)⟩
  twice := fun ⟨S, c, h⟩ => ⟨S, c, by
    rename_i ι _ _ _
    convert h.graph (.ofMat (1 : Mat ι ι)); ext x; simp [Lin.Map.mem_graph, funext_iff]
    exact ⟨fun ⟨y, m, a, b⟩ => by simpa [← a, ← b], fun ⟨m, e⟩ => ⟨_, m, by simp, e⟩⟩⟩
  tens := by
    rintro ι κ _ _ S X Z ⟨A, a, x⟩ ⟨B, b, y⟩ ⟨T, s, c, e⟩ ⟨T', s', c', e'⟩
    obtain ⟨g, h, f, f', d⟩ := Site.exists_move_apart c c' a b (disjoint_compl_right.mono s s')
    have ⟨u, v, w⟩ := (e g f ▸ x.copy g).tens (e' h f' ▸ y.copy h) d
    exact ⟨⟨_, (a.image g).union (b.image h), u⟩, ⟨_, (a.image g).union (b.image h), v⟩, w⟩

theorem exact_test {P} (c : S.Countable) (t : P ∈ Y.test S) : Y.exact P := ⟨S, c, Y.rep_test t⟩

def ring : Subring (Op M) := .closure {r | ∃ S, S.Countable ∧ r ∈ Y.gen S}

theorem exists_over {r} (m : r ∈ Y.ring) : ∃ S, S.Countable ∧ Over (Y.gen S) (toMap r) := by
  refine Site.exists_large ?_
  induction m using Subring.closure_induction with
  | mem r m => obtain ⟨S, c, m⟩ := m; exact (Site.eventually_subset c).mono fun _ l => .op (Y.gen_mono l m)
  | zero => exact .of_forall fun _ => by convert Over.ofMat (0 : Mat Unit Unit); ext; simp
  | one => exact .of_forall fun _ => by convert Over.ofMat (1 : Mat Unit Unit); ext; simp
  | add _ _ _ _ a b => filter_upwards [a, b] with _ a b; convert (Over.ofMat (.fst + .snd)).comp (a.pair b); ext; simp
  | neg _ _ a => filter_upwards [a] with _ a; convert (Over.ofMat (-1 : Mat Unit Unit)).comp a; ext; simp
  | mul _ _ _ _ a b => filter_upwards [a, b] with _ a b; exact a.comp b

theorem exact_graph {X : M.Sub ι} (x : Y.exact X) (r : Y.ring) (i : ι) :
    ∃ Z : M.Sub (ι ⊕ Unit), Y.exact Z ∧ ∀ z, z ∈ Z ↔ (fun i => z (.inl i)) ∈ X ∧ r.1 (z (.inl i)) = z (.inr ()) := by
  obtain ⟨S, c, x⟩ := x
  obtain ⟨T, d, o⟩ := Y.exists_over r.2
  exact ⟨_, ⟨_, c.union d, (x.mono le_sup_left).graph ((o.mono (Y.gen_mono le_sup_right)).comp (.ofMat (.pull fun _ => i)))⟩,
    by simp [Lin.Map.mem_graph, Laurent.unit_fun_eq]⟩

theorem exact_op (r : Y.ring) : Y.exact r.1.graph := by
  obtain ⟨S, c, o⟩ := Y.exists_over r.2
  exact ⟨S, c, by simpa using Y.rep_top.graph o⟩

end System

end SteinbergRankThree.Bundles.DeFinettiTheory
