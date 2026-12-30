import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.LimitPiecesTorsion
import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.DeFinetti
import Gln.GaussianModel.SteinbergRankThree.Picard.AdicFields

namespace SteinbergRankThree.Bundles.DeFinettiTheory

open GaussianFoundations Maass RankTwoForms Lin.Sub Filter Topology Picard
open GaussianFoundations.Laurent (Op)
open GaussianFoundations.Galois (SitedFieldEmbedding)
open GaussianFoundations.TestsBoundedBy (move move_eq)

variable {M N K : Lin} [Sited M] [Ranked N] {ι α β I : Type} [Finite ι] [Finite α] [Finite β] {l : Filter I} {L : I → Lin} [∀ i, Ranked (L i)]

theorem Limits.tendsto_ranks (R : Limits N l L) {X : N.Sub ι} {b : α → _} {Y : N.Sub β} {X' Y'} {b' : α → _} (x : R.Rel X X')
    (h : ∀ a, R.Rel (b a) (b' a)) (k : R.Rel Y Y') : Tendsto (fun i => ranks (data (X' i) (b' · i) (Y' i))) l (𝓝 (ranks (data X b Y))) :=
  tendsto_pi_nhds.2 fun _ => R.tendsto (R.map _ (R.pi fun _ => R.prod x (R.prod (R.pi h) k)))

namespace State

def values (s : State M) : Class s.N where
  Mem X := formulas (fun _ : Unit => s.φ) fun _ => X
  top := Families.top _
  inf := Families.inf _
  map := Families.map _
  comap := Families.comap _

variable [Datum] [Tensor K] [ValuedField K] {γ : Bop K → M.Sub (Unit ⊕ Unit)} {s : State M}

def Torsion (γ : Bop K → M.Sub (Unit ⊕ Unit)) (s : State M) : Prop := ∀ T : Set Site, T.Countable →
  ∃ (I : Type) (l : Filter I) (_ : l.NeBot) (L : I → Lin) (_ : ∀ i, Ranked (L i)) (R : Limits s.N l L) (r : ∀ i, integers K T →+* Op (L i)),
    (∀ i, IsNilpotent (r i (uniformiser K T))) ∧ (∀ a, R.Rel (s.φ (γ a.1)) fun i => (r i a).graph) ∧
    ∀ ⦃ι : Type⦄ [Finite ι] (X : M.Sub ι), ∀ U ⊆ T, On Uᶜ X → ∃ Y, R.Rel (s.φ X) Y ∧ ∀ i a, a.1.On U → stable (r i a) (Y i)

theorem Torsion.cut (h : s.Torsion γ) (copy : ∀ (g : Equiv.Perm Site) a, γ (g • a) = perm g (γ a)) (c : s.Cut) (b) : (c.state b).Torsion γ := fun T t => by
  obtain ⟨g, q⟩ := Site.exists_extend t c.e.injective.injOn
  have im {U} (u : U ⊆ T) {a : Bop K} (o : a.On U) : (g • a).On (c.e '' U) := Set.image_congr (fun s m => q s (u m)) ▸ o.perm g
  let mv := (MulSemiringAction.toRingHom _ (Bop K) g).restrict (integers K T) (integers K (c.e '' T)) fun a m => ⟨(Bop.norm_perm g a).trans_le m.1, im le_rfl m.2⟩
  obtain ⟨I, l, _, L, _, R, r, nil, op, sub⟩ := h _ (t.image c.e)
  obtain ⟨B, rel, inv⟩ : ∃ B, R.Rel (c.B.eval s.φ) B ∧ ∀ i a, stable (r i a) (B i) := by
    obtain ⟨Y, y, h⟩ := sub c.B.X _ le_rfl (On.mono c.off (by simp))
    exact ⟨_, R.map _ (R.comap _ y), fun i a => (stable _).map ((stable _).comap (h i a a.2.2))⟩
  let J := {i | ⊥ < B i ∧ B i < ⊤}
  have : J ∈ l := ((R.tendsto rel).eventually (isOpen_Ioo.mem_nhds (proper_iff.1 c.proper))).mono fun _ => proper_iff.2
  let R₁ := R.restrict (Subtype.val : J → I) tendsto_comap
  have up {ι : Type} [Finite ι] {X : s.N.Sub ι} {Y} (h : R.Rel X Y) : R₁.Rel X (Y ·.1) := ⟨Y, h, fun _ => rfl⟩
  choose p e using fun i : J => exists_inducedHom (piece i.2 b) (r i) (fun a => by cases b; exacts [Class.top _, inv i a])
    fun a => by cases b; exacts [inv i a, Class.bot _]
  refine ⟨J, _, .comap_of_range_mem ‹_› (by simpa), _, _, R₁.subquot (piece c.proper b) (fun i => piece i.2 b)
    (by cases b; exacts [R₁.top, up rel]) (by cases b; exacts [up rel, R₁.bot]), fun i => (p i).comp mv, fun i => ?_, fun a => ?_, fun ι _ X U u o => ?_⟩
  · obtain ⟨n, z⟩ := nil i
    refine ⟨n, Op.eq_of_graph_le ?_⟩
    have k {N : Lin} : (0 : Op N).graph = Lin.Sub.prod ⊤ ⊥ := by ext; simp [mem_graph, Laurent.unit_fun_eq, eq_comm]
    rw [RingHom.comp_apply, show mv (uniformiser K T) = uniformiser K _ from Subtype.ext ((Bop.on_power ∅ 1).fixed (by simp)),
      ← _root_.map_pow, (e _ _).1, _root_.map_pow, z]; simp [k]
  · have o : On T (γ a) := (on_iff t).2 fun g f => by rw [← copy, a.2.2.fixed f]
    simp only [RingHom.comp_apply, (e _ _).1, Lax.comp_apply, move_eq o q, ← copy]; exact R₁.subquot_lax (up (op (mv a)))
  obtain ⟨Y, y, h⟩ := sub (move c.e X) _ (Set.image_mono u) (On.mono (on_move_image _ o) (Set.image_compl_subset c.e.injective))
  exact ⟨_, R₁.subquot_lax (up y), fun i a o => (e i _).2 (h i (mv a) (im u o))⟩

theorem Torsion.ranks_mem (h : s.Torsion γ) {S U : Set Site} (c : S.Countable) (u : U ⊆ S) (A : Formula M ι) (b : α → integers K S)
    {B : Formula M β} (o : On Uᶜ B.X) : ranks (data (A.eval s.φ) (fun a => s.φ (γ (b a))) (B.eval s.φ)) ∈
      closure (torsionRanks ι β (uniformiser K S) {b | b.1.On U} b) := by
  obtain ⟨I, l, _, L, _, R, r, nil, op, sub⟩ := h S c
  obtain ⟨X, x, -⟩ := sub A.X ∅ (by simp) (by simp)
  obtain ⟨Y, y, st⟩ := sub _ U u o
  refine mem_closure_of_tendsto (R.tendsto_ranks (R.map _ (R.comap _ x)) (fun a => op (b a)) (R.map _ (R.comap _ y))) (.of_forall fun i => ?_)
  let f : Op (L i) →+* (L i).Map Unit Unit := .mk' ⟨⟨toMap, by ext; simp⟩, fun _ _ => by ext; simp⟩ fun _ _ => by ext; simp
  simp only [← graph_toMap]
  exact ⟨⟨L i, f.comp (r i), (nil i).map f⟩, _, _, fun a m => (stable _).map ((stable _).comap (st i a m)), rfl⟩

theorem adic {E F : Lin} [Tensor E] [Tensor F] {φ : Lax M F} {copy} (h : of φ @copy ∈ closure {s | s.Torsion γ}) (i : SitedFieldEmbedding E F)
    (d : ∀ {ι : Type} [Finite ι] (X : E.Sub ι), (of φ @copy).values.closure (i X)) {j : SitedFieldEmbedding K E} (q : ∀ a, φ (γ a) = i (j (Bop.val a).graph)) :
    Picard.Adic j := fun S U c u ι α β _ _ _ X b Y o => by
  have y : i Y ∈ closure {Z | ∃ B : Formula M β, On Uᶜ B.X ∧ B.eval φ = Z} := Metric.mem_closure_iff.2 fun ε p => by
    obtain ⟨_, ⟨B, e⟩, near⟩ := Class.closure_iff.1 (d Y) ε p
    obtain ⟨T, l, t, fix⟩ := i.on o
    obtain ⟨V, v, x⟩ := exists_on B.X
    obtain ⟨g, f, off⟩ := Site.exists_move_off t v (c.mono u) (Set.subset_compl_iff_disjoint_right.1 l)
    rw [← (perm g).dist_eq, fix g f] at near
    exact ⟨_, ⟨{ B with X := perm g B.X }, On.compl (On.image x g) off, .trans (by simp [Formula.eval, copy]) (congrArg (perm g ·) (e ()))⟩, near⟩
  rw [show ranks (data X _ Y) = ranks (data (i X) (fun a => φ (γ (b a))) (i Y)) from funext fun t => by rw [ranks, ← i.rk_eq]; simp [ranks, data, q],
    ← closure_closure]
  refine map_mem_closure₂ (f := fun X Y => ranks (data X (fun a => φ (γ (b a))) Y)) (continuous_pi fun t => by unfold ranks data Function.uncurry; fun_prop) (d X)
    y fun X ⟨A, x⟩ Y ⟨B, o, y⟩ => ?_
  obtain rfl : _ = X := x ()
  subst y
  obtain ⟨I, l, _, t, R, p, r⟩ := exists_net h
  exact isClosed_closure.mem_of_tendsto (R.tendsto_ranks (R.map _ (R.comap _ (r _))) (fun _ => r _) (R.map _ (R.comap _ (r _))))
    (.of_forall fun i => (p i).ranks_mem c u A b o)

end State

end SteinbergRankThree.Bundles.DeFinettiTheory
