import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.ExactMaps

noncomputable section

namespace SteinbergRankThree.Bundles.DeFinettiTheory

open GaussianFoundations Lin.Sub Filter Topology
open GaussianFoundations.Laurent (Op)
open GaussianFoundations.TestsBoundedBy (move move_eq exists_move_eq)

variable {M N : Lin} {ι κ α I : Type} [Finite ι] [Finite κ] [Finite α]

def stable (r : Op N) : Class N where
  Mem X := ∀ x ∈ X, (fun k => r (x k)) ∈ X
  top _ _ := trivial
  inf a b x m := ⟨a x m.1, b x m.2⟩
  map {_ _ _ _ f _} a := fun _ ⟨x, m, e⟩ => ⟨_, a x m, funext fun k => e ▸ f.app_natural (r : N.M →+ N.M) x k⟩
  comap {_ _ _ _ f _} a x m := mem_comap.2 (by convert a _ m using 1; exact funext (f.app_natural (r : N.M →+ N.M) x))

theorem exists_induced (S : Subquot N α) {r : Op N} (t : stable r S.top) (b : stable r S.bot) : ∃ s : Op S.lin, s.graph = S.lax r.graph ∧
    ∀ x : S.top, s (S.cls (fun _ => x) ()) = S.cls (fun _ => ⟨_, t _ x.2⟩) () := by
  let u (x : S.top) : S.top := ⟨_, t _ x.2⟩
  let c (x : S.top) : S.lin.M := S.cls (fun _ : Unit => x) ()
  have c' (y) : ∃ x, c x = y := let ⟨x, e⟩ := S.cls_surjective fun _ : Unit => y; ⟨x (), congrFun e ()⟩
  have g (x) : Sum.elim (fun _ => c x) (fun _ => c (u x)) ∈ S.lax r.graph :=
    (S.mem_induce).2 ⟨Sum.elim (fun _ => x) fun _ => u x, mem_left.2 fun _ => mem_graph.2 rfl, by ext (_ | _) <;> rfl⟩
  have z {x} : c x = 0 ↔ x.1 ∈ S.bot := 
    Laurent.unit_fun_eq.symm.trans ((S.cls_eq_zero (t := fun _ : Unit => x)).trans (mem_right.trans Unique.forall_iff))
  obtain ⟨s, e⟩ := (Op.exists_graph (Γ := S.lax r.graph)).2 ⟨top_unique fun y _ => by
    obtain ⟨x, e⟩ := c' (y ()); exact mem_map_fst.2 ⟨_, e ▸ g x⟩, le_bot_iff.1 fun y m => by
      obtain ⟨x, m, e⟩ := (S.mem_induce).1 (mem_comap.1 m)
      have := b _ (z.1 (show S.cls x (.inl ()) = 0 by simp [e]))
      have := (z (x := x (.inr ()))).2 (by convert this using 1; exact funext fun a => (mem_graph.1 (mem_left.1 m a)).symm)
      exact funext fun _ => by simpa using (congrFun e (.inr ())).symm.trans this⟩
  exact ⟨s, e, fun x => mem_graph.1 (e ▸ g x)⟩

theorem exists_inducedHom (S : Subquot N α) {R : Type*} [Ring R] (r : R →+* Op N) (t : ∀ a, stable (r a) S.top) (b : ∀ a, stable (r a) S.bot) :
    ∃ s : R →+* Op S.lin, ∀ a, (s a).graph = S.lax (r a).graph ∧ ∀ {ι : Type} [Finite ι] {X : N.Sub ι}, stable (r a) X → stable (s a) (S.lax X) := by
  choose s g v using fun a => exists_induced S (t a) (b a)
  have ext {p q : Op S.lin} (h : ∀ x : S.top, p (S.cls (fun _ => x) ()) = q (S.cls (fun _ => x) ())) : p = q := Op.ext fun y =>
    let ⟨x, e⟩ := S.cls_surjective fun _ : Unit => y; (congrFun e () : _ = y) ▸ h (x ())
  refine ⟨.mk' ⟨⟨s, ext (by simp [v])⟩, fun _ _ => ext (by simp [v])⟩ fun _ _ => ext fun _ => ?_, fun a => ⟨g a, fun h _ n => ?_⟩⟩
  · simp [v]; rfl
  obtain ⟨x, m, rfl⟩ := S.mem_induce.1 n
  exact S.mem_induce.2 ⟨fun k => ⟨_, t a _ (x k).2⟩, (stable _).left h _ m, funext fun k => (v a _).symm⟩

variable [Ranked N] {l : Filter I} {L : I → Lin} [∀ i, Ranked (L i)]

theorem proper_iff {B : N.Sub α} : ⊥ < B ∧ B < ⊤ ↔ rk B ∈ Set.Ioo 0 (Nat.card α : ℝ) := ⟨fun h => by simpa using weights h,
  fun ⟨p, q⟩ => ⟨bot_lt_iff_ne_bot.2 fun e => by simp [e] at p, lt_top_iff_ne_top.2 fun e => by simp [e] at q⟩⟩

variable (N l L) in
structure Limits where
  Rel : ∀ {ι : Type} [Finite ι], N.Sub ι → (∀ i, (L i).Sub ι) → Prop
  top {ι : Type} [Finite ι] : Rel (⊤ : N.Sub ι) fun _ => ⊤
  inf {ι : Type} [Finite ι] {X Y : N.Sub ι} {X' Y'} : Rel X X' → Rel Y Y' → Rel (X ⊓ Y) fun i => X' i ⊓ Y' i
  map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X X'} : Rel X X' → Rel (X.map f) fun i => (X' i).map f
  comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X X'} : Rel X X' → Rel (X.comap f) fun i => (X' i).comap f
  tendsto {ι : Type} [Finite ι] {X : N.Sub ι} {X'} : Rel X X' → Tendsto (fun i => rk (X' i)) l (𝓝 (rk X))

namespace Limits

variable (R : Limits N l L) {X Y : N.Sub ι}

theorem bot : R.Rel (⊥ : N.Sub ι) fun _ => ⊥ := by
  convert R.map (0 : Mat ι ι) R.top <;> ext <;> simp [eq_comm]

theorem sup {X' Y'} (a : R.Rel X X') (b : R.Rel Y Y') : R.Rel (X ⊔ Y) fun i => X' i ⊔ Y' i := by
  simp only [Lin.Sub.sup_eq_map]; exact R.map _ (R.inf (R.comap _ a) (R.comap _ b))

theorem pi {X : κ → N.Sub ι} {X' : κ → _} (a : ∀ k, R.Rel (X k) (X' k)) : R.Rel (.pi X) fun i => .pi (X' · i) := by
  classical
  cases nonempty_fintype κ
  have (s : Finset κ) : R.Rel (s.inf fun k => (X k).comap (.pull (k, ·))) fun i => s.inf fun k => (X' k i).comap (.pull (k, ·)) := by
    induction s using Finset.induction with
    | empty => exact R.top
    | insert k s _ h => simpa using R.inf (R.comap _ (a k)) h
  convert this .univ <;> ext <;> simp

theorem right {X'} (a : R.Rel X X') (κ : Type) [Finite κ] : R.Rel (X.right κ) fun i => (X' i).right κ := R.pi fun _ => a

theorem prod {Y : N.Sub κ} {X' Y'} (a : R.Rel X X') (b : R.Rel Y Y') : R.Rel (X.prod Y) fun i => (X' i).prod (Y' i) := R.inf (R.comap _ a) (R.comap _ b)

def restrict {J : Type} {m : Filter J} (e : J → I) (t : Tendsto e m l) : Limits N m fun j => L (e j) where
  Rel X Y := ∃ X', R.Rel X X' ∧ ∀ j, X' (e j) = Y j
  top := ⟨_, R.top, fun _ => rfl⟩
  inf := fun ⟨_, a, e⟩ ⟨_, b, d⟩ => ⟨_, R.inf a b, by simp [e, d]⟩
  map f _ _ := fun ⟨_, a, e⟩ => ⟨_, R.map f a, by simp [e]⟩
  comap f _ _ := fun ⟨_, a, e⟩ => ⟨_, R.comap f a, by simp [e]⟩
  tendsto := fun ⟨_, a, e⟩ => by simpa [Function.comp_def, e] using (R.tendsto a).comp t

def subquot (S : Subquot N α) (S' : ∀ i, Subquot (L i) α) (t : R.Rel S.top fun i => (S' i).top) (b : R.Rel S.bot fun i => (S' i).bot) :
    Limits S.lin l fun i => (S' i).lin where
  Rel Y Y' := R.Rel (S.lift Y) fun i => (S' i).lift (Y' i)
  top := by intros; simpa using R.right t _
  inf x y := by simpa using R.inf x y
  map f _ _ x := by simpa only [Subquot.lift_map] using R.sup (R.map _ x) (R.right b _)
  comap f _ _ x := by simpa only [Subquot.lift_comap] using R.inf (R.comap _ x) (R.right t _)
  tendsto x := by
    simp only [Subquot.rk_eq]
    exact ((R.tendsto x).sub ((R.tendsto b).const_mul _)).div ((R.tendsto t).sub (R.tendsto b)) S.size_pos.ne'

theorem subquot_lax {S : Subquot N α} {S' t b X'} (a : R.Rel X X') : (R.subquot S S' t b).Rel (S.lax X) fun i => (S' i).lax (X' i) := by
  simp only [subquot, Subquot.lax_apply, Subquot.lift_induce]
  refine R.sup (R.inf ?_ (R.right t _)) (R.right b _)
  convert R.comap (.pull Prod.swap) (R.right a α) <;> ext <;> simp

end Limits

variable [Sited M]

namespace State

theorem _root_.SteinbergRankThree.Bundles.DeFinettiTheory.on_move_image (e : Site ↪ Site) {S} {X : M.Sub ι} (o : On S X) : On (e '' S) (move e X) := by
  obtain ⟨T, l, c, o⟩ := On.exists_countable o
  obtain ⟨g, q⟩ := Site.exists_extend c e.injective.injOn
  rw [move_eq o q]; exact On.mono (On.image o g) fun _ ⟨s, m, r⟩ => ⟨s, l m, (q s m).symm.trans r⟩

theorem exists_net {P : Set (State M)} {s} (m : s ∈ closure P) : ∃ (I : Type) (l : Filter I) (_ : l.NeBot) (t : I → State M)
    (R : Limits s.N l fun i => (t i).N), (∀ i, t i ∈ P) ∧ ∀ {ι : Type} [Finite ι] (X : M.Sub ι), R.Rel (s.φ X) fun i => (t i).φ X := by
  rw [inducing.closure_eq_preimage_closure_image] at m
  choose t p e using fun x : type '' P => x.2
  have l : Tendsto t ((𝓝 s.type).comap Subtype.val) (𝓝 s) := inducing.tendsto_nhds_iff.2 (by simpa [Function.comp_def, e] using tendsto_comap)
  let F := formulas fun o : Option _ => (o.elim s t).φ
  refine ⟨_, _, mem_closure_iff_comap_neBot.1 m, t, ⟨fun X Y => ∃ Z, F Z ∧ Z none = X ∧ ∀ i, Z (some i) = Y i, ⟨_, F.top, rfl, fun _ => rfl⟩,
    fun ⟨_, a, e, d⟩ ⟨_, b, e', d'⟩ => ⟨_, F.inf a b, congr($e ⊓ $e'), fun i => congr($(d i) ⊓ $(d' i))⟩,
    fun f _ _ ⟨_, a, e, d⟩ => ⟨_, F.map (f := f) a, congrArg _ e, fun i => congrArg _ (d i)⟩,
    fun f _ _ ⟨_, a, e, d⟩ => ⟨_, F.comap (f := f) a, congrArg _ e, fun i => congrArg _ (d i)⟩, ?_⟩, p,
    fun X => ⟨_, formulas_value _ X, rfl, fun _ => rfl⟩⟩
  rintro _ _ _ Y ⟨Z, ⟨A, a⟩, rfl, d⟩
  simp only [← d, ← a]; exact ((continuous_eval A).tendsto s).comp l

theorem cut_closure {P : Set (State M)} (h : ∀ s ∈ P, ∀ (c : s.Cut) b, c.state b ∈ P) : ∀ s ∈ closure P, ∀ (c : s.Cut) b, c.state b ∈ closure P := by
  intro s m c b
  obtain ⟨I, l, _, t, R, p, r⟩ := exists_net ((isOpen_Ioo.preimage (continuous_eval c.B)).inter_closure ⟨proper_iff.1 c.proper, m⟩)
  have q (i) := proper_iff.2 (p i).1
  have := R.map c.B.p (R.comap c.B.f (r c.B.X))
  let R' := R.subquot (piece c.proper b) (fun i => piece (q i) b) (by cases b; exacts [R.top, this]) (by cases b; exacts [this, R.bot])
  exact mem_closure_of_tendsto (b := l) (f := fun i => Cut.state ⟨c.B, c.e, c.off, q i⟩ b)
    (inducing.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun _ => R'.tendsto (R'.comap _ (R.subquot_lax (r _))))) (.of_forall fun i => h _ (p i).2 ..)

end State

end SteinbergRankThree.Bundles.DeFinettiTheory
