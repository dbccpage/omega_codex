import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.RaySubspaces

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory RamanujanBound Grand.Limit Products.Lat Products.Lat.Stage Topology Products.Union
open Filter hiding principal map comap
open HeartRankSequence.Space (Wide IsMap push pull)
open Order.Ideal (principal principal_le_iff)
variable {P ι γ : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {x : F.Axis} {g g' e : Point} {u : ℚ≥0} {θ : ℝ}
  {p : RowRelationData W x} {I J : W.Part} {S : Scene p u θ} {l : Filter γ} {Q Q' : S.rowRankSequence.Space} {𝒟 : Family W}

def Net (l : Filter γ) (f : γ → Q.Sub) : Prop := ∃ I k, Wide I ∧ Tendsto k l (large I) ∧ ∀ᶠ x in l, f x ≋ k x

namespace Net
variable {f : γ → Q.Sub} {φ : ∀ n, Q.V n ⟶ Q'.V n}

theorem of {I} (h : Wide I) (t : Tendsto f l (large I)) : Net l f := ⟨I, f, h, t, .of_forall fun _ => .rfl⟩
theorem top : Net l fun _ => (⊤ : Q.Sub) := of (HeartRankSequence.Space.Seen.wide ⟨_, .top⟩) (large_const _)
theorem congr {k} (h : Net l f) (e : ∀ x n, f x n = k x n) : Net l k := (funext fun x => funext (e x) : f = k) ▸ h

theorem wide [l.NeBot] {J} (t : Tendsto f l (large J)) : Net l f → Wide J := fun ⟨I, k, h, s, e⟩ =>
  h.alike ⟨.of_frequently (t.frequently ((e.and (s (eventually_mem I))).mono fun _ h => (within_principal.2 h.1.1).mono le_rfl (principal_le_iff.2 h.2)).frequently),
    .of_frequently (s.frequently ((e.and (t (eventually_mem J))).mono fun _ h => (within_principal.2 h.1.2).mono le_rfl (principal_le_iff.2 h.2)).frequently)⟩

theorem push (m : IsMap φ) : Net l f → Net l fun x => push φ (f x) := fun ⟨I, _, h, s, e⟩ =>
  ⟨_, _, h.map m, (tendsto_image _ I).comp s, e.mono fun _ => (HeartRankSequence.Space.shrinks_push φ).alike⟩

theorem cut {U : ι → Type} [∀ n, AddCommGroup (U n)] [∀ n, Module (W.Y n).Cᵐᵒᵖ (U n)] [∀ n, Module.Finite (W.Y n).Cᵐᵒᵖ (U n)]
    {π : ∀ n, U n →ₗ[(W.Y n).Cᵐᵒᵖ] Q.V n} {N : γ → ∀ n, Submodule (W.Y n).Cᵐᵒᵖ (U n)}
    (h : Net (Q := Q) l fun x n => (N x n).map (π n)) {b : p.Place g} (o : S.Over Q' b) (m : IsMap φ) (f : ∀ n, U n →ₗ[(W.Y n).Cᵐᵒᵖ] (W.M n).obj (b.a n))
    (comm : ∀ n, (φ n).hom ∘ₗ π n = o.π n ∘ₗ f n) {A : γ → W.Sub} (t : Tendsto A l (large J)) (mem : p.rel ∈ J) (wide : Wide (o.part J)) :
    Net (Q := Q) l fun x n => (N x n ⊓ ((A x n).1 _).comap (f n)).map (π n) := by
  obtain ⟨I, k, h, s, e⟩ := h
  refine ⟨_, _, h.meet m wide, Union.tendsto_inf s ((tendsto_image _ _).comp ((tendsto_image _ J).comp t)), ?_⟩
  filter_upwards [e, t (eventually_ge mem)] with x e le
  have eq (n) : (N x n).map (π n) ⊓ pull φ (o.sub (A x)) n = (N x n ⊓ ((A x n).1 _ ⊔ (S.Z n).1 _).comap (f n)).map (π n) := by
    rw [Submodule.map_inf_eq_map_inf_comap, pull, ← Submodule.comap_comp, comm, Submodule.comap_comp, Scene.Over.sub, Submodule.comap_map_eq, o.ker]
  refine .trans ⟨.of_le fun n => le_trans (by gcongr; exact le_sup_left) (eq n).ge, le_of_tendsto_of_tendsto' (HeartRankSequence.Space.tendsto_ex ..) (S.near b) fun n => ?_⟩ (e.inf .rfl)
  rw [HeartRankSequence.Space.term, div_div_div_cancel_right₀ (S.pos n).ne']
  refine div_le_div_of_nonneg_right (congr(xs $(eq n) _).trans_le ?_) (W.pos n).le
  grw [relLength_map_le₂, relLength_inf_le₂, relLength_eq_zero_of_le inf_le_left, relLength_mono₂ inf_le_right le_rfl, relLength_comap_le₂, sup_comm, relLength_sup_self, zero_add]
  exact relLength_mono₂ le_rfl (le n _)

end Net

inductive RowRelationData.Made (p : RowRelationData W x) : Point → W.Part → Prop
  | rel {g : Point} : p.Made g (principal p.rel)
  | image {g e : Point} (v : W.Endo e) : (∀ i, p.low i < g i) → (∀ n, p.Op n (v.u n)) → p.Made (g + e) (principal (v.push ⊤))
  | iSup {g : Point} {κ : Type} {I : κ → W.Part} : (∀ k, p.Made g (I k)) → p.Made g (⨆ k, I k)
  | near {g : Point} {I J : W.Part} : gap g I J = 0 → p.Made g J → p.Made g I

theorem RowRelationData.Made.sup (h : p.Made g I) (k : p.Made g J) : p.Made g (I ⊔ J) := sup_eq_iSup I J ▸ .iSup (Bool.rec k h)

structure RowRelationData.Suits (p : RowRelationData W x) (𝒟 : Family W) : Prop where
  fine : 𝒟.IsFine
  ne : x.i ≠ .slow
  low : p.low ≤ 𝒟.low
  le : p.rel ≤ 𝒟.base
  op {e : Point} {v : W.Endo e} : 𝒟.Op v → ∀ n, p.Op n (v.u n)
  bot {g : Point} : 𝒟.Has g → p.Made g 𝒟.bot
  span {g : Point} (t : Point) : 𝒟.Has g → Sits (g + t) 𝒟.bot (Stage.span t 𝒟.bot)

structure RowRelationData.Fits (p : RowRelationData W x) (𝒟 : Family W) : Prop extends p.Suits 𝒟 where
  atom {g : Point} {I : W.Part} : 𝒟.Has g → 𝒟.Atom g I → p.Made g I ∨ ∃ 𝒟', p.Suits 𝒟' ∧ 𝒟'.Atom = ⊥ ∧ 𝒟'.Def g I

namespace RowRelationData.Suits
variable (fits : p.Suits 𝒟)
include fits
theorem has (h : 𝒟.Has g) (i) : p.low i < g i := (fits.low i).trans_lt (h i)
theorem mem (h : 𝒟.Def g I) : p.rel ∈ I := h.bot_le fits.fine fits.le
theorem tame (h : 𝒟.Def g I) : I.IsTame g := (fits.fine.plain h).tame
end RowRelationData.Suits

namespace Scene

theorem Over.ex_le {a : p.Place g} (o : S.Over Q a) (e : a.a = F.deg g) (I J) : ex (o.part I) (o.part J) ≤ exc g I J :=
  le_of_tendsto_of_tendsto' (Spans.large_ex ((tendsto_image _ I).comp tendsto_fst) ((tendsto_image _ J).comp tendsto_snd)) (tendsto_excess_large tendsto_fst tendsto_snd g) fun N =>
    le_of_tendsto_of_tendsto' (o.tendsto N.1 N.2) (tendsto_excess₂ g N.1 N.2) (e ▸ term_mono le_rfl le_sup_left _)

theorem exists_places (has : ∀ i, p.low i < g i) {κ : Type} [Fintype κ] {e : κ → Point} {s : κ → ι → Deg H} (h : ∀ k, F.Near (e k) (s k)) :
    ∃ a : p.Place g, ∀ k n, IsConvex (a.a n + s k n - F.deg p.low n).1 :=
  (exists_above has (s := fun k => F.deg (g + e k) - s k) fun k => (h k).neg.congr).imp fun a l k n => by
    rw [show a.a n + s k n - F.deg p.low n = a.a n - (F.deg (g + e k) n - s k n) + (F.deg (g + e k) n - F.deg p.low n) by abel]
    exact Divisors.add_mem (l k n) ((RowRelationData.Place.of fun i => (has i).trans_le le_self_add).high n)

abbrev _root_.FormsAsCovers.Summit.Products.Spans.RowRelationData.Place.move (a : p.Place g) {s} (h : F.Near e s) (c : ∀ n, IsConvex (a.a n + s n - F.deg p.low n).1) : p.Place (g + e) :=
  ⟨fun n => a.a n + s n, a.near.near_add h, c, fun i => (a.has i).trans_le le_self_add⟩

theorem IsWide.top : S.IsWide g ⊤ := fun a => (S.first a).part_top.symm ▸ .top

theorem IsWide.map (h : S.IsWide g I) (tame : I.IsTame g) (has : ∀ i, p.low i < g i) (v : W.Endo e) (op : ∀ n, p.Op n (v.u n)) : S.IsWide (g + e) (v.map I) := by
  obtain ⟨a, c⟩ := exists_places has fun _ : Unit => v.near
  refine isWide_of (a := a.move v.near (c ())) ?_ (tame.map a.pos v)
  rw [← (S.first a).map_part (S.first _) (φ := (S.hom a (a.move v.near (c ())) v op fun _ => rfl).φ) v (fun _ => rfl) fun _ => rfl]
  exact (h a).map (Ray.Hom.isMap _)

theorem isWide_of_made (h : p.Made g I) (has : ∀ i, p.low i < g i) : Wide ((S.first (.of has)).part I) := by
  have bot {Q : S.rowRankSequence.Space} {I : Q.Part} (h : I ≤ principal ⊥) : Wide I :=
    (HeartRankSequence.Space.Seen.wide (HeartRankSequence.Space.Low.bot.imp fun _ => And.left)).alike ⟨.of_le h, .of_le (principal_le_iff.2 I.bot_mem)⟩
  induction h with
  | rel => exact bot ((image_principal ..).trans (congrArg _ (Over.sub_eq_bot _ S.le))).le
  | image v h op =>
    rw [← v.map_principal, Order.Ideal.principal_top]
    exact IsWide.top.map (Order.Ideal.principal_top (P := W.Sub) ▸ frequently_principal (.top fun i => (h i).pos)) h v op _
  | @iSup _ κ _ _ ih => rw [(S.first _).gc.l_iSup]; obtain _ | _ := isEmpty_or_nonempty κ; exacts [bot (iSup_le isEmptyElim), .iSup (ih · has)]
  | near z _ ih => exact (ih has).alike ((gap_eq_zero.1 z).imp (Over.ex_le _ rfl ..).trans (Over.ex_le _ rfl ..).trans)

theorem wide_solve (fits : p.Suits 𝒟) {α β : Type} [Fintype α] [Fintype β] {s I J i₀} {e : α → Point} {f : β → Point} (h : 𝒟.IsSystem s e f i₀) (has : 𝒟.Has g) (hI : ∀ i, p.rel ∈ I i ∧ S.IsWide (g + e i) (I i))
    (hJ : ∀ j, p.rel ∈ J j ∧ S.IsWide (g + f j) (J j)) : ∃ a : p.Place g, Wide ((S.first a).part (solve s I J i₀)) := by
  obtain ⟨a, c⟩ := exists_places (fits.has has) (e := Sum.elim e f) (s := Sum.elim (fun i n => (s n).a i) fun j n => (s n).b j) (Sum.rec (h.left · |>.2) (h.right · |>.2))
  let src (i) := a.move (h.left i).2 (c (.inl i)); let tgt (j) := a.move (h.right j).2 (c (.inr j))
  let Q := HeartRankSequence.Space.pi (S.space <| src ·)
  let π (n) : (∀ i, (W.M n).obj (a.a n + (s n).a i)) →ₗ[(W.Y n).Cᵐᵒᵖ] Q.V n := .piMap fun i => (S.first (src i)).π n
  let l := Filter.pi (large <| I ·) ×ˢ Filter.pi (large <| J ·)
  have this (j i n) : ∃ φ f, HeartRankSequence.Space.Lifts (S.space (src i)) (S.space (tgt j)) n φ f ∧ ∀ w, φ ((S.first (src i)).π n w) = (S.first (tgt j)).π n (((s n).u j i).app _ _ w) := by
    obtain z | ⟨_, v, op, k⟩ := h.op j i
    · exact ⟨0, 0, by simp [HeartRankSequence.Space.Lifts], fun _ => by rw [z]; rfl⟩
    let f := S.hom (src i) (tgt j) v (fits.op op) fun n => by rw [(k n).1]; exact add_add_sub_cancel ..
    exact ⟨f.φ n, _, (f.isMap n).choose_spec, fun _ => by rw [← (k n).2]; rfl⟩
  choose φ _ lifts comm using this
  let cond (k : α ⊕ β) (x : (α → W.Sub) × (β → W.Sub)) (n) : Submodule (W.Y n).Cᵐᵒᵖ (∀ i, (W.M n).obj (a.a n + (s n).a i)) :=
    k.elim (fun i => ((x.1 i n).1 _).comap (.proj i)) fun j => ((x.2 j n).1 ((tgt j).a n)).comap (∑ i, ((s n).u j i).app _ _ ∘ₗ .proj (φ := fun i => (W.M n).obj (a.a n + (s n).a i)) i)
  have net (t : Finset (α ⊕ β)) : Net (Q := Q) l fun x n => (t.inf (cond · x n)).map (π n) := by
    induction t using Finset.cons_induction with
    | empty => exact Net.top.congr fun _ n => ((Submodule.map_top _).trans (LinearMap.range_eq_top.2 (.piMap fun _ => Submodule.mkQ_surjective _))).symm
    | cons k t _ ih =>
      simp only [Finset.inf_cons, inf_comm (cond k ..)]
      obtain i | j := k
      · exact ih.cut (S.first (src i)) (fun n => ⟨_, HeartRankSequence.Space.lifts_proj _ i n⟩) _ (fun _ => rfl) ((tendsto_eval_pi _ i).comp tendsto_fst) (hI i).1 ((hI i).2 _)
      refine ih.cut (S.first (tgt j)) (fun n => ⟨_, .sum fun i => (HeartRankSequence.Space.lifts_proj (S.space <| src ·) i n).comp (lifts j i n)⟩) _ (fun n => LinearMap.ext fun w => ?_)
        ((tendsto_eval_pi _ j).comp tendsto_snd) (hJ j).1 ((hJ j).2 _)
      simp only [ModuleCat.hom_sum, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
      exact Fintype.sum_congr _ _ fun i => comm j i n (w i)
  refine ⟨a, Net.wide (l := l) ((tendsto_image _ _).comp (tendsto_solve s (fun i => (tendsto_eval_pi _ i).comp tendsto_fst) (fun j => (tendsto_eval_pi _ j).comp tendsto_snd) i₀))
    (((net .univ).push (Q' := S.space a) fun n => ⟨_, (HeartRankSequence.Space.lifts_proj (S.space <| src ·) i₀ n).comp
      (Q'' := S.space a) ((S.view n).scalar_eq 1 ((src i₀).row n) (a.row n))⟩).congr fun x n => ?_)⟩
  rw [push, show Finset.univ.inf (cond · x n) = (s n).solutions (x.1 · n) (x.2 · n) (a.a n) from Submodule.ext fun w => by simp [cond, tgt, System.solutions, System.Solves]]
  simp only [Function.comp_apply, Over.sub, Sub.solve, System.solve, ← Submodule.map_comp]; rfl

theorem isWide_of_atoms (fits : p.Suits 𝒟) (atoms : ∀ {g I} (h : 𝒟.Has g), 𝒟.Atom g I → Wide ((S.first (.of (fits.has h))).part I)) (h : 𝒟.Def g I) : S.IsWide g I := by
  have bot {g} (h : 𝒟.Has g) : S.IsWide g 𝒟.bot := isWide_of (isWide_of_made (fits.bot h) (fits.has h)) (fits.tame (.bot h))
  have sup {g I} (h : 𝒟.Def g (I ⊔ 𝒟.bot)) {a : p.Place g} (k : Wide ((S.first a).part I)) : S.IsWide g (I ⊔ 𝒟.bot) :=
    isWide_of (a := a) (by rw [(S.first a).gc.l_sup]; exact k.sup (bot h.has a)) (fits.tame h)
  induction h with
  | top => exact .top
  | bot h => exact bot h
  | atom h k => exact sup (.atom h k) (atoms h k)
  | sSup n _ ih => have := n.to_subtype; intro a; rw [sSup_eq_iSup', (S.first a).gc.l_iSup]; exact .iSup fun I => ih _ I.2 a
  | inf _ k u v =>
    exact fun a => Net.wide ((tendsto_image _ _).comp (Union.tendsto_inf tendsto_fst tendsto_snd)) <|
      Net.cut («π» := (S.first a).π) (N := fun (x : W.Sub × W.Sub) n => (x.1 n).1 _) (.of (u a) ((tendsto_image _ _).comp tendsto_fst)) (S.first a) (φ := fun _ => 𝟙 _)
        (fun _ => ⟨𝟙 _, by simp [HeartRankSequence.Space.Lifts]⟩) (fun _ => .id) (fun _ => rfl) tendsto_snd (fits.mem k) (v a)
  | map z op k ih => exact sup (k.map z op) (ih.map (fits.tame k) (fits.has k.has) _ (fits.op op) (.of (fits.has (k.has.add _))))
  | @comap _ _ I v z op has k ih =>
    obtain ⟨a, c⟩ := exists_places (fits.has has) fun _ : Unit => v.near
    refine isWide_of (a := a) (Net.wide ((tendsto_image _ _).comp (tendsto_image _ I)) ?_) (fits.tame (.comap z op has k))
    exact (Net.cut (Q := S.space a) («π» := (S.first a).π) (N := ⊤) (Net.top.congr fun _ => congrFun (S.first a).sub_top.symm) (S.first _)
      (S.hom a (a.move v.near (c ())) v (fits.op op) fun _ => rfl).isMap (fun n => (v.u n).app _ _) (fun _ => rfl) tendsto_id (fits.mem k) (ih _)).congr fun _ _ => congrArg _ (top_inf_eq _)
  | solve h i j u v =>
    obtain ⟨a, k⟩ := wide_solve fits h (Family.Def.solve h i j).has (fun k => ⟨fits.mem (i k), u k⟩) fun k => ⟨fits.mem (j k), v k⟩
    exact sup (.solve h i j) k

theorem isWide (fits : p.Fits 𝒟) : 𝒟.Def g I → S.IsWide g I := isWide_of_atoms fits.1 fun h k => (fits.atom h k).elim (isWide_of_made · _)
  fun ⟨_, suits, e, h⟩ => isWide_of_atoms suits (by simp [e]) h _

end Scene
end FormsAsCovers.Summit.Products.Spans
