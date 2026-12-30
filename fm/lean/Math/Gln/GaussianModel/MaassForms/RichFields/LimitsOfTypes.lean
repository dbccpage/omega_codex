import Gln.GaussianModel.MaassForms.RichFields.Specialisation

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Equiv
variable {G H T : Type*} {Ω : Lin} {E : T → Lin} [Sited Ω] [∀ t, Sited (E t)] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {s : G → Type}
  [∀ g, Finite (s g)] {k F : SubField Ω} {l : Filter T} {j : ∀ t, PartialFieldEmb k (E t)} {A : ∀ g, Ω.Sub (s g)} {B : ∀ t g, (E t).Sub (s g)}
  {X X' : Ω.Sub ι} {Y Y' : ∀ t, (E t).Sub ι}

def TendsToType (l : Filter T) (j : ∀ t, PartialFieldEmb k (E t)) (B : ∀ t g, (E t).Sub (s g)) (A : ∀ g, Ω.Sub (s g)) : Prop :=
  ∀ ⦃α : Type⦄ [Finite α] (p : α → Perm Site) (g : α → G) (K), k K →
    Tendsto (fun t => rk (blockOf (B t) p g ⊓ j t K)) l (𝓝 (rk (blockOf A p g ⊓ K)))

def Tracks (l : Filter T) (j : ∀ t, PartialFieldEmb k (E t)) (B : ∀ t g, (E t).Sub (s g)) (A : ∀ g, Ω.Sub (s g)) (Y : ∀ t, (E t).Sub ι)
    (X : Ω.Sub ι) : Prop :=
  ∀ ε > 0, ∃ e : Expr k.toClass (fun p : Perm Site × G => s p.2) ι,
    dist X (e.eval (.id _) (allCopies A)) < ε ∧ ∀ᶠ t in l, dist (Y t) (e.eval (j t).toPHom (allCopies (B t))) < ε

namespace Tracks

theorem const (c : k X) : Tracks l j B A (j · X) X := fun ε pos =>
  (Expr.exists_const _ c).imp fun e v => by simp [v, pos.lt]

theorem gen (g) : Tracks l j B A (B · g) (A g) := fun ε pos =>
  (Expr.exists_gen k.toClass (fun p : Perm Site × G => s p.2) (1, g)).imp fun e v => by simp [v, allCopies, pos.lt]

theorem inf (h : Tracks l j B A Y X) (h' : Tracks l j B A Y' X') : Tracks l j B A (fun t => Y t ⊓ Y' t) (X ⊓ X') := fun ε pos => by
  obtain ⟨e, a, b⟩ := h _ (half_pos pos)
  obtain ⟨e', a', b'⟩ := h' _ (half_pos pos)
  refine (e.exists_inf e').imp fun _ v => ?_
  simp only [v]
  exact ⟨(dist_inf_inf ..).trans_lt (by linarith), (b.and b').mono fun t b => (dist_inf_inf ..).trans_lt (by linarith [b.1, b.2])⟩

theorem map (h : Tracks l j B A Y X) (f : Mat ι κ) : Tracks l j B A (fun t => (Y t).map f) (X.map f) := fun ε pos => by
  obtain ⟨e, a, b⟩ := h ε pos
  refine (e.exists_map f).imp fun _ v => ?_
  simp only [v]; exact ⟨(dist_map_le ..).trans_lt a, b.mono fun _ => (dist_map_le ..).trans_lt⟩

theorem comap (h : Tracks l j B A Y X) (f : Mat κ ι) : Tracks l j B A (fun t => (Y t).comap f) (X.comap f) := fun ε pos => by
  obtain ⟨e, a, b⟩ := h ε pos
  refine (e.exists_comap f).imp fun _ v => ?_
  simp only [v]; exact ⟨(dist_comap_le ..).trans_lt a, b.mono fun _ => (dist_comap_le ..).trans_lt⟩

theorem copy (h : Tracks l j B A Y X) (p : Perm Site) : Tracks l j B A (fun t => perm p (Y t)) (perm p X) := fun ε pos => by
  obtain ⟨e, h⟩ := h ε pos
  let e' : Expr k.toClass (fun p : Perm Site × G => s p.2) ι := ⟨e.α, fun a => (p * (e.g a).1, (e.g a).2), perm p e.K, k.perm_mem p e.const⟩
  have v {L : Lin} [Sited L] (j : PartialFieldEmb k L) (A : ∀ g, L.Sub (s g)) : e'.eval j.toPHom (allCopies A) = perm p (e.eval j.toPHom (allCopies A)) := by
    simp only [Expr.eval, Hom.map_relImage, Lax.map_sigma, ← j.map_perm p e.const, allCopies, ← perm_mul]; rfl
  refine ⟨e', ?_, by simpa only [v, Emb.dist_eq] using h.2⟩
  exact (congrArg _ (v (.refl k) A)).trans_lt (((perm p).dist_eq ..).trans_lt h.1)

theorem finsetInf {β : Type*} {X : β → Ω.Sub ι} {Y : ∀ t, β → (E t).Sub ι} (h : ∀ a, Tracks l j B A (Y · a) (X a)) (S : Finset β) :
    Tracks l j B A (fun t => S.inf (Y t)) (S.inf X) := by
  induction S using Finset.cons_induction with
  | empty => simpa using const (l := l) (j := j) (A := A) (B := B) (k.top (ι := ι))
  | cons a S _ ih => simpa only [Finset.inf_cons] using (h a).inf ih

theorem sigma {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ a, Ω.Sub (ι a)} {Y : ∀ t a, (E t).Sub (ι a)} (h : ∀ a, Tracks l j B A (Y · a) (X a)) :
    Tracks l j B A (fun t => .sigma (Y t)) (.sigma X) := finsetInf (fun a => (h a).comap _) _

theorem prod {X' : Ω.Sub κ} {Y' : ∀ t, (E t).Sub κ} (h : Tracks l j B A Y X) (h' : Tracks l j B A Y' X') :
    Tracks l j B A (fun t => (Y t).prod (Y' t)) (X.prod X') := (h.comap _).inf (h'.comap _)

theorem sup (h : Tracks l j B A Y X) (h' : Tracks l j B A Y' X') : Tracks l j B A (fun t => Y t ⊔ Y' t) (X ⊔ X') := by
  simpa only [Lin.Sub.sup_eq_map] using (h.prod h').map (.fst + .snd)

theorem of_near (h : ∀ ε > 0, ∃ X' Y', Tracks l j B A Y' X' ∧ dist X X' < ε ∧ ∀ᶠ t in l, dist (Y t) (Y' t) < ε) : Tracks l j B A Y X := by
  intro ε pos
  obtain ⟨X', Y', h, a, b⟩ := h _ (half_pos pos)
  obtain ⟨e, a', b'⟩ := h _ (half_pos pos)
  exact ⟨e, (dist_triangle _ X' _).trans_lt (by linarith), (b.and b').mono fun t b => (dist_triangle _ (Y' t) _).trans_lt (by linarith [b.1, b.2])⟩

end Tracks

namespace TendsToType

theorem of_tendsto {Ω' : Lin} [Sited Ω'] {j : PartialFieldEmb k Ω'} {A' : ∀ g, Ω'.Sub (s g)} {B : T → ∀ g, Ω'.Sub (s g)} (h : SameType j A A')
    (b : ∀ g, Tendsto (B · g) l (𝓝 (A' g))) : TendsToType l (fun _ => j) B A := fun _ _ p g K c =>
  h p g K c ▸ (continuous_rk.tendsto _).comp ((tendsto_blockOf b p g).inf_nhds tendsto_const_nhds)

variable (h : TendsToType l j B A)
include h

theorem rk_eval (e : Expr k.toClass (fun p : Perm Site × G => s p.2) ι) :
    Tendsto (fun t => rk (e.eval (j t).toPHom (allCopies (B t)))) l (𝓝 (rk (e.eval (.id _) (allCopies A)))) := by
  simp only [Expr.rk_eval, PHom.id_apply, PartialRankEmbedding.rk_eq _ (k.comap e.const)]
  have := h (fun a => (e.g a).1) fun a => (e.g a).2
  exact ((this _ (k.map e.const)).sub (this _ (k.comap e.const))).add_const _

theorem tendsto_rk (y : Tracks l j B A Y X) : Tendsto (fun t => rk (Y t)) l (𝓝 (rk X)) := Metric.tendsto_nhds.2 fun ε pos => by
  obtain ⟨e, a, b⟩ := y (ε / 3) (by positivity)
  filter_upwards [b, Metric.tendsto_nhds.1 (h.rk_eval e) (ε / 3) (by positivity)] with t b c
  have a := (abs_rk_sub_le ..).trans_lt a
  have b := (abs_rk_sub_le ..).trans_lt b
  simp only [Real.dist_eq, abs_lt] at a b c ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

theorem tendsto_dist (y : Tracks l j B A Y X) (y' : Tracks l j B A Y' X') : Tendsto (fun t => dist (Y t) (Y' t)) l (𝓝 (dist X X')) := by
  simpa only [dist_eq_rk] using (h.tendsto_rk (y.sup y')).sub (h.tendsto_rk (y.inf y'))

theorem of_tracks {r : H → Type} [∀ a, Finite (r a)] {X : ∀ a, Ω.Sub (r a)} {Y : ∀ t a, (E t).Sub (r a)}
    (y : ∀ a, Tracks l j B A (Y · a) (X a)) : TendsToType l j Y X := fun _ _ p g _ c =>
  h.tendsto_rk ((Tracks.sigma fun a => (y (g a)).copy (p a)).inf (.const c))

def field (x : ∀ t, PPoint F (E t)) : SubField Ω :=
  have key {ι : Type} [Finite ι] {X : Ω.Sub ι} {Y} (m : F X) (y : Tracks l j B A Y X) (c : ∀ t, x t X ≤ Y t ∨ Y t ≤ x t X) :
      Tracks l j B A (x · X) X := .of_near fun ε pos => ⟨X, Y, y, by simpa, (Metric.tendsto_nhds.1 (h.tendsto_rk y) ε pos).mono fun t d => by
    rw [Real.dist_eq, abs_lt, ← (x t).rk_eq m] at d
    obtain c | c := c t <;> linarith [dist_of_le c, dist_comm (Y t) (x t X), d.1, d.2]⟩
  { toClass := F.sep (fun X => Tracks l j B A (x · X) X) (fun {ι} _ => by simpa using Tracks.const (l := l) (j := j) (A := A) (B := B) (k.top (ι := ι)))
      (fun _ _ m n a b => key (F.inf m n) (a.inf b) fun t => .inl ((x t).inf_le m n))
      (fun f _ m a => key (F.map m) (a.map f) fun t => .inr ((x t).map_le f m))
      fun f _ m a => key (F.comap m) (a.comap f) fun t => .inl ((x t).comap_le f m)
    closed ι _ := isClosed_of_closure_subset fun X c =>
      have m : F X := closure_minimal (fun _ h => And.left h) (F.closed ι) c
      ⟨m, Tracks.of_near fun ε pos =>
        let ⟨X', y, d⟩ := Metric.mem_closure_iff.1 c ε pos
        ⟨X', _, y.2, d, .of_forall fun t => ((x t).dist_le m y.1).trans_lt d⟩⟩
    perm_mem p X y := ⟨F.perm_mem p y.1, by simpa only [PPoint.map_perm _ p y.1] using Tracks.copy y.2 p⟩ }

theorem field_apply {x : ∀ t, PPoint F (E t)} : h.field x X ↔ F X ∧ Tracks l j B A (x · X) X := .rfl

theorem tracks {r : H → Type} [∀ a, Finite (r a)] {C : ∀ a, Ω.Sub (r a)} {x : ∀ t, PPoint (k.adjoin C) (E t)} (e : ∀ t, (x t).Extends (j t))
    (gen : ∀ a, Tracks l j B A (x · (C a)) (C a)) (m : k.adjoin C X) : Tracks l j B A (x · X) X :=
  ((SubField.adjoin_le (F := h.field x)).2
    ⟨fun _ _ X c => ⟨SubField.adjoin_const c, by simpa only [(e _).eq c] using Tracks.const (l := l) (j := j) (A := A) (B := B) c⟩,
      fun a => ⟨k.adjoin_self C a, gen a⟩⟩ m).2

end TendsToType

def BecomeGeneric (l : Filter T) (x : ∀ t, PPoint F (E t)) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃X Y : Ω.Sub ι⦄, F X → F Y → Tendsto (fun t => rk (x t X ⊓ x t Y)) l (𝓝 (rk (X ⊓ Y)))

theorem TendsToType.becomeGeneric {x : ∀ t, PPoint F (E t)} (h : TendsToType l j (fun t g => x t (A g)) A) (e : ∀ t, (x t).Extends (j t))
    (gen : F = k.adjoin A := by rfl) : BecomeGeneric l x := by
  subst gen
  exact fun _ _ _ _ m n => h.tendsto_rk ((h.tracks e (Tracks.gen (B := fun t g => x t (A g))) m).inf (h.tracks e (Tracks.gen (B := fun t g => x t (A g))) n))

structure NearValues (l : Filter T) (x : ∀ t, PPoint F (E t)) (X : Ω.Sub ι) (Y : ∀ t, (E t).Sub ι) : Prop where
  mem : F X
  tendsto : Tendsto (fun t => dist (x t X) (Y t)) l (𝓝 0)

namespace NearValues
variable {x : ∀ t, PPoint F (E t)}

theorem self (m : F X) : NearValues l x X (x · X) := ⟨m, by simp [tendsto_const_nhds]⟩

theorem of_le (y : NearValues l x X Y) {u : T → ℝ} (z : Tendsto u l (𝓝 0)) (d : ∀ t, dist (Y t) (Y' t) ≤ u t) : NearValues l x X Y' :=
  ⟨y.mem, squeeze_zero (fun _ => dist_nonneg) (fun t => (dist_triangle _ (Y t) _).trans (add_le_add le_rfl (d t))) (by simpa using y.tendsto.add z)⟩

theorem tendsto_rk (y : NearValues l x X Y) : Tendsto (fun t => rk (Y t)) l (𝓝 (rk X)) :=
  tendsto_const_nhds.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun t => (x t).rk_eq y.mem ▸ abs_rk_sub_le ..) y.tendsto)

end NearValues

namespace BecomeGeneric
variable {x : ∀ t, PPoint F (E t)}

theorem of_const (e : ∀ t, (x t).Extends (j t))
    (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X K : Ω.Sub ι⦄, F X → k K → Tendsto (fun t => rk (x t X ⊓ j t K)) l (𝓝 (rk (X ⊓ K)))) : BecomeGeneric l x := by
  obtain _ | ⟨⟨t⟩⟩ := isEmpty_or_nonempty T
  · exact fun _ _ _ _ _ _ => tendsto_of_isEmpty
  have m (X : F.Members) := X.2.2
  refine TendsToType.becomeGeneric (A := fun X : F.Members => X.2.1) (fun _ _ p g K c => ?_) e
    (by rw [SubField.adjoin, SubField.gen_members, sup_eq_right.2 (e t).le])
  simpa only [PPoint.map_blockOf _ m] using h (blockOf_mem m p g) c

variable (h : BecomeGeneric l x)
include h

theorem inf (y : NearValues l x X Y) (y' : NearValues l x X' Y') : NearValues l x (X ⊓ X') fun t => Y t ⊓ Y' t := by
  have m := F.inf y.mem y'.mem
  refine .of_le (Y := fun t => x t X ⊓ x t X') ⟨m, ?_⟩ (add_zero (0 : ℝ) ▸ y.tendsto.add y'.tendsto) fun _ => dist_inf_inf ..
  simpa only [dist_of_le ((x _).inf_le y.mem y'.mem), (x _).rk_eq m, sub_self] using (h y.mem y'.mem).sub_const (rk (X ⊓ X'))

theorem tendsto_excess₂ (y : NearValues l x X Y) (y' : NearValues l x X' Y') : Tendsto (fun t => exc (Y t) (Y' t)) l (𝓝 (exc X X')) := by
  simpa only [excess_eq_rank_sub_rank_inf₂] using y.tendsto_rk.sub (h.inf y y').tendsto_rk

theorem tendsto_dist (y : NearValues l x X Y) (y' : NearValues l x X' Y') : Tendsto (fun t => dist (Y t) (Y' t)) l (𝓝 (dist X X')) :=
  (h.tendsto_excess₂ y y').add (h.tendsto_excess₂ y' y)

theorem map (y : NearValues l x X Y) (f : Mat ι κ) : NearValues l x (X.map f) fun t => (Y t).map f := by
  have m := F.map (f := f) y.mem
  refine .of_le (Y := fun t => (x t X).map f) ⟨m, ?_⟩ y.tendsto fun _ => dist_map_le ..
  have e {L : Lin} [Ranked L] (X : L.Sub ι) : rk (X.map f) = rk X - rk (X.prod ⊥ ⊓ relOfMat f) := by
    have a : X.prod ⊥ ⊓ relOfMat f = (X ⊓ ker f).prod ⊥ := rel_ext (by aesop)
    rw [a, rk_prod, rk_bot]; linarith [rk_exact f X]
  have := (h (F.prod y.mem F.bot) (F.relOfMat (f := f))).sub_const (rk (X.prod ⊥ ⊓ relOfMat f))
  simpa [dist_comm (x _ _), dist_of_le ((x _).map_le f y.mem), m, e, y.mem] using this

theorem comap (y : NearValues l x X Y) (f : Mat κ ι) : NearValues l x (X.comap f) fun t => (Y t).comap f := by
  have m := F.comap (f := f) y.mem
  refine .of_le (Y := fun t => (x t X).comap f) ⟨m, ?_⟩ y.tendsto fun _ => dist_comap_le ..
  simpa [dist_of_le ((x _).comap_le f y.mem), m, rk_comap] using
    (h.tendsto_excess₂ (h.map (.self F.top) f) (.self y.mem)).const_sub (exc (.map f ⊤) X)

theorem prod {X' : Ω.Sub κ} {Y' : ∀ t, (E t).Sub κ} (y : NearValues l x X Y) (y' : NearValues l x X' Y') :
    NearValues l x (X.prod X') fun t => (Y t).prod (Y' t) := h.inf (h.comap y _) (h.comap y' _)

theorem sup (y : NearValues l x X Y) (y' : NearValues l x X' Y') : NearValues l x (X ⊔ X') fun t => Y t ⊔ Y' t := by
  simpa only [Lin.Sub.sup_eq_map] using h.map (h.prod y y') (.fst + .snd)

theorem relImage {R : Ω.Sub (ι ⊕ κ)} {R'} (r : NearValues l x R R') (y : NearValues l x X Y) :
    NearValues l x (R.relImage X) fun t => (R' t).relImage (Y t) := h.map (h.inf (h.comap y _) r) _

theorem relPreimage {R : Ω.Sub (κ ⊕ ι)} {R'} (r : NearValues l x R R') (y : NearValues l x X Y) :
    NearValues l x (R.relPreimage X) fun t => (R' t).relPreimage (Y t) := h.map (h.inf (h.comap y _) r) _

theorem finsetInf {β : Type*} {X : β → Ω.Sub ι} {Y : ∀ t, β → (E t).Sub ι} (y : ∀ a, NearValues l x (X a) (Y · a)) (S : Finset β) :
    NearValues l x (S.inf X) fun t => S.inf (Y t) := by
  induction S using Finset.cons_induction with
  | empty => simpa using NearValues.self (l := l) (x := x) (F.top (ι := ι))
  | cons a S _ ih => simpa only [Finset.inf_cons] using h.inf (y a) ih

theorem finsetSup {β : Type*} {X : β → Ω.Sub ι} {Y : ∀ t, β → (E t).Sub ι} (y : ∀ a, NearValues l x (X a) (Y · a)) (S : Finset β) :
    NearValues l x (S.sup X) fun t => S.sup (Y t) := by
  induction S using Finset.cons_induction with
  | empty => simpa using NearValues.self (l := l) (x := x) (F.bot (ι := ι))
  | cons a S _ ih => simpa only [Finset.sup_cons] using h.sup (y a) ih

theorem eval (c : ∀ t, (x t).Extends (j t)) (e : Expr k.toClass s ι) (m : ∀ g, F (A g)) :
    Tendsto (fun t => dist (x t (e.eval (.id _) A)) (e.eval (j t).toPHom fun g => x t (A g))) l (𝓝 0) := by
  obtain _ | ⟨⟨t⟩⟩ := isEmpty_or_nonempty T
  · exact tendsto_of_isEmpty
  simpa [Expr.eval, m, (c _).eq e.const] using (h.relImage (.self ((c t).le e.const)) (.self (F.sigma fun a => m (e.g a)))).tendsto

def limits {Ω' : Lin} [Sited Ω'] {x : T → PPoint F Ω'} (h : BecomeGeneric l x) (σ : PartialFieldEmb F Ω') : SubField Ω :=
  have key {ι : Type} [Finite ι] {X : Ω.Sub ι} {Y Z} (y : NearValues l x X Y) (z : Tendsto Y l (𝓝 Z)) : Tendsto (x · X) l (𝓝 Z) :=
    z.congr_dist (by simpa only [dist_comm] using y.tendsto)
  { toClass := F.sep (fun X => Tendsto (x · X) l (𝓝 (σ X))) (by simp [tendsto_const_nhds])
      (fun _ _ m n a b => σ.map_inf m n ▸ key (h.inf (.self m) (.self n)) (a.inf_nhds b))
      (fun f _ m a => σ.map_map f m ▸ key (h.map (.self m) f) (tendsto_mapSub f a))
      fun f _ m a => σ.map_comap f m ▸ key (h.comap (.self m) f) (tendsto_comapSub f a)
    closed ι _ := isClosed_of_closure_subset fun X c => by
      have m : F X := closure_minimal (fun _ h => And.left h) (F.closed ι) c
      refine ⟨m, Metric.tendsto_nhds.2 fun ε pos => ?_⟩
      obtain ⟨Y, ⟨y, a⟩, d⟩ := Metric.mem_closure_iff.1 c (ε / 3) (by positivity)
      filter_upwards [Metric.tendsto_nhds.1 a (ε / 3) (by positivity)] with t b
      linarith [dist_triangle4 (x t X) (x t Y) (σ Y) (σ X), (x t).dist_le m y, σ.dist_eq y m, dist_comm X Y]
    perm_mem p X y := ⟨F.perm_mem p y.1, by
      simp only [PPoint.map_perm _ p y.1, σ.map_perm p y.1]; exact ((perm p).continuous.tendsto _).comp y.2⟩ }

end BecomeGeneric

theorem PPoint.tendsto_adjoin {Ω' : Lin} [Sited Ω'] (x : T → PPoint (k.adjoin A) Ω') (σ : PartialFieldEmb (k.adjoin A) Ω')
    (const : ∀ t {ι : Type} [Finite ι] (X : Ω.Sub ι), k X → x t X = σ X) (gen : ∀ g, Tendsto (x · (A g)) l (𝓝 (σ (A g))))
    (m : k.adjoin A X) : Tendsto (x · X) l (𝓝 (σ X)) := by
  have t : SameType (σ.restrict (k.le_adjoin A)) A _ := .of_emb σ (k.le_adjoin A) (k.adjoin_self A) (fun _ _ => rfl) fun _ => rfl
  have h : BecomeGeneric l x := (TendsToType.of_tendsto t gen).becomeGeneric fun t => ⟨k.le_adjoin A, const t _⟩
  exact ((SubField.adjoin_le (F := h.limits σ)).2
    ⟨fun _ _ X c => ⟨SubField.adjoin_const c, by simp only [const _ X c, tendsto_const_nhds]⟩, fun g => ⟨k.adjoin_self A g, gen g⟩⟩ m).2

theorem PPoint.eq_adjoin {Ω' : Lin} [Sited Ω'] (x : PPoint (k.adjoin A) Ω') (σ : PartialFieldEmb (k.adjoin A) Ω')
    (const : ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), k X → x X = σ X) (gen : ∀ g, x (A g) = σ (A g)) (m : k.adjoin A X) : x X = σ X :=
  tendsto_const_nhds_iff.1 (tendsto_adjoin (l := atTop) (fun _ : ℕ => x) σ (fun _ => const) (by simp [gen]) m)

end Maass
