import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.SymmetricStates
import Gln.GaussianModel.Foundations.Nullstellensatz.CocycleCorrection.ImitationSpace

noncomputable section

namespace SteinbergRankThree.Bundles.DeFinettiTheory

open GaussianFoundations Lin.Sub Filter Topology Equiv
open GaussianFoundations.TestsBoundedBy (move move_eq exists_move_eq)

variable {M N : Lin} [Sited M] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {S : Set Site}

variable (M) in
structure Exact where
  Mem : ∀ {ι : Type} [Finite ι], M.Sub ι → Prop
  top {ι : Type} [Finite ι] : Mem (⊤ : M.Sub ι)
  copy {ι : Type} [Finite ι] {X : M.Sub ι} (g) : Mem X → Mem (perm g X)
  prod {ι κ : Type} [Finite ι] [Finite κ] {X : M.Sub ι} {Y : M.Sub κ} : Mem X → Mem Y → Mem (X.prod Y)
  twice {ι : Type} [Finite ι] {X : M.Sub ι} : Mem X → Mem (X.map (.pull (Sum.elim id id)))
  tens {ι κ : Type} [Finite ι] [Finite κ] {S} {X : M.Sub ι} {Y : M.Sub κ} : Mem X → Mem Y → On S X → On Sᶜ Y →
    Mem (X.tens Y) ∧ Mem (X.left κ ⊔ Y.right ι) ∧ Free X Y

instance : CoeFun (Exact M) fun _ => ∀ {ι : Type} [Finite ι], M.Sub ι → Prop := ⟨@Exact.Mem _ _⟩

structure Exact.Keeps (T : Exact M) [Ranked N] (φ : Lax M N) : Prop where
  rk_eq {ι : Type} [Finite ι] {X : M.Sub ι} : T X → rk (φ X) = rk X
  map {ι κ : Type} [Finite ι] [Finite κ] {X : M.Sub ι} {f : Mat ι κ} : T X → T (X ⊓ ker f) → T (X.map f) → φ (X.map f) = (φ X).map f

variable {T : Exact M}

namespace Exact.Keeps

variable [Ranked N] {φ : Lax M N} (k : T.Keeps φ) {X Y : M.Sub ι}
include k

theorem ker {f : Mat ι κ} (x : T X) (a : T (X ⊓ ker f)) (b : T (X.map f)) : φ (X ⊓ ker f) = φ X ⊓ ker f := by
  refine eq_of_le_of_rk_le ((φ.inf_le ..).trans (inf_le_inf_left _ (by simpa using φ.comap_le ⊥ f))) ?_
  have := k.rk_eq b
  rw [k.map x a b] at this; linarith [rk_exact f X, rk_exact f (φ X), k.rk_eq x, k.rk_eq a]

theorem sup (x : T X) (y : T Y) (a : T (X ⊓ Y)) (b : T (X ⊔ Y)) : φ (X ⊔ Y) = φ X ⊔ φ Y := by
  have e {L : Lin} (X Y : L.Sub ι) : X ⊔ Y = (X.prod Y).map (.fst - .snd) := by
    ext z; simp [Lin.Sub.mem_sup]
    exact ⟨fun ⟨a, p, b, q, e⟩ => ⟨Sum.elim a (-b), ⟨p, neg_mem (s := Y) q⟩, by ext; simp [← e]⟩,
      fun ⟨a, ⟨p, q⟩, e⟩ => ⟨_, p, _, neg_mem (s := Y) q, by rw [← e, sub_eq_add_neg]⟩⟩
  rw [e, e, k.map (T.prod x y) ?_ (e X Y ▸ b), φ.map_prod]
  convert T.twice a
  ext z; simp [funext_iff, sub_eq_zero]
  exact ⟨fun ⟨⟨p, q⟩, e⟩ => ⟨_, ⟨p, by simpa [e]⟩, by simp [e]⟩, fun ⟨a, h, p, q⟩ => by simpa [← p, ← q]⟩

theorem inf (x : T X) (y : T Y) (a : T (X ⊓ Y)) (b : T (X ⊔ Y)) : φ (X ⊓ Y) = φ X ⊓ φ Y := by
  refine eq_of_le_of_rk_le (φ.inf_le ..) ?_
  have := k.rk_eq b
  rw [k.sup x y a b] at this; linarith [rk_sup_add_inf X Y, rk_sup_add_inf (φ X) (φ Y), k.rk_eq x, k.rk_eq y, k.rk_eq a]

theorem tens {Y : M.Sub κ} (x : T X) (y : T Y) (o : On S X) (o' : On Sᶜ Y) : φ (X.tens Y) = (φ X).tens (φ Y) := by
  have ⟨a, b, _⟩ := T.tens x y o o'
  rw [Lin.Sub.tens, k.inf ?_ ?_ a b, φ.map_left, φ.map_right]; rfl
  · convert (T.tens x (T.top (ι := κ)) o (Class.top _)).1; ext; simp
  · convert (T.tens (T.top (ι := ι)) y (Class.top _) o').1; ext; simp

theorem free {Y : M.Sub κ} (x : T X) (y : T Y) (o : On S X) (o' : On Sᶜ Y) : Free (φ X) (φ Y) := by
  have ⟨a, _, f⟩ := T.tens x y o o'
  rwa [Free, ← k.tens x y o o', k.rk_eq a, k.rk_eq x, k.rk_eq y]

theorem comp {N' : Lin} [Ranked N'] (i : Emb N N') : T.Keeps (i.toLax.comp φ) := ⟨fun x => by simp [k.rk_eq x], fun x a b => by simp [k.map x a b]⟩

end Exact.Keeps

theorem Exact.move (T : Exact M) {X : M.Sub ι} (e) (x : T X) : T (move e X) := by obtain ⟨g, q⟩ := exists_move_eq e X; exact q ▸ T.copy g x

theorem on_move (e : Site ↪ Site) (X : M.Sub ι) : On (Set.range e) (move e X) := by
  obtain ⟨S, c, o⟩ := exists_on X
  obtain ⟨g, q⟩ := Site.exists_extend c e.injective.injOn
  rw [move_eq o q]; exact On.mono (On.image o g) fun _ ⟨s, m, r⟩ => ⟨s, (q s m).symm.trans r⟩

theorem Exact.isClosed (T : Exact M) : IsClosed {s : State M | T.Keeps s.φ} := by
  refine isClosed_of_closure_subset fun s m => ?_
  have c {f : State M → ℝ} (c : Continuous f) {a} (h : ∀ s : State M, T.Keeps s.φ → f s = a) : f s = a :=
    closure_minimal h (isClosed_eq c continuous_const) m
  have r {ι : Type} [Finite ι] {X : M.Sub ι} (x : T X) := c (State.continuous_value X) fun _ k => k.rk_eq x
  refine ⟨r, fun {_ _ _ _ X f} x a b => (eq_of_le_of_rk_le (Lax.map_le ..) ?_).symm⟩
  rw [r b, c (State.continuous_map f X) (a := rk (X.map f)) fun _ k => by rw [← k.map x a b, k.rk_eq b]]

namespace State

variable {s : State M}

def Cut.Allowed (c : s.Cut) (T : Exact M) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : M.Sub ι⦄, T X → Free (s.φ (move c.e X)) (c.B.eval s.φ)

theorem Cut.Allowed.keeps {c : s.Cut} (h : c.Allowed T) (k : T.Keeps s.φ) (b) : T.Keeps (c.state b).φ where
  rk_eq x := ((h x).rk_lax c.proper b).trans (by simp [k.rk_eq (T.move _ x)])
  map {_ _ _ _ X f} x p q := by
    have p' := T.move c.e p
    have q' := T.move c.e q
    have i := h p
    have j := h q
    simp only [Hom.map_inf, Hom.map_comap, Hom.map_map, Lax.map_bot] at p' q' i j
    rw [k.ker (T.move _ x) p' q'] at i
    simp only [Lax.comp_apply, Hom.map_map]
    rw [k.map (T.move _ x) p' q'] at j ⊢
    exact lax_map c.proper (h x) i j b

theorem exists_stable {P : Set (State M)} (closed : IsClosed P) (ne : P.Nonempty) (cut : ∀ s ∈ P, ∀ c : s.Cut, c.Allowed T → ∀ b, c.state b ∈ P) :
    ∃ s ∈ P, ∀ c : s.Cut, c.Allowed T → ∀ (b) {μ κ : Type} [Finite μ] [Finite κ] (f : Mat μ κ) (X),
      rk (((c.state b).φ X).comap f) = rk ((s.φ X).comap f) := by
  let 𝒞 := {P : Set (State M) | IsClosed P ∧ P.Nonempty ∧ ∀ s ∈ P, ∀ c : s.Cut, c.Allowed T → ∀ b, c.state b ∈ P}
  obtain ⟨Q, l, m⟩ := zorn_superset_nonempty 𝒞 (fun C h d n => by
    have := n.to_subtype
    exact ⟨⋂₀ C, ⟨isClosed_sInter fun _ m => (h m).1, IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
      (fun a x b y => (d.total x y).elim (⟨a, x, .rfl, ·⟩) (⟨b, y, ·, .rfl⟩)) (fun _ m => (h m).2.1) (fun _ m => (h m).1.isCompact) fun _ m => (h m).1,
        fun s x c a b _ m => (h m).2.2 s (x _ m) c a b⟩, fun _ => Set.sInter_subset_of_mem⟩) P ⟨closed, ne, cut⟩
  obtain ⟨cQ, ⟨s, q⟩, cut⟩ := m.1
  refine ⟨s, l q, fun c a b μ κ _ _ f X => ?_⟩
  obtain ⟨t, r, top⟩ := cQ.isCompact.exists_isMaxOn ⟨s, q⟩ (continuous_comap f X).continuousOn
  replace top {u} (h : u ∈ Q) : rk ((u.φ X).comap f) ≤ rk ((t.φ X).comap f) := top h
  have := m.2 (y := Q ∩ {u | rk ((u.φ X).comap f) = rk ((t.φ X).comap f)})
    ⟨cQ.inter (isClosed_eq (continuous_comap f X) continuous_const), ⟨t, r, rfl⟩, fun u ⟨x, (e : _ = _)⟩ c a b => ⟨cut u x c a b, ?_⟩⟩ Set.inter_subset_left
  · exact (this (cut s q c a b)).2.trans (this q).2.symm
  rw [← u.rk_move f c.e] at e
  have le b := rk_mono ((piece c.proper b).lax.comap_le (u.φ (move c.e X)) f)
  have i := free_of_le c.proper fun b => (le b).trans ((top (cut u x c a b)).trans e.ge)
  exact (top (cut u x c a b)).antisymm (by rw [← e, ← i.rk_lax c.proper b]; exact le b)

def Pure (s : State M) : Prop := ∀ ⦃ι α : Type⦄ [Finite ι] [Finite α] (A : Formula M ι) (B : Formula M α) ⦃S⦄, On S A.X → On Sᶜ B.X →
  Free (A.eval s.φ) (B.eval s.φ)

theorem exists_pure (T : Exact M) {P : Set (State M)} (closed : IsClosed P) (start : self M ∈ P) (cut : ∀ s ∈ P, ∀ (c : s.Cut) b, c.state b ∈ P) :
    ∃ s ∈ P, T.Keeps s.φ ∧ s.Pure := by
  obtain ⟨s, ⟨p, k : T.Keeps _⟩, h⟩ := exists_stable (T := T) (closed.inter T.isClosed) ⟨_, start, fun _ => rfl, fun _ _ _ => rfl⟩
    fun s m c a b => ⟨cut s m.1 c b, a.keeps m.2 b⟩
  have key {α : Type} [Finite α] (B : Formula M α)
      (f : ∀ {ι : Type} [Finite ι] {X : M.Sub ι} {S}, T X → On S X → On Sᶜ B.X → Free (s.φ X) (B.eval s.φ))
      {ι : Type} [Finite ι] (A : Formula M ι) {S} (a : On S A.X) (b : On Sᶜ B.X) : Free (A.eval s.φ) (B.eval s.φ) := by
    by_cases proper : ⊥ < B.eval s.φ ∧ B.eval s.φ < ⊤; swap; exact free_of_not proper
    obtain ⟨U, l, u, a⟩ := On.exists_countable a
    obtain ⟨V, l', v, b⟩ := On.exists_countable b
    obtain ⟨e, r, fix⟩ := Nullstellensatz.Correction.exists_embedding u v (disjoint_compl_right.mono l l')
    let c : s.Cut := ⟨B, e, by simpa [r], proper⟩
    have := free_eval proper (φ := s.φ.comp (move e).toLax) (fun b _ _ _ _ g X =>
      (h c (fun _ _ X x => f (T.move e x) (on_move e X) c.off) b g X).trans (s.rk_move g e X).symm) A
    simpa only [Formula.eval, Lax.comp_apply, move_eq (g := 1) a fun s m => (fix s m).symm, perm_one] using this
  refine ⟨s, p, k, fun ι α _ _ A B S => key B (fun {κ _ X S} x o o' => ?_) A⟩
  have e : (⟨X, (1 : Mat κ κ), 1⟩ : Formula M κ).eval s.φ = s.φ X := by simp [Formula.eval]
  exact (e ▸ key ⟨X, (1 : Mat κ κ), 1⟩ (fun y a b => e.symm ▸ k.free y x a b) B o' (by simpa)).symm

end State

end SteinbergRankThree.Bundles.DeFinettiTheory
