import Gln.GaussianModel.RankTwo.SecondReduction.Series.Minkowski.DirectLimitDegrees

noncomputable section
namespace RankTwoForms.Integers.Minkowski.Piece
open GaussianFoundations GaussianFoundations.Limit Filter Lin.Sub Equiv
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {X : L.Sub ι} {F G : Finset Site} {S A : Set Site} (E : Piece L)

instance : Invariant E.Direct where
  bdl_perm g Y := by obtain ⟨F, X, h⟩ := E.exists_at Y; rw [(h.perm g).bundle_iff_bundle₂, h.bundle_iff_bundle₂]; exact bundle_along.2
  ht_perm g Y b := by
    obtain ⟨F, X, h⟩ := E.exists_at Y
    rw [h.bundle_iff_bundle₂] at b
    refine ((h.perm g).height_eq (bundle_along.2 b)).trans (.trans ?_ (h.height_eq b).symm)
    simp [← E.along_hi (u := lift g) (σ := g) (by simp), ht_along b, Finset.card_image_of_injective _ g.injective]
  vol_perm g D Y := by
    obtain ⟨F, X, h⟩ := E.exists_at Y
    refine ((h.perm g).volume_eq D).trans (.trans ?_ (h.volume_eq D).symm)
    rw [← E.along_hi (u := lift g) (by simp), vol_along, Emb.rk_eq]

def ext : Ext L E.Direct where
  toHom := .mk' (fun X => E.π (along plain X)) (fun X Y => by simpa using E.π_inf (on_plain ∅ X) (on_plain _ Y))
    (fun f X => by simpa using (E.induces ∅).map f (on_plain _ X)) fun f X => by simpa using E.π_comap f (on_plain ∅ X)
  rk_eq X := by simpa [Hom.mk'] using (E.at_empty (on_plain _ X)).rk_eq.symm
  bdl_iff := (E.at_empty (on_plain ..)).bundle_iff_bundle₂.trans bundle_along
  ht_eq b := ((E.at_empty (on_plain ..)).height_eq (bundle_along.2 b)).trans (by simp [ht_along b])
  div := .id
  div_sup _ _ := rfl
  divisorDegree_div _ := rfl
  vol_eq D X := ((E.at_empty (on_plain _ X)).volume_eq D).trans (by simp)
  map_perm g X := .trans (congrArg E.π <| by
    rw [perm_eq_along, along_along (w := plain.trans (lift g)) (on_univ X) (by simp), along_along (w := plain.trans (lift g)) (on_univ X) (by simp)])
    (E.perm_π g (on_plain ∅ X)).symm

theorem keeps_ext : E.ext.Keeps := fun _ _ D _ _ _ R' R p h => (E.at_empty (on_plain _ R')).bound (D := D) (E.at_empty (on_plain _ R)) p fun X b => by
  obtain ⟨g, e⟩ := exists_perm_eq plain (R'.prod R)
  simp only [Lax.map_prod, Lin.Sub.prod_inj] at e
  obtain ⟨X, rfl⟩ : ∃ Y, perm g Y = X := ⟨_, perm_perm_inv g X⟩
  rw [subbundle_perm_iff] at b; simpa [e, deg_perm, b] using h X b

structure Over (A : Set Site) (F : Finset Site) (X : L.Sub ι) (Y : E.Direct.Sub ι) : Prop extends E.At F X Y where
  sites : On A X
  blocks : ∀ s ∈ F, ∀ t, cell (s, some t) ∈ A

variable {E} {Y Y' : E.Direct.Sub ι}

theorem exists_over (o : On S Y) (l : S ⊆ A) (i : (A \ S).Infinite) : ∃ F X, E.Over (owner ⁻¹' A) F X Y := by
  obtain ⟨F, X, h⟩ := E.exists_at Y
  obtain ⟨C, c, x⟩ := exists_on X
  obtain ⟨T, m, t, o⟩ := On.exists_countable o
  obtain ⟨g, f, r⟩ := exists_into t ((c.image owner).union F.countable_toSet) (i.mono (Set.sdiff_subset_sdiff_right m))
  replace r := Set.image_subset_iff.1 (r.trans (show _ ⊆ A by grind))
  exact ⟨_, _, On.fixed o f ▸ h.perm g, on_along x (cell.surjective.forall.2 fun p m => by simpa using r (.inl ⟨_, m, rfl⟩)),
    Finset.forall_mem_image.2 fun s m _ => by simpa using r (.inr m)⟩

theorem exists_over₂ (o' : On S Y') (o : On S Y) (l : S ⊆ A) (i : (A \ S).Infinite) :
    ∃ F X' X, E.Over (owner ⁻¹' A) F X' Y' ∧ E.Over (owner ⁻¹' A) F X Y := by
  obtain ⟨F, _, h', x', f⟩ := exists_over o' l i; obtain ⟨G, _, h, x, g⟩ := exists_over o l i
  have k := Finset.forall_mem_union.2 ⟨f, g⟩
  have o H := Class.pow (κ := ι) _ (E.on_hi (F := (F ∪ G) \ H) fun s m => k s (Finset.sdiff_subset m))
  exact ⟨F ∪ G, _, _, ⟨h'.up (by simp), Class.inf _ x' (o _), k⟩, h.up (by simp), Class.inf _ x (o _), k⟩

namespace Over
variable {U : L.Sub κ} {V : E.Direct.Sub κ} (h : E.Over A F X Y) (k : E.Over Aᶜ G U V)
include h k

theorem rk_hi : rk (E.hi (F ∪ G)) = rk (E.hi F) * rk (E.hi G) := by rw [hi_union, (On.indep_compl (E.on_hi h.blocks) (E.on_hi k.blocks)).rk_inf]

theorem card : ((F ∪ G).card : ℝ) = F.card + G.card :=
  mod_cast Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun s f g => k.blocks s g s (h.blocks s f s))

theorem tens : E.At (F ∪ G) (X.tens U) (Y.tens V) :=
  have x := on_dom (G := F ∪ G) h.mem (by simp); have u := on_dom (G := F ∪ G) k.mem (by simp)
  ⟨Class.tens _ x u, by rw [hi_union, ← Times.pow_tens]; exact tens_mono h.le k.le, by rw [E.π_tens x u, h.eq, k.eq]⟩

theorem rk_tens : rk (Y.tens V) = rk Y * rk V := mul_left_cancel₀ (E.rk_pos (F ∪ G)).ne' <| by
  rw [← (h.tens k).rk_eq, GaussianFoundations.rk_tens (On.indep_compl h.sites k.sites), h.rk_eq, k.rk_eq, h.rk_hi k]; ring

theorem deg_tens (D : ι → L.Div) (D' : κ → L.Div) (a : Bdl X) (b : Bdl U) :
    deg (L := E.Direct) (fun p => (D p.1 + D' p.2 : L.Div)) (Y.tens V) = rk V * deg (L := E.Direct) D Y + rk Y * deg (L := E.Direct) D' V := by
  have r := World.deg_tens D D' h.sites k.sites a b
  rw [(h.tens k).deg_eq _ (Bdl.tens a b), h.deg_eq D a, k.deg_eq D' b, h.rk_eq, k.rk_eq, h.rk_hi k, h.card k, h.rk_tens k] at r
  exact mul_left_cancel₀ (mul_pos (E.rk_pos F) (E.rk_pos G)).ne' (by linear_combination r)

end Over

instance : Tensor E.Direct where
  rk_tens x y := by
    obtain ⟨_, _, A, -, x, -, y, l, l', i, j⟩ := exists_room x x y y
    obtain ⟨_, _, h⟩ := exists_over x l i; obtain ⟨_, _, k⟩ := exists_over y l' j
    exact h.rk_tens k

instance : PreModel₂ E.Direct where
  exists_packing ι _ _ := let ⟨_, p, n⟩ := World.exists_packing (L := L) ι; ⟨_, p.hom E.ext.toHom, E.ext.neutral_iff.2 n⟩
  deg_tens D D' _ _ _ x y a b := by
    obtain ⟨_, _, A, -, x, -, y, l, l', i, j⟩ := exists_room x x y y
    obtain ⟨_, _, h⟩ := exists_over x l i; obtain ⟨_, _, k⟩ := exists_over y l' j
    exact h.deg_tens k D D' (h.bundle_iff_bundle₂.1 a) (k.bundle_iff_bundle₂.1 b)
  slopes_tens {ι κ _ _} D D' _ Y' Y V' V x' x y' y a' a b' b p q := by
    obtain ⟨_, _, A, x', x, y', y, l, l', i, j⟩ := exists_room x' x y' y
    obtain ⟨F, X', X, h', h⟩ := exists_over₂ x' x l i; obtain ⟨G, U', U, k', k⟩ := exists_over₂ y' y l' j
    replace p : IsSubbundlePair X' X := ⟨h'.bundle_iff_bundle₂.1 a', h.bundle_iff_bundle₂.1 a, (h'.le_iff h.toAt).2 p⟩
    replace q : IsSubbundlePair U' U := ⟨k'.bundle_iff_bundle₂.1 b', k.bundle_iff_bundle₂.1 b, (k'.le_iff k.toAt).2 q⟩
    have s := (h'.tens k).sup (h.tens k')
    have r := (adds_tens p q (On.indep_compl ((On _).prod h'.sites h.sites) ((On _).prod k'.sites k.sites))).isSubbundlePair_tensor
    obtain ⟨e, key⟩ := PreModel₂.slopes_tens (L := L) D D' h'.sites h.sites k'.sites k.sites p.1 p.2 q.1 q.2 p.3 q.3
    refine ⟨mul_left_cancel₀ (E.rk_pos (F ∪ G)).ne' ?_, fun a b m m' u v => (s.slopesNear_iff (h.tens k) r).2 ?_⟩
    · have t := rk_sup_add_inf (Y'.tens V) (Y.tens V')
      rw [← tens_inf, inf_eq_left.2 ((h'.le_iff h.toAt).1 p.3), inf_eq_right.2 ((k'.le_iff k.toAt).1 q.3)] at t
      rw [s.deg_eq _ r.1, (h'.tens k).deg_eq _ (Bdl.tens p.1 q.2), (h.tens k').deg_eq _ (Bdl.tens p.2 q.1), (h'.tens k').deg_eq _ (Bdl.tens p.1 q.1)] at e
      linear_combination (norm := ring1!) e + rk (E.hi (F ∪ G)) * (F ∪ G).card * E.x * t
    have := key _ _ _ _ ((h'.slopesNear_iff h.toAt p).1 u) ((k'.slopesNear_iff k.toAt q).1 v)
    rw [h.rk_eq, h'.rk_eq, k.rk_eq, k'.rk_eq] at this; rw [h.rk_hi k, h.card k]
    convert this using 1 <;> first | rfl | ring

private theorem exists_finitary (g : Perm Site) (F : Finset Site) :
    ∃ (k : Perm Site) (G : Finset Site), F ⊆ G ∧ G.image k = G ∧ ∀ s, s ∈ F ∨ g s = s → k s = g s := by
  suffices ∃ (k : Perm Site) (G : Finset Site), F ⊆ G ∧ (∀ s ∉ G, k s = s) ∧ ∀ s, s ∈ F ∨ g s = s → k s = g s from
    this.imp fun k => .imp fun G h => ⟨h.1, by simpa [Finset.map_eq_image] using Finset.map_perm (σ := k) (s := G) fun s => not_imp_comm.1 (h.2.1 s), h.2.2⟩
  induction F using Finset.induction with
  | empty => exact ⟨1, ∅, by simp +contextual⟩
  | insert a F _ ih =>
    obtain ⟨k, G, l, p, q⟩ := ih
    have := k.injective; have := g.injective
    exact ⟨swap (k a) (g a) * k, {a, k a, g a} ∪ G, by grind, by simp only [Perm.mul_apply]; grind, by simp only [Perm.mul_apply]; grind⟩

theorem exactSwaps (sw : (Neutral : Class L).ExactSwaps) : (Neutral : Class E.Direct).ExactSwaps := by
  intro g R r f ι _ Y
  obtain ⟨F₀, X, h⟩ := E.exists_at Y
  obtain ⟨g', F, l, i, e⟩ := exists_finitary g F₀
  obtain ⟨k, q⟩ : ∃ k : Perm Site, ∀ s o, k (cell (s, o)) = cell (if o = none then g s else g' s, o) :=
    ⟨cell.permCongr (prodCongrLeft fun o => if o = none then g else g'), fun s o => by cases o <;> simp⟩
  have kT : perm k (E.hi F) = E.hi F := by rw [perm_eq_along, E.along_hi (σ := g') (by simp [q]), i]
  have x := h.eq ▸ E.at_inf (on_dom h.mem l)
  have y := (h.perm g).eq ▸ E.at_inf (on_dom (G := F) (h.perm g).mem (Finset.image_subset_iff.2 fun s m => e s (.inl m) ▸ i ▸ Finset.mem_image_of_mem _ (l m)))
  rw [along_eq (g := k) h.mem (cell.surjective.forall.2 fun ⟨s, o⟩ => by cases o <;> simp +contextual [q, e])] at y
  have w := (On _).prod (E.induces F).bot (E.induces F).top
  obtain ⟨A, m, a, o⟩ := On.exists_countable ((On _).prod ((On _).prod x.mem w) ((On _).prod y.mem w))
  obtain ⟨G, n, p, c⟩ := sw k (A ∩ owner ⁻¹' R) (a.mono (by simp))
    (cell.surjective.forall.2 fun ⟨s, o⟩ m => by have := f s (by simpa using m.2); simp [q, e s (.inr this), this])
    ((X ⊓ (E.hi F).pow ι).prod ((⊥ : L.Sub Unit).prod (E.hi F)))
  obtain ⟨C, u, v, p⟩ := On.exists_countable p
  obtain ⟨U, -, j, d⟩ := exists_infinite (r.union (a.preimage plain.injective))
  obtain ⟨t, s, z⟩ := exists_into (F := dom F ∩ owner ⁻¹' Rᶜ) a v ((j.image plain.injective.injOn).mono <| Set.image_subset_iff.2 fun s m => by
    simpa using Set.disjoint_left.1 d m)
  replace p := On.mono (T := dom F ∩ owner ⁻¹' Rᶜ) (On.image p t) (z.trans (Set.union_subset (fun s k => ⟨m k.2, fun n => u k.1 ⟨k.2, n⟩⟩) le_rfl))
  have p' := On.mono p Set.inter_subset_left
  replace s := On.fixed o s; rw [Lax.map_prod, Lin.Sub.prod_inj] at s
  rw [Lax.map_prod, Lax.map_prod, Hom.map_inf, Lax.map_pow, Lax.map_bot, kT] at c
  replace c := c.hom (perm t).toHom; rw [s.1, s.2] at c
  replace n := (neutral_perm t).2 n; generalize perm t G = G at *
  obtain ⟨θ, m, e⟩ := carries_iff.1 c
  replace c := (E.induces F).carries c p' x.mem y.mem (by simp) (by simp); rw [x.eq, y.eq] at c
  have s := (E.hi_spec F).2
  refine ⟨_, (E.at_inf p').neutral (Bdl.inf n.1 (Bdl.pow s.bdl)) ?_, E.on_π p' (On.mono p Set.inter_subset_right), c⟩
  rw [(E.at_inf p').rk_eq, ← rk_exact .fst (E.π G), c.source, c.functional, show G ⊓ (E.hi F).pow _ = (E.hi F).comap .fst ⊓ G from Lin.Sub.ext fun v => ?_]
  · exact (ht_inf_neutral (Bdl.comap s.bdl) n).trans ((ht_comap_le _ s.bdl).trans (by simp [s.ht_eq, rk_bot]))
  have := e (Sum.elim 0 (Sum.elim 0 fun _ => v (.inl ()))); simp at this
  rw [inf_comm _ G]; exact and_congr_right fun k => by simpa [(m v).1 k, Unique.forall_iff] using this.1

end RankTwoForms.Integers.Minkowski.Piece
