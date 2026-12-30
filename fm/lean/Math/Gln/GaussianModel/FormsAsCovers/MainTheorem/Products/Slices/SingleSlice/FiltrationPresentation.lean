import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.SingleSlice.SubspaceValueBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.TestFunctionals.PreparedCopies

noncomputable section
namespace FormsAsCovers.Summit.Products.Lat.SingleSlice
open Grand.Limit Filter Topology Finset Stage Flight
open Order.Ideal (principal)
set_option linter.unusedSectionVars false

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W W' : Stage F} {𝒟 : Family W} {𝒟' : Family W'}
  {K : Rounding F.first} {K' : Rounding F.second} {E E' E'' : Stage F} {Δ : Deform F} {g o : Point}
  {I A Z : W.Part} {I' A' Z' : W'.Part} {N B : W.Sub} {N' B' : W'.Sub} {η : ℝ} {e : Point} {c : Lat.Copy W W'} {π : W'.Endo 0} {p : Presented W}

def Early (g e : Point) : Prop := e .slow = 0 ∧ ∀ i, e i < g i

theorem Early.add (h : Early g e) (o) : Early (g + o) e := ⟨h.1, fun i => (h.2 i).trans_le le_self_add⟩

theorem Early.split (h : Early g e) : ∃ g₀ : Point, g₀.Pos ∧ g₀ + e = g := ⟨g - e, fun i => tsub_pos_of_lt (h.2 i), funext fun i => tsub_add_cancel_of_le (h.2 i).le⟩

theorem Early.isDef (h : Early g e) (u : W.Endo e) : W.plain.Def g (principal (u.push ⊤)) := by
  obtain ⟨g, p, rfl⟩ := h.split
  rw [← u.map_principal, Order.Ideal.principal_top]; exact (Family.Def.top (𝒟 := W.plain) p).plain_map u h.1

def IsImage (g : Point) (N : W.Sub) : Prop := ∃ (κ : Type) (_ : Fintype κ) (v : κ → Σ e, W.Endo e), (∀ k, Early g (v k).1) ∧ ⨆ k, (v k).2.push ⊤ = N

theorem IsImage.sup : IsImage g N → IsImage g B → IsImage g (N ⊔ B) := by
  rintro ⟨κ, _, u, a, rfl⟩ ⟨μ, _, v, b, rfl⟩
  exact ⟨κ ⊕ μ, inferInstance, Sum.elim u v, Sum.rec a b, iSup_sum⟩

theorem Early.images {κ : Type} [Fintype κ] (h : Early g e) (u : κ → W.Endo e) : IsImage g (univ.sup fun k => (u k).push ⊤) :=
  ⟨κ, inferInstance, fun k => ⟨e, u k⟩, fun _ => h, (sup_univ_eq_iSup _).symm⟩

theorem Early.image (h : Early g e) (u : W.Endo e) : IsImage g (u.push ⊤) := ⟨Unit, inferInstance, fun _ => ⟨e, u⟩, fun _ => h, iSup_const⟩

theorem IsImage.present (h : IsImage g N) (k : Early g e) (u : W.Endo e) : ∃ p : Presented W, (∀ j, Early g (p.e j)) ∧ (p.u none).push ⊤ = u.push ⊤ ∧ p.base = N := by
  obtain ⟨κ, _, v, a, rfl⟩ := h
  let w (i : Option (Fin (Fintype.card κ))) : Σ e, W.Endo e := i.elim ⟨e, u⟩ fun i => v ((Fintype.equivFin κ).symm i)
  have all : ∀ i, Early g (w i).1 := by rintro (_ | i); exacts [k, a _]
  exact ⟨⟨fun i => (w i).1, fun i => (w i).2, fun i => (all i).1⟩, all, rfl, (sup_univ_eq_iSup _).trans ((Fintype.equivFin κ).symm.iSup_comp (g := fun k => (v k).2.push ⊤))⟩

theorem isImage_base (has : (K.both K' E).Has g) : IsImage g (K.both K' E).base := by
  change IsImage g (K.rel _ ⊔ (K'.rel E).pow _)
  rw [Rounding.pow_rel]
  exact .sup (Early.images ⟨rfl, fun i => ((K.by_le i).trans le_self_add).trans_lt (has i)⟩ _) (Early.images ⟨rfl, fun i => ((K'.by_le i).trans le_add_self).trans_lt (has i)⟩ _)

variable (c π) in
def Within (g : Point) (N : W.Sub) (N' : W'.Sub) : Prop := c.Holds g N N' ∧ Sits g (principal N') (π.map (principal N'))

theorem Early.within (h : Early g e) (k : c.IsCorner π) (u : W.Endo e) : Within c π g (u.push ⊤) ((c.endo u).push ⊤) := by
  obtain ⟨g, p, rfl⟩ := h.split
  exact ⟨(Copy.Holds.top p).push (c.takes_endo u), c.sits_endo k u p⟩

theorem within_base (h : ∀ j, Early g (p.e j)) (k : c.IsCorner π) : Within c π g p.base (p.copy c).base := by
  suffices ∀ s : Finset (Fin p.k), Within c π g (s.sup fun i => (p.u (some i)).push ⊤) (s.sup fun i => (c.endo (p.u (some i))).push ⊤) from this univ
  intro s
  induction s using Finset.cons_induction with
  | empty => exact ⟨.bot fun i => pos_of_gt ((h none).2 i), .of_le (Order.Ideal.principal_bot.trans_le bot_le)⟩
  | cons i s _ ih =>
    have a := (h (some i)).within k (p.u _)
    rw [sup_cons, sup_cons, Within, principal_sup, π.gc.l_sup]; exact ⟨a.1.sup ih.1, a.2.sup ih.2⟩

theorem Within.gap_eq {m : c.Maps π 𝒟 𝒟'} (h : Within c π g N N') (t : Twin m.transfer g I I') : gap g (principal N' ⊔ 𝒟'.bot) I' = gap g (principal N ⊔ 𝒟.bot) I := by
  rw [gap_same (same_sup ⟨h.2, (Copy.Tracks.principal h.1).sits m.corner⟩ (.refl 𝒟'.bot)) t.same, gap_comm, transfer_map, m.gap_corner t.left (.principal h.1), gap_comm]

theorem Within.meet_le {m : c.Maps π 𝒟 𝒟'} (h : Within c π g N N') (t : Twin m.transfer g I I') (b : c.Holds g B B') :
    exc g (principal N' ⊓ I') (principal B') ≤ exc g (principal N ⊓ I) (principal B) := by
  obtain ⟨J, j, r, inside⟩ := m.exists_inside t.left
  have n := Copy.Tracks.principal h.1
  have s := t.same.le
  rw [transfer_map] at s
  rw [← (n.inf r).excess_map_corner_eq (.principal b) m.corner]
  refine Sits.excess_le_excess₂ (((Sits.of_le le_rfl).inf (s.trans (Same.of (m.gap_inside t.left j r inside)).ge)).trans ?_) (.of_le le_rfl)
  have u := (n.inf r).sits m.corner
  have v := (n.sits m.corner).excess_le_excess₂ (.of_le (le_refl J))
  rw [n.excess_map_corner_eq r m.corner, excess_eq_size_sub_size_inf, excess_eq_size_sub_size_inf] at v
  unfold Sits at u ⊢
  linarith [size_sub g (principal N' ⊓ J) (π.map (principal N' ⊓ J)), (n.inf r).size m.corner, n.size m.corner, h.2.size_le]

variable (𝒟) in
structure Shows (p : Presented W) (g : Point) (A Z : W.Part) (η : ℝ) : Prop where
  early (j) : Early g (p.e j)
  top : gap g (principal ((p.u none).push ⊤) ⊔ 𝒟.bot) Z ≤ η
  base : gap g (principal p.base ⊔ 𝒟.bot) A ≤ η
  meet : exc g (principal ((p.u none).push ⊤) ⊓ A) (principal p.base) ≤ η

theorem Shows.copy (h : Shows 𝒟 p g A Z η) (m : c.Maps π 𝒟 𝒟') (a : Twin m.transfer g A A') (z : Twin m.transfer g Z Z') : Shows 𝒟' (p.copy c) g A' Z' η :=
  have u := (h.early none).within m.corner (p.u none); have b := within_base h.early m.corner
  ⟨h.early, (u.gap_eq z).trans_le h.top, (b.gap_eq a).trans_le h.base, (u.meet_le a b.1).trans h.meet⟩

theorem Shows.near (h : Shows 𝒟 p g A Z η) (fine : 𝒟.IsFine) (a : 𝒟.Def g A) (l : A ≤ Z) (pos : o.Pos) (eq : o + p.e none = g) :
    gap g (principal ((p.u none).push ⊤) ⊔ A) Z ≤ 2 * η ∧ gap g (principal p.base ⊔ 𝒟.bot) A ≤ 2 * η ∧ gap o (principal p.ker) ((p.u none).comap A) ≤ 2 * η := by
  have two : η ≤ 2 * η := by linarith [(gap_nonneg ..).trans h.top]
  refine ⟨le_trans (add_le_add ?_ (excess_mono₂ le_rfl (sup_le_sup_left (a.bot_le fine) _) g)) (h.top.trans two), h.base.trans two, ?_⟩
  · refine (excess_sup_left_le ..).trans ?_
    rw [excess_eq_zero_of_le l, add_zero]; exact excess_mono₂ le_sup_left le_rfl g
  have b : W.plain.Def g (principal p.base) := sup_induction (p := fun N : W.Sub => W.plain.Def g (principal N)) (.bot (𝒟 := W.plain) a.has.pos)
    (fun _ x _ y => by rw [principal_sup]; exact x.sup y) fun i _ => (h.early _).isDef _
  subst eq
  have key {I J} (i : W.plain.Def (o + p.e none) I) (j : W.plain.Def (o + p.e none) J) :=
    (Family.Def.comap (𝒟 := W.plain) (u := p.u none) (p.slow _) trivial pos i).excess_map_eq_comap_of_def (Family.isFine_plain W) j (p.u none)
  rw [Presented.ker, ← Endo.comap_principal, gap, ← key b (fine.plain a), ← key (fine.plain a) b, two_mul]
  exact add_le_add ((excess_mono₂ (((p.u none).gc.l_u_le _).trans le_sup_left) le_rfl _).trans ((le_add_of_nonneg_right (excess_nonneg₃ ..)).trans h.base))
    ((excess_mono₂ (le_inf (by rw [← Endo.map_principal, Order.Ideal.principal_top]; exact (p.u none).gc.monotone_l le_top) ((p.u none).gc.l_u_le _)) le_rfl _).trans h.meet)

theorem Twin.spans {c : Lat.Copy E E'} {I I'} (h : Twin (c.both K K') g I I') (p : Plain o) : Twin (c.both K K') (g + o) ((K.both K' E).span o I) ((K.both K' E').span o I') :=
  h.span (K.isFine_both ..) (K.isFine_both ..) p

theorem covers_after (covers : HasCovers K K') (c : Lat.Copy E E') {I} (a : (K.both K' E).Def g I) (s : Finset Point) (pos : 0 < η) :
    ∃ (D : Stage F) (c' : Lat.Copy E' D) (e : Point) (u : (K.on (K'.on D)).Endo e), Early g e ∧ ∀ t ∈ s, Plain t →
      gap (g + t) (principal (u.push ⊤) ⊔ (K.both K' D).bot) ((K.both K' D).span t (((c.trans c').both K K').map g I)) ≤ η := by
  obtain ⟨D, c', e, u, x, y, h⟩ := covers ((c.both K K').isDef a) s η pos
  exact ⟨D, c', e, u, ⟨x, y⟩, fun t m p => (gap_same (.refl _) ((Second.same_trans c c' a).span t)).trans_le (h t m p.1 p.2.1 p.2.2)⟩

theorem exists_shows (covers : HasCovers K K') {A Z} (a : (K.both K' E).Def g A) (z : (K.both K' E).Def g Z) (s : Finset Point) (pos : 0 < η) :
    ∃ (D : Stage F) (c : Lat.Copy E D) (p : Presented (K.on (K'.on D))), c.IsPrepared ∧ (∀ j, Early g (p.e j)) ∧ ∀ t ∈ s, Plain t →
      Shows (K.both K' D) p (g + t) ((K.both K' D).span t ((c.both K K').map g A)) ((K.both K' D).span t ((c.both K K').map g Z)) η := by
  obtain ⟨_, c₀, prep, -⟩ := E.exists_prepared
  obtain ⟨_, c₁, e, u, early, top⟩ := covers_after covers c₀ z s pos
  obtain ⟨D, c₂, _, v, soon, base⟩ := covers_after covers (c₀.trans c₁) a s pos
  obtain ⟨p, all, x, y⟩ := ((soon.image v).sup (isImage_base ((((c₀.trans c₁).trans c₂).both K K').isDef a).has)).present early (((c₂.pow _).pow _).endo u)
  refine ⟨D, _, p, (prep.trans c₁).trans c₂, all, fun t m k => ⟨fun j => (all j).add t, ?_, ?_, ?_⟩⟩
  · rw [x]; exact (((early.add t).within (c₂.maps_both K K').corner u).gap_eq (m := c₂.maps_both K K') ((Twin.step (c₀.trans c₁) c₂ z).spans k)).trans_le (top t m k)
  · rw [y, principal_sup, ← Family.bot, sup_right_idem]; exact base t m k
  · rw [y, principal_sup]; exact (excess_mono₂ inf_le_right le_rfl _).trans ((le_add_of_nonneg_left (excess_nonneg₃ ..)).trans (base t m k))

end FormsAsCovers.Summit.Products.Lat.SingleSlice
