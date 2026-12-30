import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.FormulaCopies
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.AtomFamilies

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Union
open Tests.Filtration hiding gap
open Summit.Model (dim)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {e g : Point} {E E' : Stage F}
  {I J : E.Part} {I' J' : E'.Part} {𝒟 : Family E} {𝒟' : Family E'} {π : E'.Endo 0}

open Stage

structure Transfer (𝒟 : Family E) (𝒟' : Family E') where
  map : Point → E.Part → E'.Part
  isDef {g : Point} {I : E.Part} : 𝒟.Def g I → 𝒟'.Def g (map g I)
  mono (g : Point) : Monotone (map g)
  bot {g : Point} : 𝒟.Has g → gap g (map g 𝒟.bot) 𝒟'.bot = 0
  exc {g : Point} {I J : E.Part} : 𝒟.Def g I → 𝒟.Def g J → exc g (map g I) (map g J) = exc g I J
  span {g e : Point} {I : E.Part} : e .slow = 0 → e .round = 0 → e .rest = 0 → 𝒟.Def g I → gap (g + e) (map (g + e) (𝒟.span e I)) (𝒟'.span e (map g I)) = 0

namespace Copy

variable (c : Copy E E')

structure Maps (π : E'.Endo 0) (𝒟 : Family E) (𝒟' : Family E') : Prop where
  fine : 𝒟.IsFine
  fine' : 𝒟'.IsFine
  corner : c.IsCorner π
  op_corner : 𝒟'.Op π
  has {g : Point} : 𝒟.Has g → 𝒟'.Has g
  base {g : Point} : 𝒟.Has g → c.Holds g 𝒟.base 𝒟'.base
  op {e : Point} {u : E.Endo e} : 𝒟.Op u → ∃ u', 𝒟'.Op u' ∧ c.Takes u u'
  atom {g : Point} {I : E.Part} : 𝒟.Has g → 𝒟.Atom g I → ∃ I', 𝒟'.Atom g I' ∧ c.Tracks g I I'

variable {c}

theorem Tracks.sits_of (h : c.Tracks g I I') (t : c.Tracks g J J') (k : c.IsCorner π) (s : Sits g I J) : Sits g (π.map I') (π.map J') := (h.exc t k).trans_le s

theorem Tracks.span (h : c.Tracks g I I') (e) : c.Tracks (g + e) (⨆ φ, (E.monomial (e := e) φ).endo.map I) (⨆ φ, (E'.monomial (e := e) φ).endo.map I') :=
  .iSup fun φ => h.map (c.takes_monomial φ)

namespace Maps

variable (m : c.Maps π 𝒟 𝒟')
include m

theorem exists_tracks (h : 𝒟.Def g I) : ∃ I', 𝒟'.Def g I' ∧ c.Tracks g I I' := by
  induction h with
  | top p => exact ⟨_, .top (m.has p), by simpa using Tracks.principal (.top (c := c) p.pos)⟩
  | bot p => exact ⟨_, .bot (m.has p), .principal (m.base p)⟩
  | atom p a => exact let ⟨_, a, t⟩ := m.atom p a; ⟨_, .atom (m.has p) a, t.sup (.principal (m.base p))⟩
  | @sSup _ s n _ h =>
    have := n.to_subtype
    choose I a t using fun I : s => h _ I.2
    rw [sSup_eq_iSup']; exact ⟨_, .iSup a, .iSup t⟩
  | inf _ _ h k => exact let ⟨_, a, s⟩ := h; let ⟨_, b, t⟩ := k; ⟨_, a.inf b, s.inf t⟩
  | map z o k h => exact let ⟨_, a, s⟩ := h; let ⟨_, b, t⟩ := m.op o; ⟨_, a.map z b, (s.map t).sup (.principal (m.base (k.has.add _)))⟩
  | comap z o p _ h => exact let ⟨_, a, s⟩ := h; let ⟨_, b, t⟩ := m.op o; ⟨_, a.comap z b (m.has p), s.comap t p.pos⟩
  | @solve _ _ _ _ _ s _ _ _ _ _ y p q h k =>
    choose I a t using h
    choose J b r using k
    have key j i : ∃ u : ∀ n, Shifted (E'.M n) ((s n).b j - (s n).a i), ((∀ n, (u n).app = 0) ∨ ∃ (e : Point) (v : E'.Endo e), 𝒟'.Op v ∧
        ∀ n, v.shift n = (s n).b j - (s n).a i ∧ (v.u n).app = (u n).app) ∧ ∀ {n} {a b : Deg H}, IsConvex a.1 → IsConvex b.1 → a + ((s n).b j - (s n).a i) = b →
          (c.level n).Takes a b (((s n).u j i).app a b) ((u n).app a b) := by
      obtain z | ⟨e, v, o, z⟩ := y.op j i
      · exact ⟨fun _ => ⟨0, by simp⟩, .inl fun _ => rfl, fun p q _ => by rw [z]; exact c.takes_zero p q⟩
      · obtain ⟨w, o, t⟩ := m.op o
        have k n := (congrFun t.shift n).trans (z n).1
        exact ⟨fun n => (w.u n).cast (k n), .inr ⟨e, w, o, fun n => ⟨k n, rfl⟩⟩, fun p q e => (z _).2 ▸ t.out p q ((z _).1.symm ▸ e)⟩
    choose u o l using key
    exact ⟨_, .solve (s := fun n => ⟨(s n).a, (s n).b, (u · · n)⟩) ⟨y.left, y.right, y.zero, o⟩ a b,
      (Tracks.solve t r fun h k => .solve y h k l).sup (.principal (m.base (Family.Def.solve y p q).has))⟩

set_option linter.unusedVariables false in
def map (m : c.Maps π 𝒟 𝒟') (g : Point) (I : E.Part) : E'.Part := ⨆ J' : {J' // 𝒟'.Def g J' ∧ ∃ J ≤ I, c.Tracks g J J'}, π.map J'.1 ⊔ 𝒟'.bot

theorem sits_map (t : c.Tracks g I I') : Sits g (m.map g I) (π.map I' ⊔ 𝒟'.bot) :=
  .iSup_le fun ⟨_, _, _, l, s⟩ => (s.sits_of t m.corner (.of_le l)).sup (.of_le le_rfl)

theorem gap_map (h : 𝒟.Def g I) (t : c.Tracks g I I') : gap g (m.map g I) (π.map I' ⊔ 𝒟'.bot) = 0 :=
  let ⟨J', a, s⟩ := m.exists_tracks h
  gap_eq_zero.2 ⟨m.sits_map t, ((t.sits_of s m.corner (.of_le le_rfl)).sup (.of_le le_rfl)).trans
    (.of_le (le_iSup (fun J' : {J' // _} => π.map J'.1 ⊔ 𝒟'.bot) ⟨J', a, I, le_rfl, s⟩))⟩

theorem excess_map_sup_bot (p : 𝒟.Has g) (s : c.Tracks g I I') (t : c.Tracks g J J') : exc g (π.map I' ⊔ 𝒟'.bot) (π.map J' ⊔ 𝒟'.bot) = exc g I (J ⊔ 𝒟.bot) := by
  rw [excess_sup_left₂, excess_eq_zero_of_le (I := 𝒟'.bot) le_sup_right, add_zero, sup_of_le_right (le_sup_right (a := π.map J'))]
  exact s.excess_map_corner_eq ((t.corner m.corner).sup (.principal (m.base p))) m.corner

theorem gap_corner (h : 𝒟.Def g I) (t : c.Tracks g J J') : gap g (m.map g I) (π.map J' ⊔ 𝒟'.bot) = gap g I (J ⊔ 𝒟.bot) := by
  obtain ⟨I', -, s⟩ := m.exists_tracks h
  have e := m.gap_map h s
  have r : gap g (π.map J' ⊔ 𝒟'.bot) (π.map J' ⊔ 𝒟'.bot) = 0 := by simp [gap]
  rw [gap, excess_congr_of_gap_eq_zero e r, excess_congr_of_gap_eq_zero r e, m.excess_map_sup_bot h.has s t, m.excess_map_sup_bot h.has t s, gap, excess_sup_left₂ g J, excess_eq_zero_of_le (h.bot_le m.fine), add_zero, sup_comm I]

def transfer : Transfer 𝒟 𝒟' where
  map := m.map
  isDef {g I} h := let ⟨J', a, s⟩ := m.exists_tracks h
    have : Nonempty {J' // 𝒟'.Def g J' ∧ ∃ J ≤ I, c.Tracks g J J'} := ⟨J', a, I, le_rfl, s⟩
    .iSup fun J => by simpa only [add_zero] using J.2.1.map rfl m.op_corner
  mono g _ _ l := iSup_mono' fun ⟨J', a, J, k, t⟩ => ⟨⟨J', a, J, k.trans l, t⟩, le_rfl⟩
  bot {g} p := have t := Tracks.principal (m.base p); have e := gap_eq_zero.1 (m.gap_map (.bot p) t)
    gap_eq_zero.2 ⟨e.1.trans ((t.sits m.corner).sup_le (.of_le le_rfl)), (Sits.of_le le_sup_right).trans e.2⟩
  exc h k := by
    obtain ⟨_, -, s⟩ := m.exists_tracks h
    obtain ⟨_, -, t⟩ := m.exists_tracks k
    rw [excess_congr_of_gap_eq_zero (m.gap_map h s) (m.gap_map k t), m.excess_map_sup_bot h.has s t, sup_of_le_left (k.bot_le m.fine)]
  span {g e I} z a b h := by
    obtain ⟨I', k, t⟩ := m.exists_tracks h
    have p := gap_eq_zero.1 ((m.fine.plain h).gap_monomial a b)
    have q := gap_eq_zero.1 ((add_zero g ▸ (m.fine'.plain k).plain_map π).gap_monomial a b)
    have r := gap_eq_zero.1 (m.gap_map h t)
    have s := gap_eq_zero.1 ((m.gap_corner (h.span m.fine z) (t.span e)).trans (gap_eq_zero.2 ⟨p.1.sup (.of_le le_rfl), p.2.sup (.of_le le_rfl)⟩))
    simp only [π.gc.l_iSup, Scalar.map_comm _ π] at s
    have u : 𝒟'.span e (π.map I' ⊔ 𝒟'.bot) = Stage.span e (π.map I') ⊔ 𝒟'.bot := by rw [Family.span, span_sup, sup_assoc, sup_of_le_right (span_le e 𝒟'.bot)]
    exact gap_eq_zero.2 ⟨s.1.trans ((q.2.sup (.of_le le_rfl)).trans (u ▸ (r.2.span e).sup (.of_le le_rfl))),
      .trans (u ▸ (r.1.span e).sup (.of_le le_rfl)) ((q.1.sup (.of_le le_rfl)).trans s.2)⟩

end Maps

variable (c) {x : F.Axis}

theorem takes_form {t n f} (h : f ∈ x.Q.forms t n) {a b : Deg H} (p : IsConvex a.1) (q : IsConvex b.1) (e : b - a = F.deg (x.i.by t) n) :
    (c.level n).Takes a b (Model.Over.mul _ a b (Transport.fixed _ f)).hom (Model.Over.mul _ a b (Transport.fixed _ f)).hom := by
  rw [F.deg_by, x.eq] at e
  have sub {Y : X.Over} (M : Y.Mod H) {u v} (h : u ∈ x.Q.forms t n) (k : v ∈ x.Q.forms t n) : (Model.Over.mul M a b (Transport.fixed _ (u - v))).hom =
      (Model.Over.mul M a b (Transport.fixed _ u)).hom - (Model.Over.mul M a b (Transport.fixed _ v)).hom := by
    rw [eq_sub_iff_add_eq, ← ModuleCat.hom_add, ← map_add, ← of_add (e ▸ (x.Q.forms_mem Y (sub_mem h k)).2) (e ▸ (x.Q.forms_mem Y k).2)]
    congr; ext; simp [Transport.fixed]
  have zero {Y : X.Over} (M : Y.Mod H) := sub M (zero_mem _) (zero_mem _)
  simp only [sub_self] at zero
  induction h using AddSubgroup.closure_induction with
  | mem _ h => obtain ⟨α, h, rfl⟩ := h; exact c.takes_unit p q (e ▸ x.Q.val_le h n)
  | zero => rw [zero, zero]; exact c.takes_zero p q
  | add u v k l s r =>
    rw [show u + v = u - (0 - v) by simp]; simp only [sub _ k (sub_mem (zero_mem _) l), sub _ (zero_mem _) l, zero]; exact s.sub ((c.takes_zero p q).sub r)
  | neg v l r => rw [← zero_sub]; simp only [sub _ (zero_mem _) l, zero]; exact (c.takes_zero p q).sub r

theorem takes_round (K : Rounding x) (l) : (c.pow _).Takes (K.endo E l) (K.endo E' l) := ⟨rfl, fun {n a b} p q e =>
  have e : b - a = F.deg (x.i.by K.e) n := sub_eq_of_eq_add' e.symm
  have k := Rough.Copy.takes_pow (f := c.level n) (U := ((K.endo E l).u n).app a b) (U' := ((K.endo E' l).u n).app a b) p q
    (fun i j => by simpa only [Model.Over.mul, e] using! c.takes_form (K.mem l n i j) p q e) (Shifted.matrix_apply _) (Shifted.matrix_apply _)
  ⟨p, q, k.left, k.right⟩⟩

variable {c} in
theorem holds_image {κ : Type} [Fintype κ] {u : κ → E.Endo e} {u' : κ → E'.Endo e} (t : ∀ k, c.Takes (u k) (u' k)) (p : 𝒟.Has g) (l : e ≤ 𝒟.low) :
    c.Holds g (Finset.univ.sup fun k => (u k).push ⊤) (Finset.univ.sup fun k => (u' k).push ⊤) := by
  obtain ⟨g, q, rfl⟩ := p.exists_add l
  induction Finset.univ (α := κ) using Finset.cons_induction with
  | empty => exact .bot p.pos
  | cons k _ _ h => rw [Finset.sup_cons, Finset.sup_cons]; exact ((Holds.top q).push (t k)).sup h

theorem maps_family (K : Rounding x) (h : x.i ≠ .slow) : (c.pow _).Maps (c.corner.pow _) (K.family E) (K.family E') :=
  ⟨K.isFine h _, K.isFine h _, c.isCorner.pow _, ⟨_, rfl⟩, id, fun p => holds_image (c.takes_round K) p K.by_le,
    fun ⟨v, e⟩ => ⟨_, ⟨_, rfl⟩, e ▸ (c.takes_endo v).pow _⟩, fun _ => False.elim⟩

theorem lim_inner {m m' n} {a : Deg H} (p : IsConvex a.1) (u) : ((c.pow m').pow m).lim n a a (innerMap u) = innerMap ((c.pow m).lim n a a u) := by
  let U i j := .proj (φ := fun _ => (E.M n).obj a) i ∘ₗ u ∘ₗ .single _ (fun _ => (E.M n).obj a) j
  have e v i : u v i = ∑ j, U i j (v j) := by
    conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
    exact Finset.sum_apply ..
  refine LinearMap.ext fun v => funext₂ fun i j => (congrFun (Rough.Copy.pow_apply (f := (c.pow m').level n) (U := innerMap u) (u := fun i j => (U i j).compLeft _)
    (fun v i => funext fun j => .symm ((Finset.sum_apply ..).trans (e (v · j) i).symm)) v i) j).trans ((Finset.sum_apply ..).trans ?_)
  refine .trans (Finset.sum_congr rfl fun l _ => ?_) (Rough.Copy.pow_apply (f := c.level n) e (v · j) i).symm
  have t := (c.level n).takes_lim p p (U i l)
  exact congr($((t.pow _).right) (v l) j).trans ((Rough.Copy.pow_corner ..).trans congr($t.right.symm (v l j)))

variable {c} in
theorem Holds.inner {m N N'} (h : (c.pow m).Holds g N N') (m') : ((c.pow m').pow m).Holds g (N.inner m') (N'.inner m') := fun e a near => (h e near).mono fun n h => by
  have := ((E.pow m).isTame.plain n).space
  have := (((E.pow m').pow m).isTame.plain n).space
  obtain ⟨p, k⟩ := exists_projection h.fg
  refine .of_proj h.1 (p := innerMap p) ⟨fun _ => Sub.mem_inner.2 fun _ => k.map_mem _, fun _ m => funext₂ fun i j => congrFun (k.map_id _ (Sub.mem_inner.1 m j)) i⟩ ?_ fun v m => ?_
  · exact (congrArg LinearMap.range (c.lim_inner (m' := m') h.1 p)).trans_le fun _ ⟨v, e⟩ => Sub.mem_inner.2 fun j => h.lower h.1 k.range.le ⟨(v · j), e ▸ rfl⟩
  · have z j := sub_eq_zero.1 (congr($(map_sub ((c.pow _).lim n _ _) p .id) (v · j)).symm.trans (h.upper (u := p - LinearMap.id) (fun y m => by simp [k.map_id y m]) (Sub.mem_inner.1 m j)))
    exact congr($(c.lim_inner h.1 p) v).trans (.trans (funext₂ fun i j => congrFun (z j) i) congr($(c.lim_inner h.1 .id) v).symm)

variable {c} in
theorem Tracks.inner {m I I'} (h : (c.pow m).Tracks g I I') (m') : ((c.pow m').pow m).Tracks g (I.inner m') (I'.inner m') :=
  .of_tendsto ((tendsto_image ..).comp tendsto_fst) ((tendsto_image ..).comp tendsto_snd) (h.mono fun _ x => x.inner m')

theorem sits_endo (k : c.IsCorner π) (u : E.Endo e) (p : g.Pos) : Sits (g + e) (.principal ((c.endo u).push ⊤)) (π.map (.principal ((c.endo u).push ⊤))) := by
  rw [Endo.map_principal]
  refine le_of_tendsto (tendsto_excess₂ ..) ((Frame.Tiny.above (a := F.deg (g + e) - u.shift) u.near.neg.congr p).isConvex.mono fun n p => ?_)
  rw [term_eq, k.push (F.convex_deg ..), relLength_eq_zero_of_le, zero_div]
  obtain ⟨a, k⟩ : ∃ a, a + u.shift n = F.deg (g + e) n := ⟨_, sub_add_cancel ..⟩
  have q := k ▸ F.convex_deg _ n
  rw [Pi.sub_apply, ← k, add_sub_cancel_right] at p
  rw [← k, Endo.push, ((c.endo u).u n).map_apply (a := a) (b := a + u.shift n) rfl, ← Submodule.map_comp]
  exact (congrArg (Submodule.map · _) ((c.app _ p q).trans ((c.level n).takes_hom _ p q rfl).right)).le

def images (U : E.Images g) : E'.Images g := ⟨fun k => c.endo (U.u k), U.slow, U.lt⟩

theorem exists_covers (K : Rounding F.first) {U : (K.on E).Images e} {J} (h : K.Covers E g U J) : ∃ J', K.Covers E' g ((c.pow _).images U) J' ∧ (c.pow _).Tracks g J J' := by
  have m := c.maps_family K (by simp)
  obtain ⟨J', b, t⟩ := m.exists_tracks h.isDef
  refine ⟨_, ⟨h.le, by simpa only [add_zero] using! b.map rfl m.op_corner, ?_⟩,
    sup_of_le_left (h.isDef.bot_le m.fine) ▸ (t.corner m.corner).sup (.principal (m.base h.isDef.has))⟩
  have a := gap_eq_zero.1 (m.gap_map h.isDef t)
  have r : (c.pow _).Tracks g U.part ((c.pow _).images U).part := .iSup (κ := U.κ) fun k => by
    obtain ⟨_, p, rfl⟩ := U.exists_add h.le k
    exact .principal ((Holds.top p).push ((c.pow _).takes_endo _))
  have b := gap_eq_zero.1 ((m.gap_corner h.isDef r).trans h.near)
  refine gap_eq_zero.2 ⟨(a.2.trans b.1).trans ((r.sits m.corner).sup (.of_le le_rfl)), (Sits.sup (.iSup_le fun k => ?_) (.of_le le_rfl)).trans (b.2.trans a.1)⟩
  obtain ⟨_, p, rfl⟩ := U.exists_add h.le k
  exact .mono ((c.pow _).sits_endo m.corner (U.u k) p) le_rfl ((Endo.gc _).monotone_l (le_iSup_of_le k le_rfl))

theorem maps_both (K : Rounding F.first) (K' : Rounding F.second) : ((c.pow _).pow _).Maps ((c.corner.pow _).pow _) (K.both K' E) (K.both K' E') := by
  refine ⟨K.isFine_both .., K.isFine_both .., (c.isCorner.pow _).pow _, ⟨_, rfl⟩, id, fun p => .sup (holds_image ((c.pow _).takes_round K) p (le_add_right K.by_le)) ?_,
    fun ⟨v, e⟩ => ⟨_, ⟨_, rfl⟩, e ▸ ((c.takes_endo v).pow _).pow _⟩, ?_⟩
  · rw [Rounding.pow_rel, Rounding.pow_rel]; exact holds_image (fun l => (c.takes_round K' l).pow _) p (le_add_left K'.by_le)
  rintro _ _ - ⟨J, J₀, g, δ, U, rfl, e, p, l, k, h⟩
  obtain ⟨J', h, t⟩ := c.exists_covers K h
  obtain ⟨_, k, -⟩ := c.exists_covers K k
  exact ⟨_, ⟨J', _, g, δ, _, rfl, e, p, l, k, h⟩, t.inner _⟩

def family (K : Rounding F.first) : Transfer (K.family E) (K.family E') := (c.maps_family K (by simp)).transfer

def both (K : Rounding F.first) (K' : Rounding F.second) : Transfer (K.both K' E) (K.both K' E') := (c.maps_both K K').transfer

end Copy

end FormsAsCovers.Summit.Products.Lat
