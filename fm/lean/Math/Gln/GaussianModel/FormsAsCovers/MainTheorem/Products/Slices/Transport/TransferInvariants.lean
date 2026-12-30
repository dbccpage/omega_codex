import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Filtration.TightIntervals
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.PolynomialScalars

namespace FormsAsCovers.Summit.Products.Lat.BridgeTransfer
open Grand.Limit Stage Flight Slices

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {𝒟 : Family W} {W' : Stage F} {𝒟' : Family W'}
  {t : Transfer 𝒟 𝒟'} {g g' e : Point} {I J N T : W.Part} {I' J' N' T' : W'.Part} {u : W.Endo e} {u' : W'.Endo e} {R : ℕ} {f : ℚ≥0} {η τ : ℝ}

theorem sits_of_excess_le (s : Sits g I J) (l : N ≤ I) (h : exc g J N ≤ exc g I N) : Sits g J I := by
  have k := excess_sup_left₂ g J I N
  rw [sup_of_le_left l] at k
  exact show _ ≤ _ by linarith [((Sits.of_le le_rfl).sup_le s).excess_le_excess₂ (.of_le (le_refl N))]

theorem excess_sup_of_le (l : N ≤ J) (g I) : exc g (I ⊔ N) J = exc g I J := by rw [excess_sup_left₂, excess_eq_zero_of_le l, add_zero, sup_of_le_right l]

theorem sits_image (fine : 𝒟.IsFine) (flat : e .slow = 0) (op : 𝒟.Op u) (i : 𝒟.Def g I) (j : 𝒟.Def g J) (s : Sits g I J) : Sits (g + e) (u.map I ⊔ 𝒟.bot) (u.map J ⊔ 𝒟.bot) :=
  .sup_le ((i.excess_map_eq_comap_of_def fine (j.map flat op) u).trans_le (s.mono le_rfl (u.gc.le_u le_sup_left))) (.of_le le_sup_right)

theorem excess_kernel (fine : 𝒟.IsFine) (i : 𝒟.Def g I) (j : 𝒟.Def (g + e) J) (l : u.map N ≤ J) : exc g (I ⊓ u.comap J) N = exc g I N - exc (g + e) (u.map I ⊔ 𝒟.bot) J := by
  rw [excess_sup_of_le (j.bot_le fine), i.excess_map_eq_comap_of_def fine j, eq_sub_iff_add_eq', ← excess_inf_right₂, inf_of_le_right (u.gc.le_u l)]

structure Twin (t : Transfer 𝒟 𝒟') (g : Point) (I : W.Part) (I' : W'.Part) : Prop where
  left : 𝒟.Def g I
  right : 𝒟'.Def g I'
  same : Same g I' (t.map g I)

structure Moves (t : Transfer 𝒟 𝒟') (u : W.Endo e) (u' : W'.Endo e) : Prop where
  fine : 𝒟.IsFine
  fine' : 𝒟'.IsFine
  flat : e .slow = 0
  op : 𝒟.Op u
  op' : 𝒟'.Op u'
  same ⦃g : Point⦄ ⦃I : W.Part⦄ : 𝒟.Def g I → Same (g + e) (u'.map (t.map g I) ⊔ 𝒟'.bot) (t.map (g + e) (u.map I ⊔ 𝒟.bot))

structure BridgeTransferCompat (t : Transfer 𝒟 𝒟') (b : Bridge 𝒟 R e) (b' : Bridge 𝒟' R e) : Prop where
  π (c : Bool) : Moves t (b.π c) (b'.π c)
  γ (i : Fin (R + 1)) : Moves t (b.γ i) (b'.γ i)
  fixed {v : ℚ≥0} (z' : W'.Scalar (Dir.fast.by v)) : z'.IsFixed → ∃ z : W.Scalar _, z.IsFixed ∧ Moves t z.endo z'.endo

variable [NeZero d]
set_option linter.unusedSectionVars false

namespace Twin

theorem of (t : Transfer 𝒟 𝒟') (h : 𝒟.Def g I) : Twin t g I (t.map g I) := ⟨h, t.isDef h, .refl _⟩
theorem bot (t : Transfer 𝒟 𝒟') (p : 𝒟.Has g) : Twin t g 𝒟.bot 𝒟'.bot := ⟨.bot p, .bot (t.isDef (.bot p)).has, (Same.of (t.bot p)).symm⟩

variable (h : Twin t g I I')
include h

theorem cast (eq : g = g') : Twin t g' I I' := eq ▸ h
theorem len (k : Twin t g J J') : exc g I' J' = exc g I J := (h.same.exc k.same).trans (t.exc h.left k.left)
theorem sits (k : Twin t g J J') (s : Sits g I J) : Sits g I' J' := (h.len k).trans_le s

theorem sup (k : Twin t g J J') : Twin t g (I ⊔ J) (I' ⊔ J') :=
  have n := of t (h.left.sup k.left)
  have s := (h.sits n (.of_le le_sup_left)).sup_le (k.sits n (.of_le le_sup_right))
  ⟨n.left, h.right.sup k.right, s, sits_of_excess_le s le_sup_right (by rw [n.len k, excess_sup_self₂, excess_sup_self₂, h.len k])⟩

theorem inf (k : Twin t g J J') : Twin t g (I ⊓ J) (I' ⊓ J') := by
  have n := of t (h.left.inf k.left)
  have s := n.sits k (.of_le inf_le_right)
  refine ⟨n.left, h.right.inf k.right, show _ ≤ _ from ?_, ((n.sits h (.of_le inf_le_left)).inf s).mono (le_inf le_rfl le_rfl) le_rfl⟩
  linarith [excess_inf_right₂ g I' J' (t.map g (I ⊓ J)), excess_inf_right_le₂ g I' J' (t.map g (I ⊓ J)), h.len n, h.len k, excess_inf_right_le₂ g I I J, excess_self₂ g I,
    (Sits.of_le (le_refl I')).excess_le_excess₂ ((s.inf (.of_le le_rfl)).mono (le_inf le_rfl le_rfl) le_rfl)]

theorem span (fine : 𝒟.IsFine) (fine' : 𝒟'.IsFine) (e : Point) (flat : e .slow = 0 ∧ e .round = 0 ∧ e .rest = 0 := by simp [grid]) : Twin t (g + e) (𝒟.span e I) (𝒟'.span e I') :=
  ⟨h.left.span fine flat.1, h.right.span fine' flat.1, (h.same.span e).trans (Same.of (t.span flat.1 flat.2.1 flat.2.2 h.left)).symm⟩

theorem map (m : Moves t u u') : Twin t (g + e) (u.map I ⊔ 𝒟.bot) (u'.map I' ⊔ 𝒟'.bot) := ⟨h.left.map m.flat m.op, h.right.map m.flat m.op',
  .trans ⟨sits_image m.fine' m.flat m.op' h.right (t.isDef h.left) h.same.1, sits_image m.fine' m.flat m.op' (t.isDef h.left) h.right h.same.2⟩ (m.same h.left)⟩

theorem kernel (m : Moves t u u') (j : Twin t (g + e) J J') (n : Twin t g N N') (l : u.map N ≤ J) (l' : u'.map N' ≤ J') : exc g (I' ⊓ u'.comap J') N' = exc g (I ⊓ u.comap J) N := by
  rw [excess_kernel m.fine h.left j.left l, excess_kernel m.fine' h.right j.right l', h.len n, (h.map m).len j]

theorem moved {b : Bridge 𝒟 R e} {b'} (k : BridgeTransferCompat t b b') : Twin t (g + e) (b.moved I) (b'.moved I') := by
  simp only [Bridge.moved, ← Finset.sup_univ_eq_iSup]
  induction Finset.univ (α := Fin (R + 1)) using Finset.cons_induction with
  | empty => simpa only [Finset.sup_empty, bot_sup_eq] using bot t (h.left.has.add e)
  | cons i s _ ih => rw [Finset.sup_cons, Finset.sup_cons, sup_sup_distrib_right, sup_sup_distrib_right _ _ 𝒟'.bot]; exact (h.map (k.γ i)).sup ih

theorem isUniformUpTo_transfer (fine : 𝒟.IsFine) (fine' : 𝒟'.IsFine) (c : 𝒟.HasSmallDefect g I) : 𝒟'.HasSmallDefect g I' := fun τ p => (c τ p).imp fun _ => .imp_right fun k v l => by
  rw [(h.span fine fine' (Dir.fast.by v)).len (bot t (h.left.has.add _)), h.len (bot t h.left.has)]; exact k v l

theorem held_transfer {b : Bridge 𝒟 R (Dir.fast.by (R * f))} {b'} (k : BridgeTransferCompat t b b') (top : Twin t g T T') (roof : Twin t g b.roof b'.roof) (a : Held b g T I η τ) : Held b' g T' I' η τ := by
  have fine := (k.π true).fine
  have fine' := (k.π true).fine'
  have port {I I'} (h : Twin t g I I') c := (h.map (k.π c)).cast (add_zero g)
  have image {g I I' J J'} (i : Twin t g (I ⊔ 𝒟.bot) (I' ⊔ 𝒟'.bot)) (j : Twin t g J J') : exc g I' J' = exc g I J := by
    rw [← excess_sup_of_le (j.right.bot_le fine'), i.len j, excess_sup_of_le (j.left.bot_le fine)]
  have graph {g I I'} (h : Twin t g I I') c := h.kernel (k.π c) (bot t (h.left.has.add 0)) (bot t h.left.has) (fine.map_bot (b.op_π c)) (fine'.map_bot (b'.op_π c))
  refine ⟨h.sits top a.sits, a.small, ⟨roof.right, fun c => (image (port h c) h).trans_le (a.respects.port c), ?_,
    fun c => (image (port h c) (port (roof.inf h) c)).trans_le (a.respects.fills c), fun c => (graph (roof.moved k) c).trans_le (a.respects.graph c),
    fun c v l => (graph ((roof.moved k).span fine fine' (Dir.fast.by v)) c).trans_le (a.respects.later c l)⟩, ⟨fun {v} z' l unit => ?_, fun {v} z' l unit => ?_⟩, fun v l => ?_⟩
  · rw [← b'.first, (h.moved k).len (h.map (k.γ 0)), b.first]; exact a.respects.move
  · obtain ⟨z, unit, m⟩ := k.fixed z' unit
    exact ((h.span fine fine' (Dir.fast.by v)).len (h.map m)).trans_le (a.steady.onto z l unit)
  · obtain ⟨z, unit, m⟩ := k.fixed z' unit
    exact (top.kernel m (h.span fine fine' (Dir.fast.by v)) h ((map_le_span z _).trans le_sup_left) ((map_le_span z' _).trans le_sup_left)).trans_le (a.steady.into z l unit)
  · exact (image (((h.moved k).span fine fine' (Dir.fast.by v)).cast (by rw [add_assoc, by_add])) (h.span fine fine' (Dir.fast.by (R * f + v)))).trans_le (a.moved v l)

end Twin

theorem held_of_same {b : Bridge 𝒟 R (Dir.fast.by (R * f))} (a : Held b g T I η τ) (fine : 𝒟.IsFine) (i : 𝒟.Def g I) (j : 𝒟.Def g J) (n : 𝒟.Def g N) (same : Same g J I)
    (low : Sits g J N) (high : Sits g N T) : Held b g N J η τ :=
  let t : Transfer 𝒟 𝒟 := ⟨fun _ I => I, id, fun _ => monotone_id, by simp [gap], fun _ _ => rfl, by simp [gap]⟩
  have m {e} {u : W.Endo e} (flat : e .slow = 0) (op : 𝒟.Op u) : Moves t u u := ⟨fine, fine, flat, op, op, fun _ _ _ => .refl _⟩
  Twin.held_transfer (t := t) ⟨i, j, same⟩ ⟨fun c => m rfl (b.op_π c), fun i => m rfl (b.op_γ i), fun z h => ⟨z, h, m rfl (fine.scalar z)⟩⟩ (.of t n) (.of t a.respects.isDef)
    ⟨same.2.trans low, a.small, a.respects, ⟨a.steady.onto, fun z l h => ((high.inf (.of_le le_rfl)).excess_le_excess₂ (.of_le le_rfl)).trans (a.steady.into z l h)⟩, a.moved⟩

theorem Twin.held_grid_of_twin {b : Bridge 𝒟' R (Dir.fast.by (R * f))} (h : Twin t g I I') (top : Twin t g T T') (fine : 𝒟.IsFine) (fine' : 𝒟'.IsFine) (le : I ≤ T) (small : τ ≤ η) (q i j)
    (k : letI o := grid q i j 0; letI J := t.map (g + o) (𝒟.span o I); b.Respects (g + o) J η ∧ 𝒟'.Steady (g + o) J (t.map (g + o) ⊤) (4 * R * f) τ ∧ ∀ v ≤ 3 * R * f,
      exc (g + o + Dir.fast.by (R * f + v)) (Stage.span (Dir.fast.by v) (b.moved J)) (𝒟'.span (Dir.fast.by (R * f + v)) J) ≤ τ) :
    Held b (g + grid q i j 0) (𝒟'.span (grid q i j 0) T') (𝒟'.span (grid q i j 0) I') η τ :=
  have s := h.span fine fine' (grid q i j 0)
  have top := top.span fine fine' (grid q i j 0)
  held_of_same ⟨.of_le (t.mono _ le_top), small, k.1, k.2.1, k.2.2⟩ fine' (t.isDef s.left) s.right top.right s.same (s.sits top (.of_le (𝒟.span_mono _ le)))
    (top.sits (.of t (.top top.left.has)) (.of_le le_top))

theorem sits_moves (b : Bridge 𝒟 R (Dir.fast.by (R * f))) (fine : 𝒟.IsFine) (i : 𝒟.Def g I) (j : 𝒟.Def g J) (s : Same g J I)
    (h : Sits (g + Dir.fast.by (R * f)) (b.moved I) (𝒟.span (Dir.fast.by (R * f)) I)) : Sits (g + Dir.fast.by (R * f)) (b.moved J) (𝒟.span (Dir.fast.by (R * f)) J) :=
  .trans (.sup_le (.iSup_le fun k => (sits_image fine rfl (b.op_γ k) j i s.1).mono le_sup_left (sup_le_sup_right (le_iSup (b.γ · |>.map I) k) _)) (.of_le le_sup_right))
    (h.trans (s.span _).2)

theorem moves {c : Copy W W'} {π} (m : c.Maps π 𝒟 𝒟') (k : c.Bears u u') (flat : e .slow = 0) (op : 𝒟.Op u) (op' : 𝒟'.Op u') : Moves m.transfer u u' := by
  refine ⟨m.fine, m.fine', flat, op, op', fun g I h => ?_⟩
  have inside {g I I'} (t : c.Tracks g I I') (l : 𝒟'.bot ≤ I') : Sits g (m.transfer.map g I) I' := (m.sits_map t).trans ((t.sits m.corner).sup_le (.of_le l))
  obtain ⟨J, j, t, s⟩ := m.exists_inside h
  have i := Twin.of m.transfer h
  have b := Twin.bot m.transfer (h.has.add e)
  have n := Twin.of m.transfer (b.left.comap flat op h.has)
  have base : c.Tracks (g + e) 𝒟.bot 𝒟'.bot := .principal (m.base b.left.has)
  have le := (inside ((k.map t).sup base) le_sup_right).trans (sits_image m.fine' flat op' j i.right (s.trans (gap_eq_zero.1 (m.gap_map h t)).2))
  refine ⟨sits_of_excess_le le (N := 𝒟'.bot) ((m.transfer.isDef (h.map flat op)).bot_le m.fine') ?_, le⟩
  rw [(Twin.of m.transfer (h.map flat op)).len b, excess_sup_self₂, excess_sup_self₂, h.excess_map_eq_comap_of_def m.fine b.left, i.right.excess_map_eq_comap_of_def m.fine' b.right, ← i.len n]
  exact (Sits.of_le le_rfl).excess_le_excess₂ (inside (k.comap base h.has.pos) (u'.gc.le_u (m.fine'.map_bot op')))

end FormsAsCovers.Summit.Products.Lat.BridgeTransfer
