import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Transport.FormalInvariance
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.SecondSlices.TransferComposition
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.TestFunctionals.PreparedCopies

namespace FormsAsCovers.Summit.Products.Lat
open Grand.Limit Stage Flight Slices BridgeTransfer

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {K : Rounding F.first} {K' : Rounding F.second}
  {E E' : Stage F} {g : Point} {R q : ℕ} {f : ℚ≥0} {η τ : ℝ} {A B T : Part (K.on (K'.on E))}

omit [NeZero d] in
theorem BridgeTransfer.isUniformUpTo_span_top {W : Stage F} {𝒟 : Family W} (fine : 𝒟.IsFine) (has : 𝒟.Has g) (e) : 𝒟.HasSmallDefect (g + e) (𝒟.span e ⊤) := by
  obtain ⟨t, p, low, eq, -⟩ := (Bridges.eventually_lower (has.add e)).exists_gt
  have k := Bridges.isCalm (J := 𝒟.span e ⊤) fine (.top low) 0 p
  rw [zero_add, eq] at k
  exact k (gap_eq_zero.2 ⟨.mono (eq ▸ sits_top low.pos (Dir.fast.by t)) le_top le_rfl, (sits_top has.pos e).mono le_top le_sup_left⟩) le_sup_right

structure Bridge.Carries (b : Bridge (K.both K' E) R (Dir.fast.by (R * f))) (g : Point) (q : ℕ) (A B T : Part (K.on (K'.on E))) (η τ : ℝ) : Prop where
  formal : Bridges.IsFormal K K' g b
  moved : Sits (g + Dir.fast.by (R * f)) (b.moved A) ((K.both K' E).span (Dir.fast.by (R * f)) A)
  held : ∀ I ∈ [(K.both K' E).bot, A, B, T], ∀ i ≤ q, ∀ j ≤ 2 * q, letI o := grid q i j 0; Held b (g + o) ((K.both K' E).span o T) ((K.both K' E).span o I) η τ

set_option maxHeartbeats 600000 in
theorem exists_carries (U : Setup F) [∀ E, U.Fits (K.both K' E)] (full : F.IsFull) (roofs : HasRoofs X F.n₀) (q)
    (calm : ∀ I ∈ [A, B], (K.both K' E).Def g I ∧ ∀ e, e .slow = 0 → (K.both K' E).HasSmallDefect (g + e) ((K.both K' E).span e I)) (pos : 0 < η) :
    ∃ R : ℕ, 3 ≤ R ∧ ∀ τ ∈ Set.Ioc 0 η, ∃ f : ℚ≥0, 0 < f ∧ ∃ (D : Stage F) (c : Lat.Copy E D) (b : Bridge (K.both K' D) R (Dir.fast.by (R * f))), c.IsPrepared ∧
      b.Carries g q ((c.both K K').map g A) ((c.both K K').map g B) ((c.both K K').map g ⊤) η τ := by
  classical
  have fine := K.isFine_both K'
  have has := (calm A (.head _)).1.has
  replace calm : ∀ I ∈ [(K.both K' E).bot, ⊤, A, B], (K.both K' E).Def g I ∧ ∀ e, e .slow = 0 → (K.both K' E).HasSmallDefect (g + e) ((K.both K' E).span e I) :=
    List.forall_mem_cons.2 ⟨⟨.bot has, fun e _ τ p => ⟨1, one_pos, fun t _ => by simpa only [Family.span_bot, excess_self₂, zero_add] using p.le⟩⟩,
      List.forall_mem_cons.2 ⟨⟨.top has, fun e _ => isUniformUpTo_span_top (fine E) has e⟩, calm⟩⟩
  obtain ⟨E', c, prep, -⟩ := E.exists_prepared
  have twin (k : {I // I ∈ [(K.both K' E).bot, ⊤, A, B]} × Fin (q + 1) × Fin (2 * q + 1)) := (Twin.of (c.both K K') (calm _ k.1.2).1).span (fine _) (fine _) (grid q k.2.1 k.2.2 0)
  obtain ⟨R, big, h⟩ := hasBridges full K K' roofs E' _ _ _ (twin · |>.right) (fun k => (twin k).isUniformUpTo_transfer (fine _) (fine _) ((calm _ k.1.2).2 _ (grid_flat ..)))
    (fun k l i a b => by simp [grid, a, b]) η pos
  refine ⟨R, big, fun τ small => ?_⟩
  obtain ⟨f, fp, h⟩ := h τ small.1
  obtain ⟨D, c', b, -, h⟩ := h f fp le_rfl
  have next {I} (h : (K.both K' E).Def g I) : Twin (c'.both K K') g ((c.both K K').map g I) (((c.trans c').both K K').map g I) :=
    ⟨Transfer.isDef _ h, Transfer.isDef _ h, Second.same_trans c c' h⟩
  have held {I} (m : I ∈ [(K.both K' E).bot, ⊤, A, B]) {J} (t : Twin (c'.both K K') g ((c.both K K').map g I) J) i (li : i ≤ q) j (lj : j ≤ 2 * q) :
      Held b (g + grid q i j 0) ((K.both K' D).span (grid q i j 0) (((c.trans c').both K K').map g ⊤)) ((K.both K' D).span (grid q i j 0) J) η τ :=
    t.held_grid_of_twin (next (.top has)) (fine E') (fine D) ((c.both K K').mono g le_top) small.2 q i j (h (⟨I, m⟩, ⟨i, by omega⟩, ⟨j, by omega⟩)).2.2
  have mem : A ∈ [(K.both K' E).bot, ⊤, A, B] := .tail _ (.tail _ (.head _))
  have a := next (calm A mem).1
  obtain ⟨formal, moved, -⟩ := h (⟨A, mem⟩, 0, 0)
  simp only [Fin.val_zero, grid_nil, add_zero, a.left.span_zero (fine _)] at formal moved
  refine ⟨f, fp, D, c.trans c', b, prep.trans c', formal, sits_moves b (fine D) (Transfer.isDef _ a.left) a.right a.same moved, ?_⟩
  simp only [List.forall_mem_cons]
  have z := Twin.bot ((c.trans c').both K K') has
  have last : B ∈ [(K.both K' E).bot, ⊤, A, B] := .tail _ (.tail _ (.tail _ (.head _)))
  exact ⟨held (.head _) ⟨Transfer.isDef _ z.left, z.right, z.same.trans (next z.left).same⟩, held mem a, held last (next (calm B last).1),
    held (.tail _ (.head _)) (next (.top has)), nofun⟩

theorem Bridge.Carries.copy (U : Setup F) [∀ E, U.Fits (K.both K' E)] {b : Bridge (K.both K' E) R (Dir.fast.by (R * f))} (h : b.Carries g q A B T η τ) (c : Lat.Copy E E') {A' B' T'}
    (same : ∀ x ∈ [(A, A'), (B, B'), (T, T')], (K.both K' E).Def g x.1 ∧ (K.both K' E').Def g x.2 ∧ Same g x.2 ((c.both K K').map g x.1)) :
    ∃ b' : Bridge (K.both K' E') R (Dir.fast.by (R * f)), b'.Carries g q A' B' T' η τ ∧ Same g b'.roof ((c.both K K').map g b.roof) ∧
      ∀ ⦃I⦄, (K.both K' E).Def g I → ∀ ⦃I'⦄, (K.both K' E').Def g I' → Same g I' ((c.both K K').map g I) →
        Same (g + Dir.fast.by (R * f)) (b'.moved I') ((c.both K K').map (g + Dir.fast.by (R * f)) (b.moved I)) := by
  obtain ⟨b', formal, echo, roof⟩ := h.formal.copy c
  have fine := K.isFine_both K'
  have twin x m := Twin.mk (t := c.both K K') (same x m).1 (same x m).2.1 (same x m).2.2
  have held := h.held
  simp only [List.forall_mem_cons] at twin held
  obtain ⟨a, z, t, -⟩ := twin
  have key {I I'} (k : Twin (c.both K K') g I I') i j :=
    (k.span (fine _) (fine _) (grid q i j 0)).held_transfer (η := η) (τ := τ) echo (t.span (fine _) (fine _) (grid q i j 0)) (roof _)
  refine ⟨b', ⟨formal, (a.moved echo).sits (a.span (fine _) (fine _) (Dir.fast.by (R * f))) h.moved, ?_⟩, ((roof 0).cast (add_zero g)).same,
    fun I i I' i' s => (Twin.moved ⟨i, i', s⟩ echo).same⟩
  simp only [List.forall_mem_cons]
  exact ⟨fun i x j y => key (.bot _ a.left.has) i j (held.1 i x j y), fun i x j y => key a i j (held.2.1 i x j y), fun i x j y => key z i j (held.2.2.1 i x j y),
    fun i x j y => key t i j (held.2.2.2.1 i x j y), nofun⟩

end FormsAsCovers.Summit.Products.Lat
