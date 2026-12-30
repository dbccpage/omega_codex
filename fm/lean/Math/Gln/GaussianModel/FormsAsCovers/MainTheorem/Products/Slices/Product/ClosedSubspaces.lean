import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Product.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SaturatedChains.ChainHulls
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.Defs

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open Grand.Limit Filter Topology Finset Stage Steps

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {𝒟 : Family W} {E : Stage F}
  {g o : Point} {I J I' N T T₀ T₁ : W.Part} {i : Dir} {μ e e' η ζ : ℝ} {q : ℕ} {t v : ℚ≥0}

theorem Stage.Sits.spans (h : Sits g I J) (𝒟 : Family W) (o) : Sits (g + o) (𝒟.span o I) (𝒟.span o J) := (h.span o).sup (.of_le le_rfl)

namespace Family

theorem span_swap (𝒟 : Family W) (o o' I) : 𝒟.span o (𝒟.span o' I) = 𝒟.span o' (𝒟.span o I) := by
  simp only [span, Stage.span_sup, sup_assoc, sup_of_le_right (span_le _ 𝒟.bot), Stage.span_comm o o']

namespace Lasts

theorem mono (h : 𝒟.Lasts i μ g I J e) (l : e ≤ e') : 𝒟.Lasts i μ g I J e' := fun _ a b c => (h a b c).trans (by linarith)

theorem le (h : 𝒟.Lasts i μ g I J e) (a : 𝒟.Def g I) (l : I ≤ J) (n : 𝒟.Def g N) (m : N ≤ J) :
    μ * exc g N I ≤ exc (g + i.by 1) (𝒟.span (i.by 1) N) (𝒟.span (i.by 1) I) + e := by
  simpa only [𝒟.span_sup, excess_sup_self₂] using h (n.sup a) le_sup_right (sup_le m l)

theorem trans (h : 𝒟.Lasts i μ g I J e) (k : 𝒟.Lasts i μ g J T e') (b : 𝒟.Def g J) (l : I ≤ J) (m : J ≤ T) : 𝒟.Lasts i μ g I T (e + e') := fun N n x y => by
  have u := excess_inf_right₂ g N J I
  have v := excess_inf_right₂ (g + i.by 1) (𝒟.span (i.by 1) N) (𝒟.span (i.by 1) J) (𝒟.span (i.by 1) I)
  rw [inf_of_le_right l] at u; rw [inf_of_le_right (𝒟.span_mono _ l)] at v
  rw [u, v]
  linarith [h (n.inf b) (le_inf x l) inf_le_right, k.le b m n y, excess_mono₂ ((𝒟.span_mono (i.by 1)).map_inf_le N J) (le_refl (𝒟.span (i.by 1) I)) (g + i.by 1)]

theorem near (h : 𝒟.Lasts i μ g I J e) (z : 0 ≤ μ) (a : 𝒟.Def g I) (b : 𝒟.Def g J) (l : I ≤ J) (I' J') :
    𝒟.Lasts i μ g I' J' (e + μ * (exc g I I' + exc g J' J) + exc (g + i.by 1) (𝒟.span (i.by 1) I') (𝒟.span (i.by 1) I)) := fun N n _ y => by
  have : exc g N I' ≤ exc g (N ⊓ J) I + (exc g I I' + exc g J' J) := by
    linarith [excess_triangle₃ g N I I', excess_inf_right₂ g N J I, excess_mono₂ (le_refl N) (inf_le_right (a := J) (b := I)) g, excess_mono₂ y (le_refl J) g]
  linarith [mul_le_mul_of_nonneg_left this z, h.le a l (n.inf b) inf_le_right, (excess_mono₂ (𝒟.span_mono (i.by 1) (inf_le_left (a := N) (b := J))) le_rfl _).trans
    (excess_triangle₃ (g + i.by 1) _ (𝒟.span (i.by 1) I') (𝒟.span (i.by 1) I))]

theorem congr (h : 𝒟.Lasts i μ g I ⊤ e) (z : 0 ≤ μ) (a : 𝒟.Def g I) (k : gap g I I' = 0) : 𝒟.Lasts i μ g I' ⊤ e := by
  obtain ⟨x, y⟩ := gap_eq_zero.1 k
  simpa only [x.eq, (y.spans 𝒟 _).eq, excess_self₂, add_zero, mul_zero] using h.near z a (.top a.has) le_top I' ⊤

theorem twist (h : 𝒟.Lasts i μ g I ⊤ e) (fine : 𝒟.IsFine) (z : 0 ≤ μ) (a : 𝒟.Def g I) (b : 𝒟.Def g J) (x : W.Scalar o) (flat : o .slow = 0) (I' J')
    (l : x.endo.map I ≤ I') : 𝒟.Lasts i μ (g + o) I' J' (e + μ * exc (g + o) J' (x.endo.map J ⊔ I') +
      exc (g + i.by 1) (𝒟.span (i.by 1) J ⊓ x.endo.comap (𝒟.span (i.by 1) I')) (𝒟.span (i.by 1) I)) := fun N n p y => by
  have first : exc (g + o) N I' ≤ exc g (J ⊓ x.endo.comap N) I + exc (g + o) J' (x.endo.map J ⊔ I') := by
    have u := excess_sup_left₂ (g + o) (x.endo.map J) N I'
    rw [sup_comm, excess_sup_left₂, sup_of_le_left p, x.scalar_excess_map_eq_comap, x.scalar_excess_map_eq_comap] at u
    linarith [excess_inf_right₂ g J (x.endo.comap N) I, excess_mono₂ (le_refl J) (inf_le_of_right_le (a := x.endo.comap N) (x.endo.gc.le_u l)) g,
      excess_mono₂ y (le_refl (x.endo.map J ⊔ I')) (g + o)]
  have main := h.le a le_top (b.inf (.comap flat (fine.scalar x) a.has n)) le_top
  have u := excess_mono₂ (fine.map_span_le (fine.scalar x) (x.endo.gc.l_le (inf_le_right (a := J) (b := x.endo.comap N))) (i.by 1)) (le_refl (𝒟.span (i.by 1) I')) (g + i.by 1 + o)
  have v := 𝒟.span_mono (i.by 1) (inf_le_left (a := J) (b := x.endo.comap N))
  rw [x.scalar_excess_map_eq_comap, add_right_comm] at u
  generalize 𝒟.span (i.by 1) (J ⊓ x.endo.comap N) = S, x.endo.comap (𝒟.span (i.by 1) I') = K at main u v ⊢
  linarith [mul_le_mul_of_nonneg_left first z, excess_inf_right₂ (g + i.by 1) S K (𝒟.span (i.by 1) I), excess_mono₂ (le_refl S) (inf_le_right (a := K) (b := 𝒟.span (i.by 1) I)) (g + i.by 1),
    excess_mono₂ (inf_le_inf_right K v) (le_refl (𝒟.span (i.by 1) I)) (g + i.by 1)]

end Lasts

theorem Def.exists_detector (h : 𝒟.Def g I) (fine : 𝒟.IsFine) (z : o .slow = 0 ∧ o .round = 0 ∧ o .rest = 0) (p : 0 < η) :
    ∃ s : Finset (∀ n, F.Polys o n), exc g (s.inf fun f => (W.ofPoly f).endo.comap (𝒟.span o I)) I ≤ 𝒟.kernel g o I ⊤ + 2 * η := by
  classical
  let K (s : Finset (∀ n, F.Polys o n)) := s.inf fun f => (W.ofPoly f).endo.comap (𝒟.span o I)
  obtain ⟨k, le⟩ := 𝒟.exists_le_kernel g o I ⊤ p
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt p (k : ℝ)
  obtain ⟨s, near⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ s, Part.size (K s) g) q)
  obtain ⟨f, gen⟩ := exists_general_of (W.polyHom (e := o)) (fun _ : Unit => g) (fun _ => K s) fun _ => 𝒟.span o I
  have ins : K (insert f s) = K s ⊓ _ := Finset.inf_insert.trans (inf_comm ..)
  have isDef : 𝒟.Def g (K (insert f s)) := Finset.inf_induction (.top h.has) (fun _ a _ => a.inf) fun _ _ => .comap z.1 (fine.scalar _) h.has (h.span fine z.1)
  have a : Sits (g + o) (𝒟.span o (K (insert f s))) ((W.ofPoly f).endo.map (K s) ⊔ 𝒟.span o I) := by
    refine .sup_le ((fine.plain isDef).sits_span fun _ p => ?_) (.of_le (le_sup_of_le_right le_sup_right))
    obtain ⟨κ, _, φ, l, dv⟩ := F.mem_kept (e := o) p z.2.1 z.2.2
    exact ⟨κ, _, fun j => W.ofPoly fun n => .of ⟨φ n j, l n j⟩, fun n => by simpa only [ofPoly, polyHom, FreeAbelianGroup.lift_apply_of] using! dv n _, fun j => ins ▸ gen _ ()⟩
  have b := a.excess_le_excess₂ (.of_le (le_refl (𝒟.span o I)))
  rw [excess_sup_self₂, Scalar.scalar_excess_map_eq_comap, excess_eq_size_sub_size_inf g, ← ins] at b
  have := ciInf_le (f := fun s => Part.size (K s) g) ⟨_, Set.forall_mem_range.2 fun _ => size_mono g _root_.bot_le⟩ (insert f s)
  exact ⟨insert f s, (le le_top).trans (by nlinarith [k.cast_nonneg (α := ℝ)])⟩

end Family

namespace Copy.Maps

variable {c : Copy W E} {π : E.Endo 0} {𝒟' : Family E} (m : c.Maps π 𝒟 𝒟') {x : F.Axis} {I' J' : E.Part}
include m

theorem def_copy (h : 𝒟.Def g I) : 𝒟'.Def g (m.map g I) := by simpa only [transfer] using m.transfer.isDef h

theorem copy_mono (l : I ≤ J) (g) : m.map g I ≤ m.map g J := by simpa only [transfer] using m.transfer.mono g l

theorem gap_copy (h : 𝒟.Def g I) (q a b) : letI o := grid q a b 0; gap (g + o) (m.map (g + o) (𝒟.span o I)) (𝒟'.span o (m.map g I)) = 0 := by
  simpa only [transfer] using m.transfer.span (grid_flat q a b) (by simp [grid]) (by simp [grid]) h

theorem excess_le_excess_map_add_excess_span (slopes : 𝒟'.Slopes x) (k : 𝒟'.Def g I') (j : 𝒟'.Def g J') (l : I' ≤ J') (inside : Sits g I' (π.map I' ⊔ 𝒟'.bot)) :
    exc g J' I' ≤ exc g (π.map J') (π.map I') + (d + 1) * exc (g + x.i.by 1) (𝒟'.span (x.i.by 1) J') (𝒟'.span (x.i.by 1) I') := by
  have up := π.gc.le_u (m.fine'.map_bot m.op_corner)
  have low := (slopes (j.inf (.comap (e := 0) rfl m.op_corner k.has (.bot (k.has.add 0))))).1
  generalize x.i.by 1 = o at low
  have none : Sits (g + o) (𝒟'.span o I' ⊓ π.comap 𝒟'.bot) 𝒟'.bot := by
    have e := Endo.excess_eq_map_sup_add_inf_comap m.corner.shift (g + o) 𝒟'.bot (J' := 𝒟'.span o I') le_sup_right
    have := inside.spans 𝒟' o
    rw [m.fine'.span_map_sup m.op_corner, Family.span_bot] at this
    rw [inf_of_le_left up, sup_of_le_right (m.fine'.map_bot m.op_corner)] at e
    exact show _ ≤ _ by linarith [this.excess_le_excess₂ (.of_le (le_refl 𝒟'.bot))]
  have second := low.trans (mul_le_mul_of_nonneg_left (c := exc (g + o) (𝒟'.span o J') (𝒟'.span o I'))
    (((Sits.of_le (le_inf (𝒟'.span_mono o inf_le_left) (π.gc.le_u ((m.fine'.map_span_le m.op_corner (π.gc.l_le inf_le_right) o).trans (𝒟'.span_bot o).le)))).excess_le_excess₂ none).trans
      ((le_add_of_nonneg_left (excess_nonneg₃ ..)).trans (Endo.excess_eq_map_sup_add_inf_comap m.corner.shift _ _ (𝒟'.span_mono o l)).ge)) (by positivity))
  linarith [Endo.excess_eq_map_sup_add_inf_comap m.corner.shift g 𝒟'.bot l, excess_mono₂ (le_refl (J' ⊓ π.comap 𝒟'.bot)) (le_inf (k.bot_le m.fine') up) g,
    excess_sup_sup_le₂ g (π.map J') 𝒟'.bot (π.map I') 𝒟'.bot, excess_self₂ g 𝒟'.bot]

theorem sits_corner (s : Sits g I' J') : Sits g (π.map I') (π.map J') := by
  simpa only [add_zero] using! (Endo.endo_excess_map_eq_comap m.corner.shift g I' (π.map J')).trans_le (s.mono le_rfl (π.gc.le_u_l J'))

theorem gap_inside (h : 𝒟.Def g I) (k : 𝒟'.Def g I') (t : c.Tracks g I I') (inside : Sits g I' (π.map I' ⊔ 𝒟'.bot)) : gap g I' (m.map g I) = 0 :=
  have e := gap_eq_zero.1 (m.gap_map h t)
  gap_eq_zero.2 ⟨inside.trans e.2, e.1.trans ((t.sits m.corner).sup_le (.of_le (k.bot_le m.fine')))⟩

theorem lasts_top (slopes : 𝒟'.Slopes x) (has : 𝒟.Has g) (z : o .slow = 0) (l : μ ≤ (d + 1 : ℝ)⁻¹) : 𝒟'.Lasts x.i μ (g + o) (𝒟'.span o (m.map g ⊤)) ⊤ 0 := fun N n le _ => by
  obtain ⟨a, b⟩ := gap_eq_zero.1 (m.gap_map (I' := ⊤) (.top has) (by simpa using Tracks.principal (.top (c := c) has.pos)))
  have k := (m.def_copy (.top has)).span m.fine' z
  generalize m.map g ⊤ = T at a b k le ⊢
  have gen : Sits (g + o) (π.map (Stage.span o ⊤)) (𝒟'.span o T) := by rw [π.map_span]; exact ((b.mono le_sup_left le_rfl).span o).mono le_rfl le_sup_left
  have top := (m.corner.sits_map (g + o) ⊤).trans (m.sits_corner ((m.sits_corner (sits_top has.pos o)).trans gen))
  have low : 𝒟'.span o (π.map ⊤ ⊔ 𝒟'.bot) ≤ π.map ⊤ ⊔ 𝒟'.bot := sup_le (span_le o _) le_sup_right
  have := m.excess_le_excess_map_add_excess_span slopes k n le (((a.spans 𝒟' o).mono le_rfl low).trans (top.sup (.of_le (le_refl 𝒟'.bot))))
  rw [(top.mono (π.gc.monotone_l le_top) le_rfl).eq, zero_add, ← inv_mul_le_iff₀ (by positivity)] at this
  linarith [mul_le_mul_of_nonneg_right l (excess_nonneg₃ (g + o) N (𝒟'.span o T))]

end Copy.Maps

namespace Family

theorem Def.exists_lasts {x : F.Axis} (h : 𝒟.Def g I) (fine : 𝒟.IsFine) (n : x.i = .one ∨ x.i = .two) (l : 𝒟.kernel g (x.i.by 1) I ⊤ < e) :
    ∀ᶠ μ in 𝓝[>] 0, ∀ {E' : Stage F} {c : Copy W E'} {π 𝒟'} (m : c.Maps π 𝒟 𝒟'), 𝒟'.Slopes x → 𝒟'.Lasts x.i μ g (m.map g I) ⊤ (μ * e) := by
  have z : x.i.by 1 .slow = 0 ∧ x.i.by 1 .round = 0 ∧ x.i.by 1 .rest = 0 := by obtain n | n := n <;> simp [n]
  obtain ⟨s, small⟩ := h.exists_detector fine z (half_pos (sub_pos.2 l))
  filter_upwards [Ioo_mem_nhdsGT (show 0 < 1 / (#s + (d + 1) : ℝ) by positivity)] with μ ⟨pos, lt⟩ E c π 𝒟' m slopes
  obtain ⟨I', k, t, inside⟩ := m.exists_inside h
  refine Lasts.congr (fun J j le _ => ?_) pos.le k (m.gap_inside h k t inside)
  have outer := m.excess_le_excess_map_add_excess_span slopes k j le inside
  generalize x.i.by 1 = o at *
  obtain ⟨S, S', u, a, b⟩ : ∃ S S', c.Tracks (g + o) S S' ∧ Sits (g + o) S (𝒟.span o I) ∧ Sits (g + o) (𝒟'.span o I') S' :=
    ⟨_, _, (t.span o).sup (.principal (m.base (h.has.add _))), (gap_eq_zero.1 ((fine.plain h).gap_monomial z.2.1 z.2.2)).2.sup (.of_le le_rfl),
      (gap_eq_zero.1 ((m.fine'.plain k).gap_monomial z.2.1 z.2.2)).1.sup (.of_le le_rfl)⟩
  have key (s : Finset (∀ n, F.Polys o n)) : ∃ K, c.Tracks g K (s.inf fun f => (E.ofPoly f).endo.comap S') ∧ Sits g K (s.inf fun f => (W.ofPoly f).endo.comap (𝒟.span o I)) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨⊤, by simpa using Copy.Tracks.principal (.top (c := c) h.has.pos), .of_le le_top⟩
    | cons f _ _ ih => simp only [Finset.inf_cons]; exact let ⟨_, v, w⟩ := ih; ⟨_, (u.comap (c.takes_poly f) h.has.pos).inf v, (a.comap _).inf w⟩
  obtain ⟨K, v, w⟩ := key s
  have far := (excess_finsetInf_le_sum₂ s g J fun f => (E.ofPoly f).endo.comap S').trans (s.sum_le_card_nsmul _ _ fun f _ =>
    (Scalar.scalar_excess_map_eq_comap ..).ge.trans ((Sits.of_le (J := 𝒟'.span o J) ((map_le_span _ J).trans le_sup_left)).excess_le_excess₂ b))
  generalize (s.inf fun f => (E.ofPoly f).endo.comap S') = K' at v far
  have corner := (Endo.endo_excess_map_eq_comap m.corner.shift g J (π.map K')).trans_le (excess_mono₂ le_rfl (π.gc.le_u_l K') g)
  rw [add_zero] at corner; rw [nsmul_eq_mul] at far; rw [lt_div_iff₀ (by positivity)] at lt
  have : exc g J I' ≤ (#s + (d + 1)) * exc (g + o) (𝒟'.span o J) (𝒟'.span o I') + e := by
    linarith [excess_triangle₃ g (π.map J) (π.map K') (π.map I'), v.exc t m.corner, w.excess_le_excess₂ (.of_le (le_refl I))]
  linarith [mul_le_mul_of_nonneg_left this pos.le, mul_le_mul_of_nonneg_right lt.le (excess_nonneg₃ (g + o) (𝒟'.span o J) (𝒟'.span o I'))]

namespace HasSmallQuotientKernels

theorem mono (h : 𝒟.HasSmallQuotientKernels g q I e e') (a : e ≤ η) (b : e' ≤ ζ) : 𝒟.HasSmallQuotientKernels g q I η ζ := ⟨h.isDef, fun j l => (h.first j l).mono a, fun j l => (h.second j l).trans b⟩

theorem coarse {k : ℕ} (h : 𝒟.HasSmallQuotientKernels g (k * q) I e e') (p : 0 < k) : 𝒟.HasSmallQuotientKernels g q I e e' :=
  ⟨h.isDef, fun j l => grid_coarse p q 0 j ▸ h.first _ (Nat.mul_le_mul_left k l), fun j l => grid_coarse p q j 0 ▸ h.second _ (Nat.mul_le_mul_left k l)⟩

theorem trim (h : 𝒟.HasSmallQuotientKernels g q I e e') (fine : 𝒟.IsFine) (k : 𝒟.Def g J) (s : Sits g J I) (near : OnGrid q fun o => exc (g + o) (𝒟.span o I) (𝒟.span o J) ≤ ζ) :
    𝒟.HasSmallQuotientKernels g q J (e + ζ) (e' + ζ) := by
  refine ⟨k, fun j l => ((h.first j l).near (by positivity) (h.isDef.span fine (grid_flat ..)) (.top (k.has.add _)) le_top _ _).mono ?_, fun j l => ?_⟩
  · rw [((s.spans 𝒟 _).spans 𝒟 _).eq, excess_self₂, add_zero, add_zero]
    exact add_le_add le_rfl ((mul_le_of_le_one_left (excess_nonneg₃ ..) (inv_le_one_of_one_le₀ (by linarith [d.cast_nonneg (α := ℝ)]))).trans (near 0 q.zero_le j l))
  · refine sub_le_iff_le_add.1 (le_trans (le_ciInf fun z => sub_le_iff_le_add.2 ?_) (h.second j l))
    refine (𝒟.kernel_le _ _ ⊤ z).trans ((excess_triangle₃ ..).trans (add_le_add (Sits.excess_le_excess₂ (.inf (.of_le le_rfl) ?_) (.of_le le_rfl)) (near j l 0 q.zero_le)))
    induction z using Finset.cons_induction with
    | empty => exact .of_le le_top
    | cons f _ _ ih => simp only [Finset.inf_cons]; exact (((s.spans 𝒟 _).spans 𝒟 _).comap f).inf ih

theorem copy {c : Copy W E} {π 𝒟'} (h : 𝒟.HasSmallQuotientKernels g q I e e') (m : c.Maps π 𝒟 𝒟') (slopes : ∀ x ∈ [F.first, F.second], 𝒟'.Slopes x)
    (first : ∀ b ≤ q, letI o := grid q 0 b 0; 𝒟'.Lasts .one (3 * (d + 1))⁻¹ (g + o) (𝒟'.span o (m.map g I)) (𝒟'.span o (m.map g ⊤)) η) :
    𝒟'.HasSmallQuotientKernels g q (m.map g I) η e' := by
  have has := h.isDef.has
  have k := m.def_copy h.isDef
  refine ⟨k, fun j l => ?_, fun j l => le_of_forall_gt_imp_ge_of_dense fun r lt => ?_⟩
  · have top := m.lasts_top (x := F.first) (μ := (3 * (d + 1))⁻¹) (slopes _ (.head _)) has (grid_flat q 0 j) (inv_anti₀ (by positivity) (by linarith [d.cast_nonneg (α := ℝ)]))
    exact ((first j l).trans top ((m.def_copy (.top has)).span m.fine' (grid_flat q 0 j)) (𝒟'.span_mono (grid q 0 j 0) (m.copy_mono le_top g)) le_top).mono (add_zero η).le
  have a := h.isDef.span m.fine (grid_flat q j 0)
  obtain ⟨μ, all, pos : 0 < μ⟩ := ((a.exists_lasts (x := F.second) m.fine (.inr rfl) ((h.second j l).trans_lt lt)).and self_mem_nhdsWithin).exists
  have lasts := (all m (slopes _ (.tail _ (.head _)))).congr pos.le (m.def_copy a) (m.gap_copy h.isDef q j 0)
  exact le_of_mul_le_mul_left (lasts.kernel_le m.fine' (by simp) (k.span m.fine' (grid_flat q j 0)) (.top (k.has.add _)) le_top pos.le) pos

end HasSmallQuotientKernels

end Family

end FormsAsCovers.Summit.Products.Lat
