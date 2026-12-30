import Gln.GaussianModel.Foundations.Lines.Product.Line

noncomputable section
namespace GaussianFoundations.Lines.Product
open ENNReal
variable {N L : Type} [CompleteLattice L] [Legs (N × Fin 8) L] {r : N} {A : Line L r} {j k : Fin 8} {S : Set (N × Fin 8)}
  {X Y Z U V W : L} {c s t u v w ε : ℝ}

def window (A : Line L r) (k : Fin 8) (ε s : ℝ) : L := (A.tripod k).deg (s + 5 * ε) ⊓ (A.tripod k).x (if s = 0 then 0 else s + 2 * ε)

theorem lies_window : Lies {(r, k)} (window A k ε s) := by unfold window; legs
macro_rules | `(tactic| lies_atom) => `(tactic| apply lies_window)

def smooth (A : Line L r) (j k : Fin 8) (ε : ℝ) (Z : L) : L := ⨆ s ≥ 0, span {(r, j)} ⊥
  (proj ((A.tripod j).deg (s + 2 * ε) ⊓ (A.tripod j).x s) (A.diag j k (2 * ε)) ((A.swap j k).map Z ⊓ window A k ε s))

theorem free_smooth : Lies {(r, j)}ᶜ (smooth A j k ε Z) := lies_iSup fun _ => lies_iSup fun _ => lies_span_compl

theorem lies_smooth (mj : (r, j) ∉ S) (mk : (r, k) ∈ S) (hZ : Lies S Z) : Lies S (smooth A j k ε Z) := by
  have := lies_swap A j k S Z
  have : j ≠ k := by grind
  unfold smooth; legs
macro_rules | `(tactic| lies_rule) => `(tactic| apply lies_smooth)

@[gcongr] theorem smooth_mono (l : Y ≤ Z) : smooth A j k ε Y ≤ smooth A j k ε Z := by unfold smooth; gcongr

theorem smooth_le_iff (hW : Lies {(r, j)}ᶜ W := by legs) : smooth A j k ε Z ≤ W ↔ ∀ s ≥ 0,
    proj ((A.tripod j).deg (s + 2 * ε) ⊓ (A.tripod j).x s) (A.diag j k (2 * ε)) ((A.swap j k).map Z ⊓ window A k ε s) ≤ W := by
  simp only [smooth, iSup_le_iff, span_le_iff lies_bot hW, sup_bot_eq]

variable (h : j ≠ k)
include h

theorem x_le_piece_sup (hs : 0 ≤ s) : (A.tripod k).x (s + c) ≤ (A.tripod j).deg (s + c) ⊓ (A.tripod j).x s ⊔ A.diag j k c :=
  le_trans (by simpa [(A.tripod j).flag_x.top] using le_total_of_eq (A.tripod j).x (A.tripod k).x (zero_add (s + c)))
    ((A.isGraph h).total_le_piece_sup hs c)

theorem window_le (hs : 0 ≤ s) : window A k ε s ≤ (A.tripod j).deg (s + 2 * ε) ⊓ (A.tripod j).x s ⊔ A.diag j k (2 * ε) := by
  unfold window; split_ifs with z
  · simp [z, (A.tripod j).flag_x.top, ((A.isGraph h).isCompl _).sup_eq_top]
  · exact inf_le_of_right_le (x_le_piece_sup h hs)

theorem smooth_iSup {ι : Sort*} (Z : ι → L) (hZ : ∀ n, Lies {(r, j)}ᶜ (Z n) := by legs) :
    smooth A j k ε (⨆ n, Z n) ≤ ⨆ n, smooth A j k ε (Z n) := by
  have f : Lies {(r, j)}ᶜ (⨆ n, smooth A j k ε (Z n)) := lies_iSup fun _ => free_smooth
  have p n := (smooth_le_iff f).1 (le_iSup (fun n => smooth A j k ε (Z n)) n)
  have q n := lies_swap A j k {(r, j), (r, k)}ᶜ (Z n)
  generalize ⨆ n, smooth A j k ε (Z n) = W at *
  refine (smooth_le_iff f).2 fun s hs => ?_
  refine le_trans ?_ ((proj_of_le ((A.isGraph h).disjoint (s := s) (t := s + 2 * ε) (c := 2 * ε) (by simp))
    (inf_le_right (a := W))).trans_le inf_le_left)
  refine inf_le_inf_right _ (sup_le ?_ le_sup_right)
  rw [OrderIso.map_iSup, Exact.iSup_inf _ q]
  exact iSup_le fun n => (le_sup_left.trans (proj_sup_ker' (inf_le_of_right_le (window_le h hs))).ge).trans
    (sup_le_sup_right (le_inf (p n s hs) proj_le) _)

theorem smooth_sup (hY : Lies {(r, j)}ᶜ Y := by legs) (hZ : Lies {(r, j)}ᶜ Z := by legs) :
    smooth A j k ε (Y ⊔ Z) ≤ smooth A j k ε Y ⊔ smooth A j k ε Z := by
  simpa [iSup_bool_eq] using smooth_iSup (A := A) (ε := ε) h (fun b => cond b Y Z) (by simp [hY, hZ])

theorem smooth_le_of_le (l : Z ≤ V) (hV : Lies {(r, j), (r, k)}ᶜ V := by legs) : smooth A j k ε Z ≤ V :=
  (smooth_le_iff).2 fun s _ => Exact.proj_le {(r, j), (r, k)} ((A.isGraph h).disjoint (by simp))
    (inf_le_of_left_le (((A.swap j k).map.monotone l).trans (A.swap_fixed j k V).le))

theorem smooth_inf (hZ : Lies {(r, k)} Z := by legs) (hV : Lies {(r, j), (r, k)}ᶜ V := by legs) :
    smooth A j k ε (Z ⊓ V) = smooth A j k ε Z ⊓ V := by
  have := lies_swap_one A j hZ
  rw [smooth, smooth, iSup_subtype', iSup_subtype', Exact.iSup_inf {(r, j), (r, k)}]
  refine iSup_congr fun s => ?_
  rw [OrderIso.map_inf, A.swap_fixed j k V, inf_right_comm,
    Exact.proj_inf {(r, j), (r, k)} ((A.isGraph h).disjoint (by simp)), span_inf {(r, j), (r, k)}ᶜ]

theorem smooth_deg (l : Z ≤ (A.tripod k).deg w) : smooth A j k ε Z ≤ (A.tripod k).deg (w + 5 * ε) := by
  refine (smooth_mono l).trans ((smooth_le_iff).2 fun s _ => ?_)
  rw [A.swap_deg, Equiv.swap_apply_right]
  exact le_deg_of_total _ _ (A.isGraph h).ne (proj_le.trans inf_le_right) ((A.isGraph h).piece_total_deg (by simp)
    ((inf_le_inf_left _ inf_le_left).trans (le_total_of_eq _ _ rfl))) (by linarith)

theorem piece_inf_le {a : A.Point} (ne : a ≠ 0) (hε : 0 < c) (hs : 0 ≤ s) :
    (A.tripod j).deg (s + c) ⊓ (A.tripod j).x s ⊓ (a.step k v ⊔ A.diag j k c) ≤ a.step k v := by
  obtain hv | hv := le_total v 0
  · simp [(a.flag k).top hv]
  have e (X : L) (hX : Lies {(r, j)} X) : excess {(r, j), (r, k)} X (a.step k v) = rank {(r, j)} X * .ofReal (A.unit * v) := by
    rw [← a.corank k hv, ← excess_mul {(r, j)} {(r, k)} (U := {(r, j), (r, k)}), inf_top_eq, bot_sup_eq]
  have top : (A.tripod j).deg c ≤ (A.tripod j).deg (s + c) ⊓ (A.tripod j).x s ⊔ (a.step k v ⊔ A.diag j k c) := by
    have p : (A.tripod k).deg (s + c + v) ⊓ (A.tripod k).x (s + c) ⊔ a.step k v = ⊤ :=
      (((A.about 0 a ne.symm).tripod k).isCompl_piece (by positivity) v).sup_eq_top
    have q := x_le_piece_sup (A := A) (c := c) h hs
    order
  have p := excess_split {(r, j), (r, k)} ((A.tripod j).deg c) (le_sup_left : a.step k v ≤ _ ⊔ A.diag j k c)
  have q := excess_split {(r, j), (r, k)} ((A.tripod j).deg (s + c) ⊓ (A.tripod j).x s) (le_sup_left : a.step k v ≤ _ ⊔ A.diag j k c)
  have z : (A.tripod j).deg c ⊓ (a.step k v ⊔ A.diag j k c) ≤ a.step k v := (inf_comm ..).trans_le (rem_le_step h a le_sup_right)
  rw [excess_of_le _ z, add_zero, e _ (by legs), Graded.rank_deg] at p
  rw [e _ (by legs), Graded.rank_piece _ _ hs, add_sub_cancel_left] at q
  refine (excess_eq_zero {(r, j), (r, k)}).1 (nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_left (by finiteness)
    ((add_le_add (p.trans_le (excess_le_of_le_sup _ top)) le_rfl).trans (q.ge.trans (add_zero _).ge))))

theorem smooth_step (hε : 0 < ε) (a : A.Point) (l : Z ≤ a.step k c) : smooth A j k ε Z ≤ a.step k (c - 2 * ε) := by
  refine (smooth_mono l).trans ((smooth_le_iff).2 fun s hs => ?_)
  rw [A.swap_step, Equiv.swap_apply_right]
  obtain rfl | ne := eq_or_ne a 0
  · have : window A k ε s ≤ (A.tripod k).x s := inf_le_of_right_le ((A.tripod k).flag_x.anti (by split_ifs <;> linarith))
    exact le_x_of_total _ (A.tripod k).toGraded (A.isGraph h).ne (proj_le.trans inf_le_left) ((A.isGraph h).piece_total_x (by simp)
      ((inf_le_inf_left _ this).trans (le_total_of_eq (A.tripod j).x _ rfl))) (by linarith)
  · refine le_trans (le_inf proj_le (proj_le_sup.trans (sup_le ?_ le_sup_right))) (piece_inf_le h ne (by positivity) hs)
    exact (le_proj_sup ((A.isGraph h).isCompl _)).trans (sup_le_sup_right (rem_le_step h a (by simp)) _)

theorem climb (hε : 0 < ε) (hs : 0 ≤ s) (lo : s + 2 * ε ≤ u) (hi : u ≤ s + 4 * ε) (hZ : Lies {(r, k)} Z)
    (ne : ¬Z ⊓ (A.tripod k).deg (s + 2 * ε) ≤ (A.tripod k).deg (s + ε)) (hW : Lies {(r, k)} W) (l : smooth A j k ε Z ≤ W)
    (m : (A.tripod k).deg u ≤ W) : (A.tripod k).deg (u + ε) ≤ W := by
  have g := A.isGraph h
  replace l := (smooth_le_iff).1 l s hs
  replace hZ := lies_swap_one A j hZ
  rw [← (A.swap j k).map.le_iff_le, OrderIso.map_inf, A.swap_deg, A.swap_deg, Equiv.swap_apply_right] at ne
  generalize (A.swap j k).map Z = Z at *
  rw [← (A.tripod k).deg_sup_piece (s := u) (by linarith)]
  refine sup_le m (((Exact.inf_le_sup_iff {(r, j)}).1 ?_).resolve_left ne)
  have p : (A.tripod j).deg (s + 2 * ε) ⊓ (A.tripod k).deg (u + ε) ≤
      total (A.tripod j).deg (A.tripod k).deg (s + (u + ε)) ⊔ (A.tripod j).deg (s + 2 * ε) ⊓ (A.tripod j).x s := by
    nth_rw 1 [← (A.tripod j).deg_sup_piece (s := s) (by linarith)]
    rw [Exact.sup_inf {(r, j)}]; exact sup_le_sup (le_total_of_eq _ _ rfl) inf_le_left
  have J : (A.tripod k).deg (u + ε) ⊓ (A.tripod k).x u ≤ window A k ε s :=
    inf_le_inf ((A.tripod k).mono (by linarith)) ((A.tripod k).flag_x.anti (by split_ifs <;> linarith))
  have R := (total_deg_le_sup _ _ g.ne (show s + (u + ε) ≤ s + ε + u by linarith)).trans (sup_le_sup_left m ((A.tripod j).deg _))
  refine le_of_mem fun x hx => ?_
  obtain ⟨⟨xZ, xd⟩, xJ⟩ := (mem_inf.1 hx).imp_left mem_inf.1
  obtain ⟨y, yR, yI⟩ := mem_sup_iff_sub.1 (mem_of_le p (mem_inf.2 ⟨xd, (mem_inf.1 xJ).1⟩))
  obtain ⟨z, zI, zD⟩ := mem_sup_iff_sub.1 (mem_of_le (J.trans (window_le h hs)) xJ)
  have zW := mem_of_le l (mem_proj'.2 ⟨zI, x, mem_inf.2 ⟨xZ, mem_of_le J xJ⟩, zD⟩)
  have e := mem_of_le (g.piece_total_deg (c := 2 * ε) (by simp) le_rfl) (mem_proj'.2 ⟨sub_mem zI yI, y, yR, by convert zD using 1; abel⟩)
  convert add_mem (mem_of_le R (sub_mem yR e)) (mem_sup_right zW) using 1; abel

theorem deg_le_smooth (hε : 0 < ε) (low : Z ⊓ (A.tripod k).deg (2 * ε) ≠ ⊥)
    (gaps : ∀ u, 5 * ε ≤ u → u ≤ t → ¬Z ⊓ (A.tripod k).deg u ≤ (A.tripod k).deg (u - 3 * ε)) (hZ : Lies {(r, k)} Z := by legs) :
    (A.tripod k).deg t ≤ smooth A j k ε Z := by
  have hW : Lies {(r, k)} (smooth A j k ε Z) := by legs
  by_contra no
  have lt {u} (l : (A.tripod k).deg u ≤ smooth A j k ε Z) : u < t := not_le.1 fun m => no (((A.tripod k).mono m).trans l)
  suffices ∀ n : ℕ, (A.tripod k).deg (5 * ε + n • ε) ≤ smooth A j k ε Z by
    obtain ⟨n, hn⟩ := Archimedean.arch t hε
    linarith [lt (this n)]
  intro n
  induction n with
  | zero =>
    have l := (smooth_le_iff (free_smooth (A := A) (j := j) (k := k) (ε := ε) (Z := Z))).1 le_rfl 0 le_rfl
    have := lies_swap_one A j hZ
    refine Exact.le_of_inf_le {(r, k)} (V := (A.swap j k).map Z ⊓ (A.tripod j).deg (2 * ε)) (le_trans ?_ l)
      (by simpa only [OrderIso.map_inf, OrderIso.map_bot, swap_deg] using (A.swap j k).map.injective.ne low)
    simp only [window, proj, ite_true, zero_add, zero_smul, add_zero, (A.tripod _).flag_x.top le_rfl]; order
  | succ n ih =>
    have five : 5 * ε ≤ 5 * ε + n • ε := le_add_of_nonneg_right (by positivity)
    rw [succ_nsmul, ← add_assoc]
    generalize 5 * ε + n • ε = u at *
    by_contra no
    have p (s) (a : u - 2 * ε ≤ s) (b : s ≤ u) : Z ⊓ (A.tripod k).deg s ≤ Z ⊓ (A.tripod k).deg (s - ε) :=
      le_inf inf_le_left (by_contra fun ne => no (climb h hε (s := s - 2 * ε) (by linarith) (by linarith) (by linarith) hZ
        (by rwa [sub_add_cancel, show s - 2 * ε + ε = s - ε by ring]) hW le_rfl ih))
    exact gaps u five (lt ih).le ((p _ (by linarith) le_rfl).trans ((p _ (by linarith) (by linarith)).trans
      ((p _ (by linarith) (by linarith)).trans (inf_le_of_right_le ((A.tripod k).mono (by linarith))))))

theorem res_eq_top [A.Closed] (hc : 0 < c) (hU : Lies {(r, j)} U) (hw : U ≤ (A.tripod j).deg w)
    (fin : ∀ b : A.Point, ¬U ≤ b.step j c) : res A j k c U = ⊤ := by
  obtain ⟨m, mj, mk⟩ := exists_third j k
  by_contra ne
  have ideal (d) (_ : 0 < d) : A.rem m k d (res A j k c U) ≤ res A j k c U := by
    unfold res Line.rem
    rw [← span_proj ((A.isGraph mk).isCompl d), (A.isGraph mj).rem_comm (A.isGraph mk) (A.isGraph h)]
    gcongr; exact Exact.proj_le {(r, m), (r, k)} ((A.isGraph mk).isCompl d).disjoint le_rfl
  have l := (A.swap m j).map.monotone (show A.rem j k c U ≤ res A j k c U from le_span ..)
  rw [A.swap_fixed m j (res ..), Line.rem, Relabel.map_proj, A.swap_deg, A.swap_diag _ _ h, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne mk.symm h.symm] at l
  obtain ⟨z, hz⟩ := Line.Closed.exists_point (w := w) mk (by legs) ne ideal (lies_swap_one A m hU)
    (((A.swap m j).map.monotone hw).trans (swap_deg ..).le) hc l
  exact fin z ((A.swap m j).map.le_iff_le.1 (hz.trans (by simp)))

theorem exists_generates [A.Closed] (hε : 0 < ε) (hU : Lies {(r, j)} U) (hw : U ≤ (A.tripod j).deg w)
    (fin : ∀ b : A.Point, ¬U ≤ b.step j ε) (inf : ¬U ≤ (A.tripod j).deg (w - ε)) :
    ∃ w₀ > 0, ∀ t ≥ w₀, (A.tripod k).deg (t + w) ≤ smooth A j k ε (res A j k (2 * ε) (U ⊓ (A.tripod k).deg t)) := by
  have mono : Monotone fun t => res A j k (2 * ε) (U ⊓ (A.tripod k).deg t) := fun _ _ l => res_mono (inf_le_inf_left _ ((A.tripod k).mono l))
  have top : ⨆ t, res A j k (2 * ε) (U ⊓ (A.tripod k).deg t) = ⊤ := by
    rw [← res_iSup h, ← inf_iSup_directed _ (A.tripod k).mono.directed_le, (A.tripod k).union, inf_top_eq]
    exact res_eq_top h (by positivity) hU hw fun b l => fin b (l.trans ((b.flag j).anti (by linarith)))
  have pos := (A.tripod k).unit_pos
  obtain ⟨w₀, lt⟩ := exists_excess_lt {(r, k)} (X := (A.tripod k).deg (max w (2 * ε))) mono.directed_le (le_top.trans top.ge)
    (ε := .ofReal ((A.tripod k).unit * (2 * ε))) (by positivity)
  refine ⟨max w₀ 1, by positivity, fun t ht => ?_⟩
  have low (u) (a : 2 * ε ≤ u) (b : u ≤ max w (2 * ε)) :
      ¬res A j k (2 * ε) (U ⊓ (A.tripod k).deg t) ⊓ (A.tripod k).deg u ≤ (A.tripod k).deg (u - 2 * ε) := fun l => by
    have d : Disjoint ((A.tripod k).deg u ⊓ (A.tripod k).x (u - 2 * ε)) (res A j k (2 * ε) (U ⊓ (A.tripod k).deg t)) := by
      have := ((A.tripod k).isCompl (u - 2 * ε)).disjoint.le_bot
      rw [disjoint_iff_inf_le]; order
    have e := excess_of_disjoint {(r, k)} d
    rw [Graded.rank_piece _ _ (by linarith), _root_.sub_sub_cancel] at e
    exact lt.not_ge (e.ge.trans (excess_mono _ (inf_le_of_left_le ((A.tripod k).mono b)) (mono (le_of_max_le_left ht))))
  refine deg_le_smooth h hε (fun z => low _ le_rfl (le_max_right ..) (z.trans_le bot_le)) fun u a b l => ?_
  obtain c | c := le_or_gt u w
  · exact low u (by linarith) (le_max_of_le_left c) (l.trans ((A.tripod k).mono (by linarith)))
  · refine inf (le_deg_of_res h (c := 2 * ε) (by positivity) (sub_pos.2 c) hw ?_)
    exact (le_inf (mono (by linarith)) (((res_mono (inf_le_inf_right _ hw)).trans (res_deg h)).trans (by simp))).trans
      (l.trans ((A.tripod k).mono (by linarith)))

end GaussianFoundations.Lines.Product
