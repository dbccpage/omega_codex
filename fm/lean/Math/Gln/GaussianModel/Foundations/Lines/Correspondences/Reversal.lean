import Gln.GaussianModel.Foundations.Lines.Correspondences.Strips

namespace GaussianFoundations.Lines.Corr
open Filter
variable {Λ L : Type} [CompleteLattice L] [Legs Λ L] {i j k : Λ} {P : Set Λ} {Z Z' : L} {g : Corr L i j P}
  {T : Tripod L i} {T' : Tripod L j} {B : Tripod L k} {w t s : ℝ}

theorem reciprocal_m (h : T.HasGraph T') : Reciprocal T T' T.m T'.m := have ⟨D, d⟩ := h; ⟨T, T', D, rfl, rfl, rfl, rfl, d, d.box⟩

theorem Reciprocal.lies {u v} (h : Reciprocal T T' u v) (c) : Lies {i} (u c) ∧ Lies {j} (v c) := by
  obtain ⟨U, V, _, -, -, rfl, rfl, -⟩ := h
  exact ⟨U.lies_m c, V.lies_m c⟩

theorem Reverses.whole (h : g.Reverses T T' w) : g (T.deg w) (T'.deg w) := by
  simpa [T.flag_x.top, T'.flag_x.top] using h.piece le_rfl le_rfl

theorem Reverses.deg (h : g.Reverses T T' w) (t : ℝ) : g (T.deg w ⊓ T.deg t) (T'.deg w ⊓ T'.x (w - t)) := by
  obtain l | l := le_total t w
  · simpa [T.flag_x.top, T.mono l] using h.piece le_rfl l
  · simpa [T'.flag_x.top (sub_nonpos.2 l), T.mono l] using h.whole

theorem Reverses.x (h : g.Reverses T T' w) (s : ℝ) : g (T.deg w ⊓ T.x s) (T'.deg w ⊓ T'.deg (w - s)) := by
  obtain l | l := le_total 0 s
  · simpa [T'.flag_x.top, T'.mono (sub_le_self w l)] using h.piece l le_rfl
  · simpa [T.flag_x.top l, T'.mono ((le_sub_self_iff w).2 l)] using h.whole

theorem Reverses.piece_inf (h : g.Reverses T T' w) (hs : 0 ≤ s) (ht : t ≤ w) (z : g (T.deg w ⊓ Z) (T'.deg w ⊓ Z')) :
    g (T.deg t ⊓ T.x s ⊓ Z) (T'.deg (w - s) ⊓ T'.x (w - t) ⊓ Z') := by
  have := g.inf (h.piece hs ht) z
  rwa [← inf_assoc, ← inf_assoc, inf_eq_left.2 (inf_le_left.trans (T.mono ht)),
    inf_eq_left.2 (inf_le_left.trans (T'.mono (sub_le_self w hs)))] at this

theorem of_bounded (G : Graded L i) (G' : Graded L j) (c : ℝ) (h : ∀ t, g (G.deg t ⊓ Z) (G'.deg (t + c) ⊓ Z')) : g Z Z' := by
  have e {i} (G : Graded L i) (Z) : ⨆ t, G.deg t ⊓ Z = Z := by simp [inf_comm _ Z, ← inf_iSup_directed Z G.mono.directed_le, G.union]
  have := g.iSup h
  rwa [(add_right_surjective c).iSup_comp (G'.deg · ⊓ Z'), e, e] at this

variable (T T' B P)

theorem exists_bridge (ne : i ≠ j) (w : ℝ) : ∃ b : Bridge i j ∅ T' T, b.strips = stripsAt T.1 T'.1 w ∧ b.corr.Reverses T T' w := by
  let b : Bridge i j ∅ T' T := ⟨stripsAt T.1 T'.1 w, ne, id, id, .inr ⟨rfl, rfl⟩, eventually_stripsAt fun δ p =>
    ⟨⟨p, by legs, T'.disjoint_strip_snd T.1 ne (by simp)⟩, p, by legs, T.disjoint_strip_fst T'.1 ne (by simp)⟩⟩
  refine ⟨b, rfl, rfl, fun hs ht => b.corresponds_deg_inf_x rfl hs ht (by legs) ?_ (mul_comm ..) inf_le_right, ?_⟩
  · rw [T'.rank_piece _ (sub_nonneg.2 ht), sub_sub_sub_cancel_left]
  · rintro _ _ ⟨U, V, D, e, e', rfl, rfl, d, box⟩ c
    have := b.corresponds_deg_inf_m (w := w) V (by rw [e]) (by rw [e, e', mul_comm]) (e' ▸ inf_le_right) d
      (fun u v => by rw [add_comm, sup_comm]; exact box v u) c
    rwa [e, e'] at this

theorem exists_reversal (w : ℝ) (ne : i ≠ j := by legs) (hi : i ∉ P := by legs) (hj : j ∉ P := by legs) :
    ∃ g : Corr L i j P, g.Reverses T T' w :=
  have ⟨b, _, h⟩ := exists_bridge T T' ne w
  have ⟨g, r, lim⟩ := Bridge.exists_limit (fun _ => b) hi hj
  ⟨g, r, fun hs ht => lim (by legs) (by legs) (.of_forall fun _ => h.piece hs ht), fun u c =>
    lim ((T.finRank_deg w).inf_left (u.lies c).1) ((T'.finRank_deg w).inf_left (u.lies c).2) (.of_forall fun _ => h.flag u c)⟩

theorem exists_scaling (G : Graded L i) (B' : Tripod L k) (e : B'.toGraded = B.toGraded) (ne : i ≠ k := by legs)
    (hi : i ∉ P := by legs) (hk : k ∉ P := by legs) : ∃ g : Corr L i i P, ∀ {U U' : Tripod L i} {D : ℝ → L},
      U.toGraded = G → U'.toGraded = G → U.IsGraph B D → Box D U'.m B'.m → g.IsIso U U' := by
  let b (w) : Bridge i i ∅ B B' := ⟨stripsAt G B.1 w, ne, id, id, .inl ⟨rfl, rfl⟩, eventually_stripsAt fun δ p =>
    ⟨⟨p, by legs, B.disjoint_strip_snd G ne (by simp)⟩, p, by legs, e ▸ B'.disjoint_strip_snd G ne (by simp)⟩⟩
  obtain ⟨g, -, lim⟩ := Bridge.exists_limit b hi hk
  have piece {w t} (s) (ht : t ≤ w) : (b w).corr (G.deg t ⊓ G.x s) (G.deg t ⊓ G.x s) := by
    wlog hs : 0 ≤ s generalizing s
    · simpa only [G.flag_x.top, le_refl, le_of_not_ge hs] using this 0 le_rfl
    exact (b w).corresponds_deg_inf_x rfl hs ht (by legs) (G.rank_piece t hs) (by rw [e]) inf_le_left
  have part (t s) : g (G.deg t ⊓ G.x s) (G.deg t ⊓ G.x s) := lim (by legs) (by legs) ((eventually_ge_atTop t).mono fun _ => piece s)
  refine ⟨g, ?_⟩
  rintro U U' D rfl e' d box
  refine ⟨fun t => by simpa [e', U.flag_x.top] using part t 0, fun s => of_bounded U.1 U.1 0 fun t => by simpa [e'] using part t s,
    fun c => of_bounded U.1 U.1 0 fun t => lim (by legs) (by legs) ((eventually_ge_atTop t).mono fun w l => ?_)⟩
  simpa [e', U.flag_x.top, ← inf_assoc, U.mono l] using
    (b w).corr.inf (piece 0 l) ((b w).corresponds_deg_inf_m U' rfl (by rw [e, e']) (e' ▸ inf_le_left) d box c)

theorem exists_shift (h : T'.HasGraph B) {c : ℝ} (hc : 0 ≤ c) (ne : i ≠ j := by legs) (ne' : i ≠ k := by legs)
    (hi : i ∉ P := by legs) (hj : j ∉ P := by legs) : ∃ g : Corr L i j P, g.Shifts T T' B c := by
  choose b e rev using exists_bridge T B ne'
  choose f rev' using fun w => exists_reversal {i} T' B (w + c) h.choose_spec.ne ne.symm ne'.symm
  have le (w) : B.deg w ≤ B.deg (w + c) := B.mono (by linarith)
  have dom (w) : ∀ᶠ p : L × ℝ in (b w).strips, p.1 ≤ B.deg (w + c) ∧ (f w).symm p.1 ((f w).symm.image p.1) := by
    refine e w ▸ eventually_stripsAt fun δ _ => ?_
    have l := (B.total_deg_le T.1 w).trans (inf_le_left.trans (le w))
    have : T.strip B.1 (w - δ) w = total (B.deg (w + c) ⊓ B.deg ·) T.deg w ⊓ total (B.deg (w + c) ⊓ B.x ·) T.x (w - δ) := by
      rw [← inf_total_eq {k} B.flag_x.anti T.flag_x.anti _, Graded.strip, total_comm T.deg, total_comm T.x, ← inf_eq_left.2 l, inf_assoc]
      exact congrArg (· ⊓ _) (iSup_congr fun s => by rw [inf_assoc, inf_eq_right.2 (iSup_le_iff.1 l s)])
    have z := (f w).symm.inf ((f w).symm.iSup fun s => (f w).rel_inf_of_lies (X' := B.deg (w + c) ⊓ B.deg s)
      (by simpa using (rev' w).x (w + c - s)) (T.lies_deg (w - s)) (X := T'.deg (w + c) ⊓ T'.x (w + c - s)))
      ((f w).symm.iSup fun s => (f w).rel_inf_of_lies (X' := B.deg (w + c) ⊓ B.x s)
      (by simpa using (rev' w).deg (w + c - s)) (T.lies_x (w - δ - s)) (X := T'.deg (w + c) ⊓ T'.deg (w + c - s)))
    refine ⟨inf_le_left.trans (total_comm B.deg T.deg ▸ l), ?_⟩
    simpa only [this, total, image_eq _ z] using z
  choose b' comp using fun w => (b w).exists_comp (f w).symm (by rw [symm_ratio, (rev' w).ratio, inv_div]) (B.finRank_deg (w + c))
    ((rev' w).flag (reciprocal_m h)) (dom w)
  obtain ⟨g, r, lim⟩ := Bridge.exists_limit b' hi hj
  have key {Z Y Z'} (z : Lies {i} Z) (z' : Lies {j} Z') (y : ∀ w, (b w).corr (T.deg w ⊓ Z) (B.deg w ⊓ Y))
      (y' : ∀ w, f w (T'.deg (w + c) ⊓ Z') (B.deg (w + c) ⊓ Y)) {s} (hs : 0 ≤ s) (t) :
      g (T.deg t ⊓ T.x s ⊓ Z) (T'.deg (t + c) ⊓ T'.x (s + c) ⊓ Z') := by
    have x := ((T.finRank_deg t).inf_left (T.lies_x s)).inf_left z
    have x' := ((T'.finRank_deg (t + c)).inf_left (T'.lies_x (s + c))).inf_left z'
    refine lim x x' ((eventually_ge_atTop t).mono fun w l => comp w x x' ?_ ((rev w).piece_inf hs l (y w)) ?_)
    · exact inf_le_left.trans (inf_le_left.trans (B.mono (by linarith)))
    · simpa using (rev' w).piece_inf (t := t + c) (add_nonneg hs hc) (by linarith) (y' w)
  have piece := @key ⊤ ⊤ ⊤ lies_top lies_top (fun w => by simpa using (rev w).whole) fun w => by simpa using (rev' w).whole
  refine ⟨g, r, fun t => by simpa [T.flag_x.top] using piece le_rfl t,
    fun hs => of_bounded T.1 T'.1 c fun t => by simpa using piece hs t, fun u u' s => of_bounded T.1 T'.1 c fun t => ?_⟩
  simpa [T.flag_x.top, inf_assoc] using key (u.lies s).1 (u'.lies s).1 (fun w => (rev w).flag u s) (fun w => (rev' w).flag u' s) le_rfl t

variable {T T' B}

theorem exists_iso (h : T.HasGraph B) (h' : T'.HasGraph B) (ne : i ≠ j := by legs) (hi : i ∉ P := by legs)
    (hj : j ∉ P := by legs) : ∃ g : Corr L i j P, g.IsIso T T' := by
  obtain ⟨g, s⟩ := exists_shift P T T' B h' le_rfl ne h.choose_spec.ne hi hj
  refine ⟨g, fun t => by simpa [T'.flag_x.top] using s.deg t, fun c => ?_,
    fun c => by simpa [T'.flag_x.top] using s.flag (reciprocal_m h) (reciprocal_m h') c⟩
  obtain l | l := le_total 0 c
  · simpa using s.x l
  · simpa [T.flag_x.top, T'.flag_x.top, l] using s.x le_rfl

end GaussianFoundations.Lines.Corr
