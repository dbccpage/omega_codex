import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.FaultsAlongMaps
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.DefinableFunctional

noncomputable section

namespace FormsAsCovers.Summit.Products.Steps

open Grand.Limit Filter Topology Products.Lat Products.Lat.Stage Finset

variable {P ι κ : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {g e w : Point}
  {I J : W.Part} {A N : W.Sub} {η : ℝ} {u : W.Endo e}

theorem gap_map_le (h : I.IsTame g) (k : J.IsTame g) (p : g.Pos) (u : W.Endo e) : gap (g + e) (u.map I) (u.map J) ≤ gap g I J :=
  add_le_add (h.excess_endo_map_le_of_isTame k p u) (k.excess_endo_map_le_of_isTame h p u)

theorem excess_comap_le_of_isTame (h : I.IsTame (g + e)) (k : J.IsTame (g + e)) (p : g.Pos) (u : W.Endo e) : exc g (u.comap I) (u.comap J) ≤ exc (g + e) I J :=
  (Part.IsTame.excess_map_eq_comap_of_isTame (frequently_image _ (h.mono fun _ h => h.pull u p)) k p u).ge.trans (excess_mono₂ (u.gc.l_u_le I) le_rfl _)

theorem gap_comap_le (h : I.IsTame (g + e)) (k : J.IsTame (g + e)) (p : g.Pos) (u : W.Endo e) : gap g (u.comap I) (u.comap J) ≤ gap (g + e) I J :=
  add_le_add (excess_comap_le_of_isTame h k p u) (excess_comap_le_of_isTame k h p u)

theorem gap_congr {I' J'} (h : gap g I I' = 0) (k : gap g J J' = 0) : gap g I J = gap g I' J' := congrArg₂ (· + ·) (excess_congr_of_gap_eq_zero h k) (excess_congr_of_gap_eq_zero k h)

theorem gap_slow (h : W.plain.Def g I) (k : W.plain.Def g J) (s) : gap (g + Dir.slow.by s) I J = (1 + s / g .slow) * gap g I J := by
  rw [gap, h.excess_add_slow_of_definable k, k.excess_add_slow_of_definable h, ← mul_add, gap]

theorem ratio_le {s : ℚ≥0} {x : ℝ} (l : s ≤ g .slow) (p : 0 ≤ x) : (1 + s / g .slow) * x ≤ 2 * x := by
  gcongr; linarith [div_le_one_of_le₀ (NNRat.cast_le (K := ℝ) |>.2 l) (by positivity)]

structure IsLinear (g : Point) (N : W.Sub) : Prop where
  pos : g.Pos
  tame (t : Point) : N.IsTame (g + t)
  near (t : Point) : ∃ I, W.plain.Def (g + t) I ∧ ∀ s, gap (g + t + Dir.slow.by s) ↓N I = 0

theorem isLinear (h : W.plain.Formula g N) : IsLinear g N := ⟨h.isDef.has.pos, fun t => (h.add t).isTame, fun t => ⟨_, (h.add t).isDef, by simp⟩⟩

namespace IsLinear

theorem top (p : g.Pos) : IsLinear g (⊤ : W.Sub) := isLinear (.top p)

theorem bot (p : g.Pos) : IsLinear g (⊥ : W.Sub) := isLinear (.base (𝒟 := W.plain) p)

theorem add (h : IsLinear g N) (e) : IsLinear (g + e) N := ⟨h.pos.add e, fun t => add_assoc g e t ▸ h.tame _, fun t => add_assoc g e t ▸ h.near _⟩

theorem cast (h : IsLinear g N) (k : g = e := by abel) : IsLinear e N := k ▸ h

theorem part (h : IsLinear g N) : Part.IsTame ↓N g := frequently_principal (by simpa using h.tame 0)

theorem jump (h : IsLinear g N) (t) : jump (g + t) N = 0 := (h.tame t).jump

theorem sup (h : IsLinear g N) (k : IsLinear g A) : IsLinear g (N ⊔ A) := ⟨h.pos, fun t => (h.tame t).sup (k.tame t) (h.pos.add t), fun t => by
  obtain ⟨I, a, p⟩ := h.near t
  obtain ⟨J, b, q⟩ := k.near t
  exact ⟨_, a.sup b, fun s => le_antisymm (by grw [principal_sup, gap_sup, p, q, add_zero]) (gap_nonneg ..)⟩⟩

theorem inf (h : IsLinear g N) (k : IsLinear g A) : IsLinear g (N ⊓ A) := ⟨h.pos, fun t => (h.tame t).inf (k.tame t) (h.pos.add t), fun t => by
  obtain ⟨I, a, p⟩ := h.near t
  obtain ⟨J, b, q⟩ := k.near t
  simp only [gap_eq_zero, principal_inf] at p q ⊢
  exact ⟨_, a.inf b, fun s => ⟨(p s).1.inf (q s).1, (p s).2.inf (q s).2⟩⟩⟩

theorem finsetSup (p : g.Pos) (s : Finset κ) {N : κ → W.Sub} (h : ∀ j, IsLinear g (N j)) : IsLinear g (s.sup N) :=
  sup_induction (bot p) (fun _ a _ b => a.sup b) fun j _ => h j

theorem push (h : IsLinear g N) (u : W.Endo e) (z : e .slow = 0) : IsLinear (g + e) (u.push N) :=
  ⟨h.pos.add e, fun t => add_right_comm g t e ▸ (h.tame t).push u (h.pos.add t), fun t => by
    obtain ⟨I, a, p⟩ := h.near t
    rw [add_right_comm]; refine ⟨_, a.plain_map u z, fun s => le_antisymm ?_ (gap_nonneg ..)⟩
    have k := (h.add t).add (Dir.slow.by s)
    rw [add_right_comm, ← u.map_principal, ← p s]; exact gap_map_le k.part (a.add _).tame k.pos u⟩

theorem pull (h : IsLinear (g + e) N) (p : g.Pos) (u : W.Endo e) (z : e .slow = 0) : IsLinear g (u.pull N) :=
  ⟨p, fun t => (add_right_comm g e t ▸ h.tame t).pull u (p.add t), fun t => by
    obtain ⟨I, a, q⟩ := h.near t
    rw [add_right_comm] at a q; refine ⟨_, .comap (u := u) z trivial (p.add t) a, fun s => le_antisymm ?_ (gap_nonneg ..)⟩
    rw [← u.comap_principal, ← q s, add_right_comm _ e]
    exact gap_comap_le (h.add (t + Dir.slow.by s)).cast.part (add_right_comm _ e _ ▸ (a.add _).tame) ((p.add t).add _) u⟩

theorem excess_add_slow_of_isLinear (h : IsLinear g N) (k : IsLinear g A) (s) : exc (g + Dir.slow.by s) ↓N ↓A = (1 + s / g .slow) * exc g ↓N ↓A := by
  obtain ⟨I, a, p⟩ := add_zero g ▸ h.near 0
  obtain ⟨J, b, q⟩ := add_zero g ▸ k.near 0
  rw [excess_congr_of_gap_eq_zero (p s) (q s), a.excess_add_slow_of_definable b, excess_congr_of_gap_eq_zero (g := g) (I := ↓N) (I' := I) (J := ↓A) (J' := J) (by simpa using p 0) (by simpa using q 0)]

theorem gap_slow_le (h : IsLinear g N) (k : IsLinear g A) {s} (l : s ≤ g .slow) : gap (g + Dir.slow.by s) ↓N ↓A ≤ 2 * gap g ↓N ↓A := by
  rw [gap, h.excess_add_slow_of_isLinear k, k.excess_add_slow_of_isLinear h, ← mul_add]; exact ratio_le l (gap_nonneg ..)

theorem fault_slow (h : IsLinear g N) (t) : fault (W.vertex F.slowAxis t) g N ⊤ = 0 := by
  obtain ⟨I, a, p⟩ := add_zero g ▸ h.near 0
  rw [fault_top, a.fault_slow p]

theorem sits (h : IsLinear g N) {s} (l : s < g .slow) : Sits (g + Dir.slow.by s) ↓N ↓(univ.sup fun j => (W.vertex F.slowAxis s j).endo.push N) := by
  obtain ⟨I, a, p⟩ := add_zero g ▸ h.near 0
  have b : W.plain.Def (Function.update g .slow (g .slow - s)) I := .of_frequently <| a.frequently.mono fun _ k =>
    (k.move (by simp +contextual) (by simpa)).isDef
  have := b.sits_pencil s
  rw [show Function.update g .slow (g .slow - s) + Dir.slow.by s = g by ext1 i; cases i <;> simp [tsub_add_cancel_of_le l.le]] at this
  refine (gap_eq_zero.1 (p s)).1.trans (this.trans (.iSup_le fun j => ((gap_eq_zero.1 (by simpa using p 0 : gap g ↓N I = 0)).2.map _).mono le_rfl ?_))
  rw [Endo.map_principal]; exact down_mono (le_sup (f := fun j => (W.vertex F.slowAxis s j).endo.push N) (mem_univ j))

end IsLinear

theorem exists_linear (h : W.plain.Def g I) (s : Finset Point) (p : 0 < η) : ∃ N, IsLinear g N ∧ ∀ t ∈ s, gap (g + t) ↓N (span t I) ≤ η := by
  obtain ⟨g, δ, J, N, rfl, -, a, spans, le, near, tame, -⟩ := h.exists_module (Family.isFine_plain W) rfl s p
  refine ⟨N, .add ⟨a.has.pos, tame, fun t => ⟨span (Function.update t .slow 0) J, ?_, fun s => le_antisymm ?_ (gap_nonneg ..)⟩⟩ δ, fun t m => ?_⟩
  · have := (Family.Def.iSup fun z : W.Scalar (Function.update t .slow 0) => a.plain_map z.endo (by simp)).add (Dir.slow.by (t .slow))
    rwa [add_right_comm, add_assoc, t.split] at this
  · have := a.gap_slow (Function.update t .slow 0) (t .slow + s)
    rw [Dir.by, Pi.single_add, add_right_comm _ _ (Function.update t .slow 0), t.split] at this
    grw [add_assoc, gap_trans _ _ (span (t + Dir.slow.by s) J), spans (t + Dir.slow.by s), this, add_zero]
  · rw [gap, Sits.eq, zero_add]
    · exact near t m
    rw [add_assoc]; exact (gap_eq_zero.1 (spans _)).1.trans (Sits.mono (a.span_span (Family.isFine_plain W) δ t).le le_rfl (span_mono t le))

variable [NeZero d]

theorem IsLinear.irregularity_eq_sum_of_isLinear (h : IsLinear g N) (w) :
    quotientIrregularity w g N = ∑ o ∈ F.box w, ∑ j with w (F.axis j).i ≠ 0, fault (W.vertex (F.axis j) (w (F.axis j).i)) (g + o) N ⊤ := by simp [Stage.quotientIrregularity, h.jump]

theorem irregularity_top_eq_zero (p : g.Pos) : quotientIrregularity w g (⊤ : W.Sub) = 0 :=
  le_antisymm (((IsLinear.top p).irregularity_eq_sum_of_isLinear w).trans_le (sum_nonpos fun _ _ => sum_nonpos fun _ _ => (isIrregularityMeasure_koszul ..).top _)) quotientIrregularity_nonneg

end FormsAsCovers.Summit.Products.Steps
