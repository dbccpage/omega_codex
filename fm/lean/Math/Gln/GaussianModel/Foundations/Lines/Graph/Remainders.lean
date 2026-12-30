import Gln.GaussianModel.Foundations.Lines.Graph.GraphCriterion

set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianFoundations.Lines
open Filter Topology ENNReal MeasureTheory Set
variable {Λ L : Type} [CompleteLattice L] [Legs Λ L] {S U : Set Λ} {i j k : Λ} {X Y Z M : L} {u v D D' : ℝ → L} {a b c s t w δ κ q : ℝ}
  {E F : Type} [MetricSpace E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
  [MetricSpace F] [ProperSpace F] [MeasurableSpace F] [BorelSpace F]

namespace Tripod
variable {T : Tripod L i} {T' : Tripod L j} {T'' : Tripod L k}

namespace IsGraph
variable (h : IsGraph T T' D)
include h
theorem symm : IsGraph T' T D := by
  refine ⟨h.ne.symm, h.flag, pair_comm i j ▸ h.lies, fun p => ?_, fun t p => ?_, fun a b => ?_⟩
  · rw [total_comm T'.deg, total_comm T'.x]; exact h.homogeneous p
  · rw [total_comm, pair_comm, mul_comm T'.unit, h.density t p]
  · rw [add_comm, sup_comm]; exact h.box b a
theorem hom (c) : T.Hom T'.1 (D c) :=
  (le_or_gt c 0).elim (fun l => by simpa [h.flag.top l] using T.hom_plane T'.1 h.ne univ) h.homogeneous
theorem respects (c) : (T.plane T'.1 h.ne).Respects (fun p => p.1 + p.2) (D c) := (T.hom_iff _ h.ne).1 (h.hom c)
theorem le_total_m (c) : D c ≤ total T.m T'.m c := (T.flip.box_iff T'.flip.1 h.ne).1 h.box c
theorem rk_total (p : 0 ≤ c) (t) : rk {i, j} (D c ⊓ total T.deg T'.deg t) = T.unit * T'.unit * (max (t - c) 0 ^ 2 / 2) := by
  rcases p.eq_or_lt with rfl | p
  · simp [h.flag.top, T.rk_total_deg _ h.ne]
  have := mul_pos T.unit_pos T'.unit_pos
  rw [rk_of_rank (h.density t p), max_eq_left (by positivity)]
theorem le_total_x (c) : D c ≤ total T.x T'.x c := by
  rcases le_or_gt c 0 with p | p
  · simp [(T.flag_x.total T'.flag_x).top p]
  have := h.hom c c
  rw [(rank_eq_zero {i, j} (X := D c ⊓ total T.deg T'.deg c)).1 (by simp [h.density c p])] at this
  simpa using this
theorem box_x : Box D T.x T'.x := (T.box_iff _ h.ne).2 h.le_total_x
theorem rk_strip (p : 0 ≤ c) (l : c ≤ s) (m : s ≤ t) :
    rk {i, j} (D c ⊓ T.strip T'.1 s t) = T.unit * T'.unit * (((t - c) ^ 2 - (s - c) ^ 2) / 2) := by
  rw [T.rk_inf_strip _ h.ne (h.hom c) m, h.rk_total p, h.rk_total p, max_eq_left (by linarith), max_eq_left (by linarith)]
  ring
theorem disjoint (l : t - s ≤ c) : Disjoint (T.deg t ⊓ T.x s) (D c) :=
  T.disjoint_of_hom T' h.ne (h.hom c) (fun δ _ => by simpa using h.box (c - δ) δ) l
theorem isCompl (c) : IsCompl (T.deg c) (D c) := by
  refine ⟨by simpa [T.flag_x.top] using h.disjoint (sub_zero c).le, codisjoint_iff_le_sup.2 (T.le_of_inf_total T'.1 fun t => ?_)⟩
  rcases le_total c 0 with p | p
  · simp [h.flag.top p]
  have := T.finRank_total T'.1 t h.ne
  rw [top_inf_eq, ← realExcess_eq_zero {i, j}, T.excess_total T' h.ne (h.hom c) (h.le_total_m c) p (h.lies c), h.rk_total p, sub_self]
theorem total_le_piece_sup (p : 0 ≤ s) (c) : total T.x T'.x (s + c) ≤ T.deg (s + c) ⊓ T.x s ⊔ D c := by
  rcases le_total c 0 with q | q
  · simp [h.flag.top q]
  refine T.le_of_inf_total T'.1 fun t => (inf_le_inf_left _ (monotone_total _ T'.mono (le_max_left t (s + c)))).trans ?_
  have l := le_max_right t (s + c)
  generalize max t (s + c) = t at l
  have := T.finRank_total T'.1 t h.ne
  refine (inf_comm _ _).trans_le ((eq_of_rk_le {i, j} (X := T.deg (s + c) ⊓ T.x s ⊓ T.strip T'.1 (s + c) t ⊔ D c ⊓ T.strip T'.1 (s + c) t)
    (sup_le inf_le_right inf_le_right) ?_).ge.trans (sup_le_sup inf_le_left inf_le_left))
  rw [rk_sup_of_disjoint {i, j} (((h.disjoint (add_sub_cancel_left s c).le).inf_left (T.strip T'.1 (s + c) t)).inf_right (T.strip T'.1 (s + c) t)),
    T.rk_strip _ h.ne (by positivity) l, T.rk_piece_strip _ h.ne p (by linarith) le_rfl l, h.rk_strip q (by linarith) l]
  linarith
theorem proj_le_plane (a : T.Hom T'.1 X) (d : Disjoint X (D c)) {I : Set ℝ} (l : Y ≤ T.plane T'.1 h.ne {p | p.1 + p.2 ∈ I})
    (hI : MeasurableSet I := by borel) : proj X (D c) Y ≤ T.plane T'.1 h.ne {p | p.1 + p.2 ∈ I} :=
  ((T.hom_iff _ h.ne).1 a hI).proj_le_part (h.respects c hI) d l
theorem piece_total_deg (m : b - a ≤ c) (l : Y ≤ total T.deg T'.deg t) : proj (T.deg b ⊓ T.x a) (D c) Y ≤ total T.deg T'.deg t := by
  rw [← T.plane_total_deg _ h.ne] at l ⊢
  exact h.proj_le_plane (T.hom_inf _ h.ne (T.hom_deg _ h.ne b) (T.hom_x _ h.ne a)) (h.disjoint m) (I := Iio t) l
theorem piece_total_x (m : b - a ≤ c) (l : Y ≤ total T.x T'.x t) : proj (T.deg b ⊓ T.x a) (D c) Y ≤ total T.x T'.x t := by
  rw [← T.plane_total_x _ h.ne] at l ⊢
  exact h.proj_le_plane (T.hom_inf _ h.ne (T.hom_deg _ h.ne b) (T.hom_x _ h.ne a)) (h.disjoint m) (I := Ici t) l
theorem rem_total_deg (c) (l : Y ≤ total T.deg T'.deg t) : proj (T.deg c) (D c) Y ≤ total T.deg T'.deg t := by
  simpa [T.flag_x.top] using h.piece_total_deg (sub_zero c).le l
theorem rem_total_x (c) (l : Y ≤ total T.x T'.x t) : proj (T.deg c) (D c) Y ≤ total T.x T'.x t := by
  simpa [T.flag_x.top] using h.piece_total_x (sub_zero c).le l
theorem x_le (c b) : T'.x b ≤ T.deg c ⊓ T'.x b ⊔ total T.x T'.x (c + b) := by
  have := h.ne
  grw [← le_total_of_eq T.x T'.x rfl, ← Exact.sup_inf {i}, (T.isCompl c).sup_eq_top, top_inf_eq]
theorem rem_x (c b) : proj (T.deg c) (D c) (T.x (c + b) ⊔ T'.x b) ≤ T'.x b := by
  have := h.ne
  have l : T.x (c + b) ≤ total T.x T'.x (c + b) := by simpa [T'.flag_x.top] using le_total_of_eq T.x T'.x (add_zero (c + b))
  refine (proj_mono (sup_le (le_sup_of_le_right l) (h.x_le c b))).trans ?_
  rw [proj_sup (h.isCompl c), proj_of_le (h.isCompl c).1 inf_le_left]
  refine sup_le inf_le_right ((le_inf proj_le ((h.rem_total_x c le_rfl).trans (total_le_sup T.flag_x.anti T'.flag_x.anti le_rfl))).trans ?_)
  rw [Exact.inf_mixed {i}, (T.isCompl c).inf_eq_bot]
  simp
theorem inf_x_le (c b) : D c ⊓ T'.x b ≤ total T.x T'.x (c + b) := by
  have l := (h.x_le c b).trans ((sup_le_sup_right inf_le_left _).trans_eq (sup_comm _ _))
  rw [← T.plane_total_x _ h.ne] at l ⊢
  exact (h.respects c measurableSet_Ici).le_part ((T.hom_iff _ h.ne).1 (T.hom_deg _ h.ne c) measurableSet_Ici) (h.isCompl c).1.symm
    inf_le_left (inf_le_of_right_le l)
theorem span_rem_le (H : Grading L U F) (d : Disjoint {i, j} U) (d' : Disjoint {j} U) {V : Set ((ℝ × ℝ) × F)} {W : Set (ℝ × F)}
    (o : IsClosed W) (m : ∀ p ∈ V, ∀ e ∈ Icc 0 c, (p.1.1 + p.1.2 - e, p.2) ∈ W) (l : Y ≤ (T.plane T'.1 h.ne).prod H d V) :
    span {i} ⊥ (proj (T.deg c) (D c) Y) ≤ T'.grading.prod H d' W := by
  have a : ((T.plane T'.1 h.ne).prod H d).Maps Prod.fst _ := Grading.maps_fst
  have b : ((T.plane T'.1 h.ne).prod H d).Maps Prod.snd _ := Grading.maps_snd
  have n : IsClosed (⋂ e ∈ Icc 0 c, (fun p : ℝ × F => (p.1 - e, p.2)) ⁻¹' W) := isClosed_biInter fun _ _ => o.preimage (by fun_prop)
  have := h.ne
  have : i ∉ U ∧ j ∉ U := by simpa using d
  have k := (T.respects_of_hom _ h.ne (T.hom_deg _ h.ne c) a b (by legs) n.measurableSet).proj_le_part
    (T.respects_of_hom _ h.ne (h.hom c) a b (by legs) n.measurableSet) (h.isCompl c).1 (l.trans (Grading.mono _ fun p k => mem_iInter₂.2 (m p k)))
  refine span_le (le_sup_of_le_left ((le_inf k proj_le).trans ?_))
  rw [show T.deg c = T.grading (Icc 0 c) by simp [T.flag_x.top], (a.trans (T.plane_fst _ h.ne)).eq _, ← Grading.inter _ _ _,
    ((a.trans (T.plane_snd _ h.ne)).prod b d').eq W]
  exact Grading.mono _ fun p k => by simpa using mem_iInter₂.1 k.1 _ k.2
theorem eq_graph : D = T.graph T' := funext fun c => by
  have l := T.le_graph T' h.ne (h.hom c) (h.le_total_m c)
  refine l.antisymm (Graph.le_of_compl l (le_top.trans (h.isCompl c).2.top_le) ?_)
  simpa [T.flag_x.top] using T.disjoint_of_hom T' h.ne (T.hom_graph T' h.ne c) (fun δ _ => by simpa using T.box_graph T' (c - δ) δ) (sub_zero c).le
theorem le_of_hom (a : T.Hom T'.1 Y) (l : Y ≤ total T.m T'.m c) : Y ≤ D c := h.eq_graph ▸ T.le_graph T' h.ne a l
theorem unique (k : IsGraph T T' D') : D = D' := h.eq_graph.trans k.eq_graph.symm
theorem le_of_forall_lt (l : ∀ δ > 0, Y ≤ D (c - δ)) : Y ≤ D c :=
  (le_iInf₂ l).trans (h.le_of_hom ((T.hom_iff _ h.ne).2 (.iInf fun _ => .iInf fun _ => h.respects _))
    (T.flip.le_total_x T'.flip.1 h.ne fun δ p => iInf₂_le_of_le δ p (h.le_total_m _)))
theorem le_of_forall_gt (l : ∀ δ > 0, D (c + δ) ≤ Y) : D c ≤ Y := by
  rcases lt_or_ge c 0 with p | p
  · exact (le_top.trans (h.flag.top (by simp)).ge).trans (l (-c) (by linarith))
  refine T.le_of_inf_total T'.1 fun t => le_trans ?_ (iSup₂_le l)
  have := T.finRank_total T'.1 t h.ne
  refine le_of_excess_le_fun {i, j} (fun δ => T.unit * T'.unit * (max (t - c) 0 ^ 2 / 2) - T.unit * T'.unit * (max (t - (c + δ)) 0 ^ 2 / 2))
    (eventually_nhdsWithin_of_forall fun δ (q : 0 < δ) => ?_)
  rw [← h.rk_total p, ← h.rk_total (by positivity), ← realExcess_of_ge {i, j} (inf_le_inf_right (total T.deg T'.deg t) (h.flag.anti (le_add_of_nonneg_right (a := c) q.le))),
    ofReal_realExcess _ _ _]
  exact excess_mono _ le_rfl (le_iSup₂_of_le δ q inf_le_left)
theorem flip (s : Straight T T' D) : IsGraph T.flip T'.flip D := ⟨h.ne, h.flag, h.lies, s _, h.density, h.box_x⟩
theorem rescale (hq : 0 < q) : IsGraph (T.rescale q hq) (T'.rescale q hq) fun c => D (c / q) := by
  refine ⟨h.ne, h.flag.div hq, fun _ => h.lies _, fun _ t => ?_, fun {c} t p => ?_, fun a b => by simpa [_root_.add_div] using h.box (a / q) (b / q)⟩ <;>
    simp only [Tripod.rescale, total_div _ _ hq]
  · exact h.hom _ _
  rw [h.density _ (div_pos p hq), ← _root_.sub_div, ← zero_div q, max_div_div_right hq.le, zero_div]
  congr 1; ring
theorem relabel (e : Relabel Λ L) {i' j'} {T₁ : Tripod L i'} {T₁' : Tripod L j'} (hi : e.leg i = i') (hj : e.leg j = j')
    (a : ∀ t, e.map (T.deg t) = T₁.deg t ∧ e.map (T.x t) = T₁.x t ∧ e.map (T.m t) = T₁.m t)
    (b : ∀ t, e.map (T'.deg t) = T₁'.deg t ∧ e.map (T'.x t) = T₁'.x t ∧ e.map (T'.m t) = T₁'.m t) :
    IsGraph T₁ T₁' fun c => e.map (D c) := by
  have u {i i'} {T : Tripod L i} {T₁ : Tripod L i'} (hi : e.leg i = i') (a : e.map (T.deg 1) = T₁.deg 1) : T₁.unit = T.unit := by
    simpa [a, Graded.rank_deg, T.unit_pos.le, T₁.unit_pos.le] using e.rank_map (T := {i'}) (by simpa) (T.lies_deg 1)
  have s : e.leg '' {i, j} = {i', j'} := by rw [image_pair, hi, hj]
  have d t : total T₁.deg T₁'.deg t = e.map (total T.deg T'.deg t) := by simp [a, b]
  have x t : total T₁.x T₁'.x t = e.map (total T.x T'.x t) := by simp [a, b]
  refine ⟨hi ▸ hj ▸ e.leg.injective.ne h.ne, e.isFlag h.flag, fun c => e.lies (h.lies c) s.le, fun p t => ?_, fun t p => ?_, fun u v => ?_⟩
  · simpa only [d, x, e.map.map_inf, e.map.map_sup] using e.map.monotone (h.homogeneous p t)
  · rw [d, ← e.map.map_inf, e.rank_map s, h.density t p, u hi (a 1).1, u hj (b 1).1]
  · simpa only [e.map.map_sup, a, b] using e.map.monotone (h.box u v)

variable {D₁ D₂ : ℝ → L} (h₁ : IsGraph T T'' D₁) (h₂ : IsGraph T' T'' D₂)
include h₁ h₂
theorem disjoint_three (a b) : Disjoint (T.deg a ⊓ T'.deg b) (D₁ a ⊔ D₂ b ⊔ D (a + b)) := by
  have := h.ne
  have := h₁.ne
  have := h₂.ne
  have d : Disjoint ({i, j} : Set Λ) {k} := by legs
  have m : ((T.plane T'.1 h.ne).prod T''.grading d).Maps Prod.fst _ := Grading.maps_fst
  have m₃ : ((T.plane T'.1 h.ne).prod T''.grading d).Maps Prod.snd _ := Grading.maps_snd
  have m₁ := m.trans (T.plane_fst _ h.ne)
  have m₂ := m.trans (T.plane_snd _ h.ne)
  refine disjoint_iff.2 (T''.eq_bot_of_respects (G := T.plane T'.1 h.ne) (d := d) (fun p => p.1 + p.2) (.inf ?_ (.sup (.sup ?_ ?_) ?_)) (by legs)
    (.ofReal T.unit * .ofReal (T'.unit * b) + .ofReal (T.unit * a) * .ofReal T'.unit) (by finiteness) fun δ p =>
    ⟨T.deg a ⊓ T.m (a - δ) ⊓ T'.deg b ⊔ T.deg a ⊓ (T'.deg b ⊓ T'.m (b - δ)), by legs, ?_, ?_⟩)
  · exact (T.respects_of_hom _ h.ne (T.hom_inf _ h.ne (T.hom_deg _ h.ne a) (T.plane_deg' T'.1 h.ne b ▸ T.hom_plane _ h.ne _)) m m₃).comp fun p => p.1 + p.2
  · simpa only [add_right_comm] using (T.respects_of_hom _ h₁.ne (h₁.hom a) (m₁.prod m₃) m₂).comp fun p => p.1 + p.2
  · simpa only [add_comm, add_left_comm] using (T'.respects_of_hom _ h₂.ne (h₂.hom b) (m₂.prod m₃) m₁).comp fun p => p.1 + p.2
  · exact (T.respects_of_hom _ h.ne (h.hom _) m m₃).comp fun p => p.1 + p.2
  · have u {i} (T : Tripod L i) a : rank {i} (T.deg a ⊓ T.m (a - δ)) ≤ .ofReal T.unit * .ofReal δ := by
      simpa [T.flag_x.top] using T.rank_inf_le a 0 (a - δ)
    refine (excess_sup_le _ _ _ _).trans (show rank _ _ + rank _ _ ≤ _ from ?_)
    grw [rank_mul {i} {j}, rank_mul {i} {j} (U := {i, j}), u, u, T.rank_deg, T'.rank_deg]
    exact le_of_eq (by ring)
  have l : D₁ a ⊔ D₂ b ⊔ D (a + b) ≤ T.m (a - δ) ⊔ T'.m (b - δ) ⊔ T''.m δ := by
    have x := h₁.box (a - δ) δ
    have y := h₂.box (b - δ) δ
    rw [sub_add_cancel] at x y
    exact sup_le (sup_le (x.trans (sup_le_sup_right le_sup_left _)) (y.trans (sup_le_sup_right le_sup_right _)))
      (le_sup_of_le_left ((h.flag.anti (by linarith)).trans (h.box _ _)))
  grw [l, Exact.inf_mixed {i, j}, Exact.prod_inf_sup {i}]
  exact sup_le_sup_left inf_le_right _

theorem projection_projection_mem (a b) (x : ElementGroup L) : pr (h₁.isCompl a) (pr (h₂.isCompl b) x) ∈ T.deg a ⊓ T'.deg b ∧
    x - pr (h₁.isCompl a) (pr (h₂.isCompl b) x) ∈ D₁ a ⊔ D₂ b := by
  have := h.ne
  have := h₂.ne
  exact ⟨mem_inf.2 ⟨proj_mem₂ _ _, Exact.proj_mem₂ {i, k} _ (proj_mem₂ _ _)⟩,
    sub_add_sub_cancel' (pr (h₂.isCompl b) x) _ x ▸ add_mem_sup (sub_proj_mem₂ _ _) (sub_proj_mem₂ _ _)⟩
theorem isCompl_three (a b) : IsCompl (T.deg a ⊓ T'.deg b) (D₁ a ⊔ D₂ b) :=
  ⟨(h.disjoint_three h₁ h₂ a b).mono_right le_sup_left,
    codisjoint_iff_le_sup.2 (le_of_mem fun x _ => mem_sup_iff_sub.2 ⟨_, h.projection_projection_mem h₁ h₂ a b x⟩)⟩
theorem box_three : Box D D₁ D₂ := fun a b => le_sup_right.trans
  (Graph.le_of_compl le_sup_left (le_top.trans (h.isCompl_three h₁ h₂ a b).2.top_le) (h.disjoint_three h₁ h₂ a b))
theorem proj_proj_eq_proj_three (a b) (x : ElementGroup L) : pr (h₁.isCompl a) (pr (h₂.isCompl b) x) = pr (h.isCompl_three h₁ h₂ a b) x :=
  ((proj_eq_iff₂ _).2 (h.projection_projection_mem h₁ h₂ a b x)).symm
theorem proj_comm_graph (a b) (x : ElementGroup L) : pr (h₁.isCompl a) (pr (h₂.isCompl b) x) = pr (h₂.isCompl b) (pr (h₁.isCompl a) x) := by
  rw [h.proj_proj_eq_proj_three h₁ h₂, proj_eq_iff₂, inf_comm, sup_comm]
  exact h.symm.projection_projection_mem h₂ h₁ b a x
theorem rem_rem (a b) (Y : L) : proj (T.deg a) (D₁ a) (proj (T'.deg b) (D₂ b) Y) = proj (T.deg a ⊓ T'.deg b) (D₁ a ⊔ D₂ b) Y :=
  SetLike.ext fun x => by
    simp only [mem_proj (h₁.isCompl a), mem_proj (h₂.isCompl b), mem_proj (h.isCompl_three h₁ h₂ a b), exists_exists_and_eq_and, h.proj_proj_eq_proj_three h₁ h₂]
theorem rem_comm (a b) (Y : L) :
    proj (T.deg a) (D₁ a) (proj (T'.deg b) (D₂ b) Y) = proj (T'.deg b) (D₂ b) (proj (T.deg a) (D₁ a) Y) := by
  rw [h.rem_rem h₁ h₂, h.symm.rem_rem h₂ h₁, inf_comm, sup_comm]
end IsGraph

theorem Straight.symm (h : Straight T T' D) : Straight T' T D := by
  unfold Straight; rwa [total_comm T'.deg, total_comm T'.m]
theorem Straight.rescale (h : Straight T T' D) (hq : 0 < q) : Straight (T.rescale q hq) (T'.rescale q hq) fun c => D (c / q) :=
  fun c p t => by simpa only [Tripod.rescale, total_div _ _ hq] using h _ (div_pos p hq) (t / q)
end Tripod

@[simps] def Line.rescale {N L : Type} [CompleteLattice L] [Legs (N × Fin 8) L] {r : N} (A : Line L r) (q : ℝ) (hq : 0 < q) : Line L r where
  unit := A.unit / q
  tripod k := (A.tripod k).rescale q hq
  diag k l c := A.diag k l (c / q)
  unit_eq k := congrArg (· / q) (A.unit_eq k)
  isGraph h := (A.isGraph h).rescale hq
  straight h := (A.straight h).rescale hq
  copy σ := (A.copy σ).imp fun _ h => ⟨h.1, h.2.1, fun k t => h.2.2 k (t / q)⟩

end GaussianFoundations.Lines
