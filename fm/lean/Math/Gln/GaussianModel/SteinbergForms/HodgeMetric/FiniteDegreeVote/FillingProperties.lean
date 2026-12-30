import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Main

namespace SteinbergForms.HodgeMetricFramesVote

open GaussianFoundations Maass RankTwoForms ValuedField Filling Filter Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (toMap)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] (Y : Fibre n K) {ι κ μ G : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Group G] {ε : ℝ}

theorem exists_solution {D : ι → Filling.Divisor n} {F} {a : Matrix μ ι (Y.Pt → Bop K)} (d : ∀ i, (D i).Ample)
    (f : ∀ m i, a m i ∈ Y.forms (F - D i) ∧ Off Y.sites (a m i)) {j} {Z} (l : Z ≤ Y.frame (D j))
    (h : ∀ z ∈ Z, ∃ w : ∀ i, Fin (Y.dim (D i)) → K.M, w j = z ∧ ∀ m, ∑ i, Y.act (D i) F (a m i) (w i) = 0) (e : 0 < ε) :
    ∃ x : ι → Y.Pt → Bop K, (∀ i, x i ∈ Y.forms (D i)) ∧ (∀ m, Y.gauss.mean (fun y => (∑ i, a m i y * x i y).rank) ≤ ε) ∧
      rk Z ≤ rk (Y.frame (D j)) * Y.gauss.mean (fun y => (x j y).rank) + ε := by
  classical
  have acts (m i) : Y.Acts (D i) F (a m i) := ⟨(f m i).1, (f m i).2⟩
  let π (i) : K.Map (Σ i, Fin (Y.dim (D i))) _ := .ofMat (.pull (⟨i, ·⟩))
  obtain ⟨p, mem, fix, k⟩ := exists_proj_act (ball 0) (sigma (Y.frame <| D ·) ⊓ inter fun m => (∑ i, (Y.act (D i) F (a m i)).comp (π i)).ker)
  obtain ⟨x, form, H⟩ := Y.gauss.exists_forms (F := Option.elim' (D j) fun _ => F) (c := Option.elim' (Pi.single j 1) (a ·)) (fun i => (π i).comp p)
    (fun i => by
      rw [Y.gauss_lattice, act_comp, k, act_ofMat, inf_comm]
      exact (lat_map_le ..).trans (lat_mono (map_le_iff.2 fun x m => by simpa using mem_sigma.1 m.1 i)))
    (Option.forall.2 ⟨fun i => by obtain rfl | n := eq_or_ne i j <;> simp [*, Frames.Acts.one, Frames.Acts.zero], acts⟩)
  refine ⟨x, fun i => (form i).1.mem, fun m => ?_, le_add_of_le_of_nonneg ?_ e.le⟩
  · have z : ∑ i, (Y.act (D i) F (a m i)).comp ((π i).comp p) = 0 := Lin.Map.ext fun x => by simpa using mem_inter.1 (mem x).2 m
    have := Y.gauss.rank_congr (Frames.List.Vanishes.eq_zero fun t => (H (some m)).1 t 
      (show (∑ i, (Y.act (D i) F (a m i)).comp ((π i).comp p)).act (ball 0) ≤ twist t (Y.gauss.lattice F) by simp [z]))
    exact le_of_eq_of_le (by simpa [Frames.List.rank, Bop.rank] using this) e.le
  · have : rk (span ((∑ i, (Y.act (D i) (D j) ((Pi.single j 1 : ι → _) i)).comp ((π i).comp p)).act (ball 0))) ≤
        rk (Y.frame (D j)) * Y.gauss.rank (∑ i, (Pi.single j 1 : ι → _) i * x i) := (H none).2.1
    rw [Fintype.sum_eq_single j fun i n => by ext; simp [n], Fintype.sum_eq_single j fun i n => by simp [n], span_act, span_ball] at this
    refine le_trans (rk_mono (b := ((Y.act (D j) (D j) 1).comp ((π j).comp p)).range) fun z m => ?_) (by simpa [Frames.List.rank, Lin.Map.range] using this)
    obtain ⟨w, rfl, h⟩ := h z m
    obtain ⟨v, -, e⟩ := Lin.Map.mem_image.1 (l m)
    have one {i E c} (h : Y.Acts (D i) E c) (v) : Y.act (D i) E c (Y.act (D i) (D i) 1 v) = Y.act (D i) E c v := congr($h.comp_one v)
    refine Lin.Map.mem_image.2 ⟨fun q => Y.act (D q.1) (D q.1) 1 (w q.1) q.2, trivial, ?_⟩
    rw [Lin.Map.comp_apply, Lin.Map.comp_apply, fix _ (by simpa [π, one (acts ..)] using h)]
    simp [π, ← e, one (.one le_rfl)]

theorem mean_rk_move (T : Y.Toric G) {D} {a : Matrix μ ι (Y.Pt → Bop K)} (f : ∀ m i, a m i ∈ Y.forms D) (g) :
    Y.gauss.mean (fun y => rk (toMap (a.map (· (T.move g y)))).range) = Y.gauss.mean fun y => rk (toMap (a.map (· y))).range :=
  T.mean_rk_move (fun m i => ⟨D, f m i⟩) g

end SteinbergForms.HodgeMetricFramesVote
