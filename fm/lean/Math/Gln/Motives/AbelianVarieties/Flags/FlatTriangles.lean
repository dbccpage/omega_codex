import Gln.Motives.AbelianVarieties.Flags.Basic
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace AbelianMotives.Flags
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal

universe u v
variable {L M N : Type*} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [CompleteLattice M] [GaussianFoundations.RankLattice M] [CompleteSpace M] [CompleteLattice N] [GaussianFoundations.RankLattice N] [CompleteSpace N] {a b c d s t : ℝ}

section B
variable {x y z w : GaussianFoundations.Flag L} {D : Set (GaussianFoundations.Flag L)}

def Rotates (x y z : GaussianFoundations.Flag L) : Prop := GaussianFoundations.Flag.pair (x + y) z = GaussianFoundations.Flag.pair x z + GaussianFoundations.Flag.pair y z
private theorem flag_add_eq_add_smul_add_smul (x y : GaussianFoundations.Flag L) (h : 0 < t) (k : t ≤ 1) : (x + y) = ((y + ((t : ℝ) • x)) + ((1 - t : ℝ) • x)) := by
  have r := pair_add_self_right y (t • x)
  rw [GaussianFoundations.Flag.pair_smul_right _ _ h.le, GaussianFoundations.Flag.pair_smul_right _ _ h.le, GaussianFoundations.Flag.norm_smul _ h.le] at r
  have e : GaussianFoundations.Flag.pair (y + t • x) x = GaussianFoundations.Flag.pair y x + t * ‖x‖ ^ 2 := mul_left_cancel₀ h.ne' (by linarith)
  have l := GaussianFoundations.Flag.le_pair_add_left y (t • x) (x + y)
  have u := GaussianFoundations.Flag.pair_add_self x y
  have v := pair_add_self_right x y
  have p := sub_nonneg.2 k
  refine eq_add_of_norm_sq_le_pair ?_
  rw [GaussianFoundations.Flag.pair_smul_left _ _ h.le, GaussianFoundations.Flag.pair_comm y (x + y), GaussianFoundations.Flag.pair_comm x (x + y), u, v] at l
  rw [GaussianFoundations.Flag.norm_add_sq, GaussianFoundations.Flag.norm_add_sq, GaussianFoundations.Flag.pair_smul_right _ _ p, GaussianFoundations.Flag.pair_smul_left _ _ p, e,
    GaussianFoundations.Flag.pair_smul_right _ _ h.le, GaussianFoundations.Flag.norm_smul _ h.le, GaussianFoundations.Flag.norm_smul _ p, GaussianFoundations.Flag.pair_comm x (x + y), u,
    GaussianFoundations.Flag.pair_comm y x]
  nlinarith

theorem Rotates.cycle (h : Rotates x y z) : GaussianFoundations.Flag.pair (y + z) x = GaussianFoundations.Flag.pair y x + GaussianFoundations.Flag.pair z x := by
  refine le_antisymm ?_ (GaussianFoundations.Flag.le_pair_add_left y z x)
  have key (t : ℝ) (m : t ∈ Ioc (0 : ℝ) 1) : GaussianFoundations.Flag.pair (y + z) x ≤ GaussianFoundations.Flag.pair y x + GaussianFoundations.Flag.pair z x + t * ‖x‖ ^ 2 / 2 := by
    have a := GaussianFoundations.Flag.le_pair_add_left (y + t • x) ((1 - t) • x) z
    rw [← flag_add_eq_add_smul_add_smul x y m.1 m.2, h, GaussianFoundations.Flag.pair_smul_left _ _ (sub_nonneg.2 m.2)] at a
    have b := GaussianFoundations.Flag.le_pair_add_left (y + t • x) z (y + z)
    have c := GaussianFoundations.Flag.le_pair_add_left y (t • x) (y + z)
    have d := GaussianFoundations.Flag.d2_sq (y + t • x + z) (y + z)
    have o := sq_nonneg (GaussianFoundations.Flag.d2 (y + t • x + z) (y + z))
    rw [GaussianFoundations.Flag.pair_smul_left _ _ m.1.le, GaussianFoundations.Flag.pair_comm y, GaussianFoundations.Flag.pair_add_self, GaussianFoundations.Flag.pair_comm x] at c
    rw [GaussianFoundations.Flag.pair_comm z, pair_add_self_right] at b
    rw [GaussianFoundations.Flag.norm_add_sq, GaussianFoundations.Flag.norm_add_sq, GaussianFoundations.Flag.norm_add_sq, GaussianFoundations.Flag.pair_smul_right _ _ m.1.le,
      GaussianFoundations.Flag.norm_smul _ m.1.le] at d
    rw [GaussianFoundations.Flag.pair_comm z x]
    refine le_of_mul_le_mul_left ?_ m.1
    nlinarith
  have c : Continuous fun t : ℝ => GaussianFoundations.Flag.pair y x + GaussianFoundations.Flag.pair z x + t * ‖x‖ ^ 2 / 2 := by fun_prop
  exact ge_of_tendsto ((c.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds) (mem_of_superset (Ioc_mem_nhdsGT one_pos) key)
theorem Rotates.assoc (h : Rotates x y z) : ((x + y) + z) = (x + (y + z)) := by
  refine eq_add_of_norm_sq_le_pair ?_
  have e : GaussianFoundations.Flag.pair (x + y) z = _ := h
  linarith [h.cycle, (x + y).norm_add_sq z, x.norm_add_sq y, y.norm_add_sq z, x.pair_comm (y + z), x.pair_comm y, x.pair_comm z,
    GaussianFoundations.Flag.le_pair_add_right x (x + y) z, GaussianFoundations.Flag.le_pair_add_right y (x + y) z, GaussianFoundations.Flag.le_pair_add_left y z (x + y + z),
    z.pair_comm (x + y + z), pair_add_self_right (x + y) z, x.pair_comm (x + y), y.pair_comm (x + y), GaussianFoundations.Flag.pair_add_self x y,
    pair_add_self_right x y]
theorem add_right_comm_of_rotates (h : Rotates x y z) : ((x + z) + y) = ((x + y) + z) := by
  rw [add_comm x z, add_comm (x + y) z]
  exact Rotates.assoc (Rotates.cycle h.cycle)
theorem rotates_dil (x z : GaussianFoundations.Flag L) (s t : ℝ) : Rotates ((s : ℝ) • x) ((t : ℝ) • x) z := by
  have p := le_max_right s 0
  have q := le_max_right t 0
  unfold Rotates
  rw [← x.smul_max s, ← x.smul_max t, ← x.add_smul p q, x.pair_smul_left z (add_nonneg p q), x.pair_smul_left z p, x.pair_smul_left z q,
    add_mul]

structure ConeFlat (D : Set (GaussianFoundations.Flag L)) : Prop where
  zero_mem : 0 ∈ D
  dil_mem {x : GaussianFoundations.Flag L} : x ∈ D → ∀ t, ((t : ℝ) • x) ∈ D
  add_mem_cone₂ {x y : GaussianFoundations.Flag L} : x ∈ D → y ∈ D → (x + y) ∈ D
  pair_add {x y z : GaussianFoundations.Flag L} : x ∈ D → y ∈ D → z ∈ D → GaussianFoundations.Flag.pair (x + y) z = GaussianFoundations.Flag.pair x z + GaussianFoundations.Flag.pair y z
theorem ConeFlat.rotates (h : ConeFlat D) (a : x ∈ D) (b : y ∈ D) (c : z ∈ D) : Rotates x y z :=
  h.pair_add a b c

theorem gap_sort (x y z w : GaussianFoundations.Flag L) : (x ⊓ y).excess (z ⊓ w) 0 + (x ⊔ y).excess (z ⊔ w) 0 ≤ x.excess z 0 + y.excess w 0 := by
  have l : x ⊓ z ⊔ y ⊓ w ≤ (x ⊔ y) ⊓ (z ⊔ w) := le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right)
  have e := len_val (x ⊓ z) (y ⊓ w)
  rw [inf_inf_inf_comm] at e
  simp only [FiniteCoverTheory.Flags.gap_eq]
  linarith [len_val x y, len_mono l]
theorem call_sort (x y z w : GaussianFoundations.Flag L) (s : ℝ) : GaussianFoundations.Flag.excess (z ⊓ w) (x ⊓ y) s + GaussianFoundations.Flag.excess (z ⊔ w) (x ⊔ y) s ≤ GaussianFoundations.Flag.excess z x s + GaussianFoundations.Flag.excess w y s := by
  rw [excess_eq_shift _ _ s, excess_eq_shift _ _ s, excess_eq_shift _ _ s, excess_eq_shift _ _ s, shift_inf, shift_sup]
  exact gap_sort ..
theorem dist_sq_sort (x y z w : GaussianFoundations.Flag L) : dist (x ⊓ y) (z ⊓ w) ^ 2 + dist (x ⊔ y) (z ⊔ w) ^ 2 ≤ dist x z ^ 2 + dist y w ^ 2 := by
  have i (u v : GaussianFoundations.Flag L) : IntegrableOn (fun s => GaussianFoundations.Flag.excess v u s + GaussianFoundations.Flag.excess u v s) (Ioi 0) :=
    (integrableOn_call u v 0).add (integrableOn_call v u 0)
  simp only [dist_sq_eq_calls, ← mul_add]
  rw [← integral_add (i ..) (i ..), ← integral_add (i ..) (i ..)]
  refine mul_le_mul_of_nonneg_left (integral_mono ((i ..).add (i ..)) ((i ..).add (i ..)) fun s => ?_) zero_le_two
  linarith [call_sort x y z w s, call_sort z w x y s]
theorem dist_sq_cut (x y z : GaussianFoundations.Flag L) : dist (x ⊓ z) (y ⊓ z) ^ 2 + dist (x ⊔ z) (y ⊔ z) ^ 2 ≤ dist x y ^ 2 :=
  (dist_sq_sort x z y z).trans_eq (by rw [dist_self z]; ring)
theorem size_sq_sort (x y : GaussianFoundations.Flag L) : ‖x ⊓ y‖ ^ 2 + ‖x ⊔ y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have i := (x ⊓ y).integrable_sq
  have j := (x ⊔ y).integrable_sq
  rw [GaussianFoundations.Flag.law_inf, integrable_map_measure (by fun_prop) (by fun_prop)] at i
  rw [GaussianFoundations.Flag.law_sup, integrable_map_measure (by fun_prop) (by fun_prop)] at j
  simp only [GaussianFoundations.Flag.norm_sq]
  rw [GaussianFoundations.Flag.law_inf, GaussianFoundations.Flag.law_sup, ← x.joint_fst y, ← x.joint_snd y]
  iterate 4 rw [integral_map (by fun_prop) (by fun_prop)]
  refine (integral_add i j).symm.trans (.trans (congrArg _ (funext fun p => ?_)) (integral_add (x.memLp_fst y).integrable_sq (x.memLp_snd y).integrable_sq))
  rcases le_total p.1 p.2 with l | l
  · simp [l]
  · simp [l, add_comm]
theorem flag_inf_add_sup (x y : GaussianFoundations.Flag L) : ((x ⊓ y) + (x ⊔ y)) = (x + y) := by
  refine (GaussianFoundations.Flag.add_eq (fun a b => ?_) (by rw [GaussianFoundations.Flag.mean_add, add_comm, len_val])).symm
  rcases le_total a b with l | l
  · exact le_trans (le_inf (inf_le_inf_left _ (y.step_le l)) (inf_le_right.trans le_sup_right)) ((x ⊓ y).inf_le_add (x ⊔ y) (a := a) (b := b) le_rfl)
  · exact le_trans (le_inf (inf_le_inf_right _ (x.step_le l)) (inf_le_left.trans le_sup_left))
      ((x ⊓ y).inf_le_add (x ⊔ y) (a := b) (b := a) (add_comm a b).le)
theorem dist_inf_sup (x y : GaussianFoundations.Flag L) : dist (x ⊓ y) (x ⊔ y) = dist x y := by
  have e := (x ⊓ y).norm_add_sq (x ⊔ y)
  rw [flag_inf_add_sup] at e
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  linarith [dist_sq_eq (x ⊓ y) (x ⊔ y), dist_sq_eq x y, size_sq_sort x y, x.norm_add_sq y]
theorem pair_mono_diff (h : x ≤ y) (k : z ≤ w) : GaussianFoundations.Flag.pair x w - GaussianFoundations.Flag.pair x z ≤ GaussianFoundations.Flag.pair y w - GaussianFoundations.Flag.pair y z := by
  rw [x.pair_comm w, x.pair_comm z, y.pair_comm w, y.pair_comm z]
  refine ((w.integrates_pair x).sub (z.integrates_pair x)).le ((w.integrates_pair y).sub (z.integrates_pair y)) fun t => ?_
  have l := ((w.integrates_meanOn (x t)).sub (z.integrates_meanOn (x t))).le ((w.integrates_meanOn (y t)).sub (z.integrates_meanOn (y t)))
    fun s => by linarith [GaussianFoundations.Flag.rectangle (GaussianFoundations.Flag.le_def.1 k s) (GaussianFoundations.Flag.le_def.1 h t)]
  linarith
theorem pair_mono_right (h : 0 ≤ x) (k : y ≤ z) : GaussianFoundations.Flag.pair x y ≤ GaussianFoundations.Flag.pair x z := by
  have l := pair_mono_diff h k
  rwa [GaussianFoundations.Flag.pair_zero_left, GaussianFoundations.Flag.pair_zero_left, sub_self, sub_nonneg] at l
theorem pair_mono_left (h : x ≤ y) (k : 0 ≤ z) : GaussianFoundations.Flag.pair x z ≤ GaussianFoundations.Flag.pair y z := by
  have l := pair_mono_diff h k
  rwa [GaussianFoundations.Flag.pair_zero_right, GaussianFoundations.Flag.pair_zero_right, sub_zero, sub_zero] at l
theorem ind_nonneg (X : L) : 0 ≤ GaussianFoundations.Flag.ind X :=
  (inCap_ind X).1
open GaussianFoundations GaussianFoundations.Flag in
private theorem add_step_le {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [CompleteSpace α] (y z : GaussianFoundations.Flag α) {S : α}
    (l : s < t) (h : ∀ a, y a ⊓ z (s - a) ≤ S) : (y + z) t ≤ S := by
  have lim := (tendsto_rk ((y + z).tendsto_lt t)).sub_const (rk ((y + z) t))
  rw [sub_self] at lim
  refine excess_eq_zero₂.1 (le_antisymm (ge_of_tendsto lim (mem_of_superset (Ioo_mem_nhdsLT l) fun u m => ?_)) (exc_nonneg ..))
  have grow := tendsto_real (l := atTop) (joint y z) (S := fun A : Finset ℚ => {p | ∃ a ∈ A, a ≤ p.1 ∧ u - a ≤ p.2})
    (T := {p | ∃ a : ℚ, a ≤ p.1 ∧ u - a ≤ p.2}) (fun _ => by measurability) fun p => by
      by_cases e : ∃ a : ℚ, a ≤ p.1 ∧ u - a ≤ p.2
      · obtain ⟨a, e⟩ := e
        exact (eventually_mem_finset a).mono fun A n => iff_of_true ⟨a, n, e⟩ ⟨a, e⟩
      · exact .of_forall fun A => iff_of_false (fun ⟨a, _, n⟩ => e ⟨a, n⟩) e
  have up := le_of_tendsto' grow (b := rk ((y + z) u ⊓ S)) fun A => by
    rw [joint_finsetSup]
    exact rk_mono (Finset.sup_le fun a _ => le_inf (inf_le_add y z (by linarith))
      ((inf_le_inf_left _ (z.step_le (by linarith [m.1]))).trans (h a)))
  have low : rk ((y + z) t) ≤ rk ((y + z) u ⊓ S) := by
    rw [rk_add]
    refine le_trans (measureReal_mono ?_) up
    intro p (n : t ≤ p.1 + p.2)
    obtain ⟨a, v, w⟩ := exists_rat_btwn (show u - p.2 < p.1 by linarith [m.2])
    exact ⟨a, w.le, by linarith⟩
  have e := excess_mono₃ ((y + z).step_le m.2.le) (le_refl S)
  rw [excess_eq_rank_sub_rank_inf₂ ((y + z) u)] at e
  exact e.trans (sub_le_sub_left low _)
theorem flag_add_apply (y z : GaussianFoundations.Flag L) (t : ℝ) : (y + z) t = ⨅ s < t, ⨆ a, y a ⊓ z (s - a) :=
  le_antisymm (le_iInf₂ fun s l => add_step_le y z l (le_iSup fun a => y a ⊓ z (s - a)))
    (le_cut_of_forall_lt fun s l => (iInf₂_le s l).trans (iSup_le fun a => y.inf_le_add z (add_sub_cancel a s).ge))

theorem displ_of_tails {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f g : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) (h : ∀ s t, GaussianFoundations.rk (y s ⊓ z t) = μ.real ({a | s ≤ f a} ∩ {a | t ≤ g a})) :
    differenceLaw y z = μ.map fun a => g a - f a := by
  rw [differenceLaw, y.joint_eq_map z (P := μ) (hf.prodMk hg) fun s t => (h s t).symm, Measure.map_map (by fun_prop) (hf.prodMk hg)]
  rfl
theorem flag_add_apply_inf_le (z r : GaussianFoundations.Flag L) (a b t : ℝ) : (r + z) (b + t) ⊓ r a ≤ z t ⊓ r a ⊔ r b := by
  rcases le_total a b with l | l
  · refine (inf_le_inf_right _ (r.add_le_sup z (a := b) (b := t) le_rfl)).trans_eq ?_
    rw [sup_inf_assoc_of_le _ (r.step_le l), sup_comm]
  · exact inf_le_right.trans ((r.step_le l).trans le_sup_right)
open GaussianFoundations GaussianFoundations.Flag in
private theorem joint_add_left {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [CompleteSpace α] (y z : GaussianFoundations.Flag α) :
    joint (y + z) y = (joint y z).map fun p => (p.1 + p.2, p.1) := by
  refine joint_eq_map _ _ (by fun_prop) fun s t => ?_
  change (joint y z).real {p | s ≤ p.1 + p.2 ∧ t ≤ p.1} = _
  have lim := tendsto_rk (z.tendsto_atTop.comp (tendsto_atTop_add_const_left atTop (s - t) tendsto_id))
  rw [rk_eq_zero.2 rfl] at lim
  refine eq_of_abs_sub_nonpos (ge_of_tendsto lim ((eventually_ge_atTop 0).mono fun n pos => ?_))
  obtain ⟨i, -⟩ := y.ind_step t
  have sc : Score fun x => (x + -n) + n * if t ≤ x then 1 else 0 := (Score.add (-n)).sum ((Score.mul pos).comp i)
  have m : Measurable fun x : ℝ => (x + -n) + n * if t ≤ x then 1 else 0 := sc.1.measurable
  have hi (a : ℝ) (l : t ≤ a) : y.comp _ sc a = y a := y.comp_apply sc fun x => by split_ifs <;> constructor <;> intro <;> linarith
  have lo : y.comp _ sc (t - n) = y t := y.comp_apply sc fun x => by split_ifs <;> constructor <;> intro <;> linarith
  have le : y.comp _ sc ≤ y := (y.comp_le_comp sc .id fun x => by split_ifs <;> linarith).trans_eq (y.comp_id _)
  have r : rk ((y.comp _ sc + z) s) = (joint y z).real {p | s ≤ ((p.1 + -n) + n * if t ≤ p.1 then 1 else 0) + p.2} := by
    have j := y.joint_comp z sc .id
    rw [comp_id] at j
    rw [rk_add, j]
    exact map_measureReal_apply ((m.comp measurable_fst).prodMk measurable_snd) (by measurability)
  have a1 : (y + z) s ⊓ y t ≤ (y.comp _ sc + z) s := le_glb fun a : ℚ => by
    rcases le_total t a with l | l
    · rw [hi a l]
      exact inf_le_left.trans (glb_le (fun a : ℚ => y a ⊔ z (s - a)) a)
    · exact inf_le_right.trans (((hi t le_rfl).ge.trans (step_le _ l)).trans le_sup_left)
  have a2 : exc ((y.comp _ sc + z) s) ((y + z) s ⊓ y t) ≤ rk (z (s - t + n)) := by
    have u : (y.comp _ sc + z) s ≤ (y + z) s := le_def.1 (add_le_add_left le z) s
    have v := add_le_sup (y.comp _ sc) z (a := t - n) (b := s - t + n) (c := s) (by linarith)
    rw [lo] at v
    linarith [excess_inf_le₂ ((y.comp _ sc + z) s) ((y + z) s) (y t), excess_eq_zero₂.2 u, excess_mono₃ v (le_refl (y t)),
      excess_sup_le₂ (y t) (z (s - t + n)) (y t), excess_self₃ (y t), excess_le_rk₂ (z (s - t + n)) (y t)]
  have b1 : (joint y z).real {p | s ≤ p.1 + p.2 ∧ t ≤ p.1} ≤ rk ((y.comp _ sc + z) s) :=
    r ▸ measureReal_mono fun p ⟨u, v⟩ => by simpa [v] using u
  have b2 : rk ((y.comp _ sc + z) s) ≤ (joint y z).real {p | s ≤ p.1 + p.2 ∧ t ≤ p.1} + rk (z (s - t + n)) := by
    rw [r, ← joint_right y z]
    refine (measureReal_mono fun p u => ?_).trans (measureReal_union_le ..)
    have u : s ≤ ((p.1 + -n) + n * if t ≤ p.1 then 1 else 0) + p.2 := u
    split_ifs at u with v
    · exact .inl ⟨by linarith, v⟩
    · exact .inr (show s - t + n ≤ p.2 by linarith)
  rw [excess_of_ge₂ a1] at a2
  exact abs_sub_le_iff.2 ⟨by simp only [Function.comp, id]; linarith, by simp only [Function.comp, id]; linarith [rk_mono a1]⟩
theorem joint_add_left₂ (y z : GaussianFoundations.Flag L) :
    GaussianFoundations.Flag.joint (y + z) y = (GaussianFoundations.Flag.joint y z).map fun p => (p.1 + p.2, p.1) :=
  joint_add_left y z
end B

end AbelianMotives.Flags
