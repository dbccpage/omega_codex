import Gln.Motives.AbelianVarieties.Shtukas.Chart.ReadingFlags
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Theta.GaussianFlags
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Set

variable {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L]

def ct (y : GaussianFoundations.Flag L) (t : ℝ) : L := y t

theorem ct_le_ct_of_le (y : GaussianFoundations.Flag L) {s t : ℝ} (h : s ≤ t) : ct y t ≤ ct y s := GaussianFoundations.Flag.antitone y h

theorem dist_eq_len (X Y : L) : dist X Y = GaussianFoundations.rk X + GaussianFoundations.rk Y - 2 * GaussianFoundations.rk (X ⊓ Y) := by
  rw [GaussianFoundations.dist_eq_excess_add_excess, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, inf_comm Y]; ring

theorem gap_le_dist' (X Y : L) : GaussianFoundations.exc X Y ≤ dist X Y := (GaussianFoundations.excess_le_dist₂ X Y).trans_eq (rfl).symm

theorem abs_len_le (X Y : L) : |GaussianFoundations.rk X - GaussianFoundations.rk Y| ≤ dist X Y := (GaussianFoundations.abs_rk_sub_le X Y).trans_eq (rfl).symm

theorem mul_gap_le (y z : GaussianFoundations.Flag L) {s t : ℝ} (h : s ≤ t) : (t - s) * GaussianFoundations.exc (ct y t) (ct z s) ≤ GaussianFoundations.Flag.excess y z 0 := by
  rw [← integral_gap_cut y z]
  refine le_trans ?_ (setIntegral_le_integral (s := Ioc s t) (integrable_gap_cut y z) (.of_forall fun _ => GaussianFoundations.exc_nonneg _ _))
  refine le_trans (by simp [h]) (setIntegral_mono_on (f := fun _ => GaussianFoundations.exc (ct y t) (ct z s)) (by simp)
    (integrable_gap_cut y z).integrableOn measurableSet_Ioc fun u k => GaussianFoundations.excess_mono₃ (ct_le_ct_of_le y k.2) (ct_le_ct_of_le z k.1.le))

variable (one : GaussianFoundations.rk (⊤ : L) = 1)
include one

theorem gap_le_dist (y z : GaussianFoundations.Flag L) : GaussianFoundations.Flag.excess y z 0 ≤ dist y z := by
  have a := dist_inf_right_le y z y
  rw [inf_idem, inf_comm] at a
  refine le_trans ?_ a
  have b := dist_sq_shift y (y ⊓ z) (-GaussianFoundations.Flag.excess y z 0)
  rw [one, ← gap_eq] at b
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg (dist (GaussianFoundations.Flag.shift y (-GaussianFoundations.Flag.excess y z 0)) (y ⊓ z))]) dist_nonneg

theorem gap_le_grid {y z : GaussianFoundations.Flag L} {t a ε : ℝ} {m : ℕ} (ha : 0 ≤ a) (hε : 0 ≤ ε) (hy : y ∈ Set.Icc (GaussianFoundations.Flag.const t) (GaussianFoundations.Flag.const (t + m * a)))
    (hz : z ∈ Set.Icc (GaussianFoundations.Flag.const t) (GaussianFoundations.Flag.const (t + m * a))) (h : ∀ j : ℕ, 0 < j → j ≤ m → dist (ct y (t + j * a)) (ct z (t + j * a)) ≤ ε) :
    GaussianFoundations.Flag.excess y z 0 ≤ a * (m * ε + 1) := by
  have int : Integrable fun u => GaussianFoundations.exc (y u) (z u) := integrable_gap_cut y z
  have key : ∀ j ≤ m, ∫ u in Iic (t + j * a), GaussianFoundations.exc (y u) (z u) ≤ a * (j * ε + 1 - GaussianFoundations.rk (ct z (t + j * a))) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [setIntegral_eq_zero_of_forall_eq_zero fun u k => FiniteCoverTheory.Flags.exc_eq_zero_of_le (le_top.trans_eq (FiniteCoverTheory.Flags.InCap.cut_top hz (by simpa using k)).symm)]
      exact mul_nonneg ha (by simpa [one] using GaussianFoundations.Flag.rk_le_top (ct z t))
    | succ j ih =>
      intro le
      have ih := ih (by omega)
      have l : t + j * a ≤ t + (j + 1 : ℕ) * a := by push_cast; linarith
      have g : GaussianFoundations.exc (ct y (t + j * a)) (ct z (t + j * a)) ≤ ε := by
        rcases j.eq_zero_or_pos with rfl | p
        · exact (FiniteCoverTheory.Flags.exc_eq_zero_of_le (le_top.trans_eq (FiniteCoverTheory.Flags.InCap.cut_top hz (by simp)).symm)).trans_le hε
        · exact (gap_le_dist' _ _).trans (h j p (by omega))
      rw [← Iic_union_Ioc_eq_Iic l, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc int.integrableOn int.integrableOn]
      have := setIntegral_mono_on (g := fun _ => ε + (GaussianFoundations.rk (ct z (t + j * a)) - GaussianFoundations.rk (ct z (t + (j + 1 : ℕ) * a))))
        (s := Ioc (t + j * a) (t + (j + 1 : ℕ) * a)) int.integrableOn (integrableOn_const (by simp)) measurableSet_Ioc fun u k =>
        (GaussianFoundations.excess_mono₃ (ct_le_ct_of_le y k.1.le) (ct_le_ct_of_le z k.2)).trans <| (GaussianFoundations.excess_triangle₄ _ (ct z (t + j * a)) _).trans <|
          add_le_add g (GaussianFoundations.excess_of_ge₂ (ct_le_ct_of_le z l)).le
      rw [setIntegral_const, Real.volume_real_Ioc_of_le l, smul_eq_mul] at this
      push_cast at this ⊢
      linarith
  rw [← integral_gap_cut y z, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Iic (t + m * a)) fun u k =>
    FiniteCoverTheory.Flags.exc_eq_zero_of_le ((FiniteCoverTheory.Flags.InCap.cut_bot hy (not_le.1 k)).trans_le bot_le)]
  exact (key m le_rfl).trans (by gcongr; linarith [GaussianFoundations.rk_nonneg (ct z (t + m * a))])

structure Joint {α : Type} [MeasurableSpace α] (μ : Measure α) (f g : α → ℝ) (y z : GaussianFoundations.Flag L) : Prop where
  prob : IsProbabilityMeasure μ
  mf : Measurable f
  mg : Measurable g
  lf : MemLp f 2 μ
  lg : MemLp g 2 μ
  left (s) : GaussianFoundations.rk (ct y s) = μ.real {a | s ≤ f a}
  right (s) : GaussianFoundations.rk (ct z s) = μ.real {a | s ≤ g a}
  both (s t) : GaussianFoundations.rk (ct y s ⊓ ct z t) = μ.real ({a | s ≤ f a} ∩ {a | t ≤ g a})
  sum : ‖y + z‖ ^ 2 = ∫ a, (f a + g a) ^ 2 ∂μ

theorem exists_joint (y z : GaussianFoundations.Flag L) : ∃ (μ : Measure (ℝ × ℝ)) (f g : ℝ × ℝ → ℝ), Joint μ f g y z := by
  refine ⟨GaussianFoundations.Flag.joint y z, (·.1), (·.2), ⟨?_⟩, by fun_prop, by fun_prop, GaussianFoundations.Flag.memLp_fst _ _, GaussianFoundations.Flag.memLp_snd _ _,
    fun s => (rfl).trans (GaussianFoundations.Flag.joint_left y z s).symm,
    fun s => (rfl).trans (GaussianFoundations.Flag.joint_right y z s).symm,
    fun s t => (rfl).trans (GaussianFoundations.Flag.joint_and y z s t).symm, ?_⟩
  · exact (ENNReal.toReal_eq_one_iff _).1 ((GaussianFoundations.Flag.joint_univ y z).trans ((rfl).symm.trans one))
  · rw [GaussianFoundations.Flag.norm_sq, GaussianFoundations.Flag.integral_law_add y z _]

theorem rk_ct_add_rk_ct_chebyshev (y z : GaussianFoundations.Flag L) (θ : ℝ) {a : ℝ} (ha : 0 < a) :
    GaussianFoundations.rk (ct y θ) + GaussianFoundations.rk (ct z (-(θ - a))) ≤ 1 + ‖y + z‖ ^ 2 / a ^ 2 ∧
    1 ≤ GaussianFoundations.rk (ct y θ) + GaussianFoundations.rk (ct z (-(θ + a))) + ‖y + z‖ ^ 2 / a ^ 2 := by
  obtain ⟨μ, f, g, k⟩ := exists_joint one y z
  have := k.prob
  have c : μ.real {x | a ^ 2 ≤ (f x + g x) ^ 2} ≤ ‖y + z‖ ^ 2 / a ^ 2 := by
    rw [le_div_iff₀' (by positivity), k.sum]
    exact mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => sq_nonneg _) (k.lf.add k.lg).integrable_sq _
  rw [k.left, k.right, k.right]
  constructor
  · rw [← measureReal_union_add_inter (measurableSet_le measurable_const k.mg)]
    refine add_le_add measureReal_le_one (le_trans (measureReal_mono fun x ⟨(p : θ ≤ f x), (q : -(θ - a) ≤ g x)⟩ => ?_) c)
    exact pow_le_pow_left₀ ha.le (by linarith) 2
  · refine le_trans ?_ (add_le_add (measureReal_union_le _ _) c)
    refine le_trans ((probReal_univ (μ := μ)).symm.trans_le (measureReal_mono fun x _ => ?_)) (measureReal_union_le _ _)
    by_contra n
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at n
    nlinarith

theorem norm_add_sq_le_of_rk_ct_inf {y z : GaussianFoundations.Flag L} {a b ε : ℝ} {S : Finset ℝ} (ha : 0 < a) (hy : y ∈ Set.Icc (GaussianFoundations.Flag.const (-b)) (GaussianFoundations.Flag.const b)) (hz : z ∈ Set.Icc (GaussianFoundations.Flag.const (-b)) (GaussianFoundations.Flag.const b))
    (dense : ∀ s, -b ≤ s → s + a < b → ∃ t ∈ S, s < t ∧ t ≤ s + a)
    (h : ∀ t ∈ S, 1 + 2 * GaussianFoundations.rk (ct y t ⊓ ct z (-t)) - GaussianFoundations.rk (ct y t) - GaussianFoundations.rk (ct z (-t)) ≤ ε) :
    ‖y + z‖ ^ 2 ≤ (4 * a) ^ 2 + S.card * (ε * (2 * (b + a)) ^ 2) := by
  obtain ⟨μ, f, g, k⟩ := exists_joint one y z
  have := k.prob
  have bd {y : GaussianFoundations.Flag L} {f : ℝ × ℝ → ℝ} (m : Measurable f) (hy : y ∈ Set.Icc (GaussianFoundations.Flag.const (-b)) (GaussianFoundations.Flag.const b)) (l : ∀ s, GaussianFoundations.rk (ct y s) = μ.real {x | s ≤ f x}) :
      ∀ᵐ x ∂μ, -b ≤ f x ∧ f x < b + a := by
    have p := l (-b); have q := l (b + a)
    rw [show ct y (-b) = ⊤ from FiniteCoverTheory.Flags.InCap.cut_top hy le_rfl] at p
    rw [show ct y (b + a) = ⊥ from FiniteCoverTheory.Flags.InCap.cut_bot hy (by linarith), GaussianFoundations.rk_bot] at q
    refine Eventually.and ((mem_ae_iff_prob_eq_one (measurableSet_le measurable_const m)).2 ?_) ?_
    · exact (ENNReal.toReal_eq_one_iff _).1 (p.symm.trans one)
    · simpa [ae_iff] using (measureReal_eq_zero_iff).1 q.symm
  have mf (t : ℝ) := measurableSet_le (measurable_const (a := t)) k.mf
  have mg (t : ℝ) := measurableSet_le (measurable_const (a := -t)) k.mg
  let A (t : ℝ) := ({x | t ≤ f x} ∩ {x | -t ≤ g x}) ∪ ({x | t ≤ f x} ∪ {x | -t ≤ g x})ᶜ
  have mA (t) : MeasurableSet (A t) := ((mf t).inter (mg t)).union ((mf t).union (mg t)).compl
  have iA (t) : Integrable ((A t).indicator fun _ => (2 * (b + a)) ^ 2) μ := (integrable_const _).indicator (mA t)
  have iS := integrable_finsetSum S fun t _ => iA t
  rw [k.sum]
  refine (integral_mono_ae (f := fun x => (f x + g x) ^ 2) (k.lf.add k.lg).integrable_sq
    (g := fun x => (4 * a) ^ 2 + ∑ t ∈ S, (A t).indicator (fun _ => (2 * (b + a)) ^ 2) x) ((integrable_const _).add iS) ?_).trans ?_
  · filter_upwards [bd k.mf hy k.left, bd k.mg hz k.right] with x p q
    have n (t) (_ : t ∈ S) : 0 ≤ (A t).indicator (fun _ => (2 * (b + a)) ^ 2) x := indicator_nonneg (fun _ _ => sq_nonneg _) _
    by_cases e : ∃ t ∈ S, x ∈ A t
    · obtain ⟨t, s, e⟩ := e
      refine le_add_of_nonneg_of_le (sq_nonneg _) (le_trans ?_ (Finset.single_le_sum n s))
      rw [indicator_of_mem e]
      exact sq_le_sq' (by linarith) (by linarith)
    · refine le_add_of_le_of_nonneg (sq_le_sq' ?_ ?_) (Finset.sum_nonneg n) <;> by_contra! c
      · obtain ⟨t, s, u, v⟩ := dense (f x) (by linarith) (by linarith)
        exact e ⟨t, s, .inr fun o => o.elim (fun (o : t ≤ f x) => by linarith) fun (o : -t ≤ g x) => by linarith⟩
      · obtain ⟨t, s, u, v⟩ := dense (a - g x) (by linarith) (by linarith)
        exact e ⟨t, s, .inl ⟨show t ≤ f x by linarith, show -t ≤ g x by linarith⟩⟩
  · rw [integral_add (integrable_const _) iS, integral_finsetSum S fun t _ => iA t, ← nsmul_eq_mul]
    refine add_le_add (by simp) (Finset.sum_le_card_nsmul _ _ _ fun t s => ?_)
    rw [integral_indicator_const _ (mA t), smul_eq_mul]
    gcongr
    refine (measureReal_union_le _ _).trans (le_trans ?_ (h t s))
    rw [probReal_compl_eq_one_sub ((mf t).union (mg t)), k.left, k.right, k.both]
    linarith [measureReal_union_add_inter (μ := μ) (s := {x | t ≤ f x}) (mg t)]

end ShtukaTheory.Theta.GaussianFlags
