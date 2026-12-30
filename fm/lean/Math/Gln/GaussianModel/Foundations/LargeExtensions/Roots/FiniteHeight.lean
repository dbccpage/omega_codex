import Gln.GaussianModel.Foundations.LargeExtensions.Roots.ConstantSummands
import Gln.GaussianModel.Foundations.Galois.Label.DirectIntegral
import Gln.GaussianModel.Foundations.Sites.Words
import Gln.GaussianModel.Foundations.Slopes.TensorSlopes02

noncomputable section
namespace GaussianFoundations.Roots
open Lin.Sub Galois MeasureTheory Topology Set
open Filter hiding map comap
variable {L Ω : Lin} [World L] {G : Type} {T : Set Site}

theorem ae_frequently_le {h : ℕ → ℕ → ℝ} {C : ℝ} (p : ∀ m r, 0 ≤ h m r) (H : ∀ m, ∑ r ∈ .range m, h m r ≤ m * C) :
    ∀ᵐ s : ℝ, s ∈ Ioo 0 1 → ∃ C, ∃ᶠ m : ℕ in atTop, h m ⌊s * m⌋₊ ≤ C := by
  have k (m : ℕ) : Measurable fun s : ℝ => ENNReal.ofReal (h m ⌊s * m⌋₊) := by fun_prop
  have b : ∀ m > 0, ∫⁻ s : ℝ in Ioo 0 1, .ofReal (h m ⌊s * m⌋₊) ≤ .ofReal C := fun m m0 => by
    have m0 : (0 : ℝ) < m := by positivity
    calc _ ≤ ∫⁻ s : ℝ, ∑ r ∈ .range m, (Icc (r / m : ℝ) ((r + 1) / m)).indicator (fun _ => .ofReal (h m r)) s := by
          refine (setLIntegral_mono' measurableSet_Ioo fun s ⟨a, b⟩ => ?_).trans (setLIntegral_le_lintegral ..)
          refine le_trans ?_ (Finset.single_le_sum (a := ⌊s * m⌋₊) (by simp) (Finset.mem_range.2 ((Nat.floor_lt (by positivity)).2 (by nlinarith))))
          rw [indicator_of_mem]
          exact ⟨(div_le_iff₀ m0).2 (Nat.floor_le (by positivity)), (le_div_iff₀ m0).2 (Nat.lt_floor_add_one _).le⟩
      _ ≤ _ := by
          rw [lintegral_finsetSum _ fun _ _ => measurable_const.indicator measurableSet_Icc]
          simp only [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (p ..), ← sub_div, add_sub_cancel_left, mul_one_div]
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => div_nonneg (p ..) m0.le, ← Finset.sum_div]
          exact ENNReal.ofReal_le_ofReal ((div_le_iff₀' m0).2 (H m))
  have := ae_lt_top (.liminf k) (((lintegral_liminf_le k).trans
    (liminf_le_of_frequently_le' ((eventually_gt_atTop 0).mono b).frequently)).trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 this] with s l m
  obtain ⟨n, l⟩ := ENNReal.exists_nat_gt (l m).ne
  exact ⟨n, (frequently_lt_of_liminf_lt (h := l)).mono fun m l => by simpa using l.le⟩

theorem exists_finiteHeight_event [Tensor Ω] [Complete Ω] [MeasurableSpace G] {u : Label Ω G} {j : SitedFieldEmbedding L Ω} {X : L.Sub Unit} {A R}
    (h : u.HasIntegral A (j X)) (b : Bdl X) (cT : T.Countable) (cR : R.Countable) (d : Disjoint T R) (o : u.In (On T)) (a : ∀ t, On R (A t))
    {p q : ℝ} (p0 : 0 ≤ p) (l : p < q) (q1 : q ≤ 1) : ∃ s ∈ Ioo p q, ∃ Z, Bdl Z ∧ j Z = u {t | s < rk (A t)} := by
  obtain ⟨g, c, -⟩ := exists_copies ℕ cT cR cT d
  have r := (continuous_rk.comp_stronglyMeasurable h.measurable).measurable
  have b' m k : Bdl (sorted (fun i => perm (g i) X) m k) := Bdl.sorted (by simp [b])
  have fat := ae_frequently_le (C := ht X) (fun m k => ht_nonneg (b' m (k + 1))) fun m =>
    (sum_sorted_le (Bdl ·) ht Bdl.sup Bdl.inf ht_sup_add_inf (by simp [b])).trans (by simp [ht_perm _ b])
  obtain ⟨s, ⟨fat, null⟩, m⟩ := (Measure.dense_of_ae (fat.and ((Measure.countable_meas_level_set_pos (μ := u.law) r).ae_notMem volume))).exists_between l
  have s0 := p0.trans_lt m.1
  obtain ⟨C, fat⟩ := fat ⟨s0, m.2.trans_le q1⟩
  suffices t : Tendsto (fun m : ℕ => j (sorted (fun i => perm (g i) X) m (⌊s * m⌋₊ + 1))) atTop (𝓝 (u {t | s < rk (A t)})) by
    obtain ⟨Z, z, e⟩ := (j.isometry.isClosedEmbedding.isClosedMap _ (Degrees.closed C)).mem_of_frequently_of_tendsto
      (fat.mono fun m l => ⟨_, ⟨b' .., l⟩, rfl⟩) t
    exact ⟨s, m, Z, z.1, e⟩
  have k := Label.HasIntegral.sorted (u := u) (A := fun t i => perm (g i) (A t)) fun i => o.fixed (c.fix i) ▸ h.copy (g i)
  have e := u.hasIntegral_event (ι := Unit) (measurableSet_lt (measurable_const (a := s)) r)
  rw [pow_unit] at e; rw [tendsto_iff_dist_tendsto_zero, ← integral_zero G ℝ (μ := u.law)]
  simp only [Hom.map_sorted, j.map_perm, (k _ _).dist_eq e]
  refine tendsto_integral_of_dominated_convergence 1 (fun _ => ((k _ _).measurable.dist e.measurable).aestronglyMeasurable) (integrable_const _)
    (fun _ => .of_forall fun _ => by simpa using dist_le_card (L := Ω) (ι := Unit) _ _) ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (nonpos_iff_eq_zero.1 (not_lt.1 null))] with t n
  obtain n | n := lt_or_gt_of_ne n
  · simpa [n.not_gt, dist_eq_rk, c.rk_sorted (a t)] using tendsto_binTail_zero (rk_nonneg _) (rk_le_one _) (k := fun m => ⌊s * m⌋₊ + 1) n
      (.of_forall fun m => by simpa using (Nat.lt_floor_add_one _).le)
  · simpa [n, dist_eq_rk, c.rk_sorted (a t)] using (tendsto_binTail_one (rk_nonneg _) (rk_le_one _) (k := fun m => ⌊s * m⌋₊ + 1) n
      (.of_forall fun m => by simpa using Nat.floor_le (by positivity))).const_sub 1

theorem exists_neutral_le {Z : L.Sub Unit} {c : G → Cut L} {Y : G → L.Sub Unit} {F : Finset G} (z : Bdl Z) (n : Z ≠ ⊥) (o : On T Z)
    (y : ∀ i, Bdl (Y i)) (o' : ∀ i, On Tᶜ (Y i)) (s : ∀ i, (c i).Splits Z) (s' : ∀ i k, (c i).Splits (c k).E')
    (cover : (F.inf fun i => (c i).E') = ⊥) (l : ∀ i, (c i).part Z ≤ Y i) : ∃ i R, Neutral R ∧ R ≤ Y i ∧ R ≠ ⊥ := by
  have p := isSubbundlePair_bot z; have q i := isSubbundlePair_bot (y i)
  suffices h : ∀ a < 0, (F.sup fun i => step ⊥ (Y i) a) = ⊤ by
    have := tendsto_nhds_unique_of_eventuallyEq (Tendsto.finset_sup_nhds_apply (s := F) fun i _ =>
      (tendsto_step (q i) 0).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)) tendsto_const_nhds (eventually_nhdsWithin_of_forall h)
    by_contra! h
    have e i := h i _ (neutral_iff_le.2 ⟨bundle_step (q i) 0, by simpa using ht_step_le_left (q i) 0⟩) (step_le (q i) 0)
    simpa [e] using congrArg rk this
  intro a a0
  obtain ⟨t, e, n⟩ : ∃ t, step ⊥ Z t = ⊥ ∧ step ⊥ Z (t + a / 2) ≠ ⊥ := by
    contrapose! n
    refine tendsto_nhds_unique ((tendsto_step_atBot p).comp (tendsto_atBot_add_const_left _ 1
      (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (by linarith : a / 2 < 0)))) (tendsto_const_nhds.congr fun k => ?_)
    induction k with
    | zero => exact (step_eq_left p (slopesLe_bot Z) (by simp)).symm
    | succ k ih => simpa [add_mul, add_assoc] using (n _ ih.symm).symm
  have le := (e ▸ slopesLe_step p t).sub (step_le p (t + a / 2))
  have ge := slopesGe_step p (t + a / 2); have x := bundle_step p (t + a / 2); have sub := step_le p (t + a / 2)
  replace o := on_step p (On T).bot o (t + a / 2)
  replace s i : (c i).Splits (step ⊥ Z (t + a / 2)) := Cut.Splits.bot.step (s i) p _
  generalize step ⊥ Z (t + a / 2) = X at *
  have r i := on_step (q i) (On _).bot (o' i) a
  have part i : (c i).part X ≤ step ⊥ (Y i) a := by
    have h := (twisted_slopes_add_pow_of_indep 0 (subquotient_step_right (q i) a) (isSubbundlePair_bot x) (On.indep_compl ((On T).prod (On T).bot o) ((On _).prod (r i) (o' i))).symm)
    have k : SlopesGe 0 ⊥ ((c i).part X) (t + a / 2) := fun V v _ l => by
      have e : (c i).part V = V := inf_eq_left.2 (l.trans inf_le_right)
      have := ge _ (Bdl.sup ((c i).bundle_part v) ((c i).symm.bundle_part x)) bot_le (sup_le (inf_le_of_left_le (l.trans inf_le_left)) inf_le_left)
      have d := (c i).le_deg_sup 0 v x
      rw [Cut.rk_sup] at this; rw [e] at this d
      rw [(s i).rk_eq, (s i).deg_eq 0 x] at this; linarith
    exact (k.le_of_slopesLe (h.le (slopesLe_step (q i) a) le) (by linarith) (isSubbundlePair_bot ((c i).bundle_part x)) h.pair bot_le
      (le_inf (((c i).mono sub).trans (l i)) (by simp [Cut.part]))).trans (by simp)
  have all (F : Finset G) : X ≤ (F.sup fun i => step ⊥ (Y i) a) ⊔ X ⊓ F.inf (fun i => (c i).E') ∧ ∀ i, (c i).Splits (X ⊓ F.inf fun i => (c i).E') := by
    induction F using Finset.cons_induction with
    | empty => simpa using s
    | cons k F _ ih =>
      rw [Finset.sup_cons, Finset.inf_cons, inf_left_comm]
      refine ⟨ih.1.trans (sup_le (le_sup_of_le_left le_sup_right) ((ih.2 k).trans (sup_le_sup ?_ ?_))), fun i => (s' i k).inf (ih.2 i)⟩
      · exact le_sup_of_le_left (((c k).mono inf_le_left).trans (part k))
      · rw [Cut.part, pow_unit, inf_comm]; rfl
  have i : Indep (F.sup fun i => step ⊥ (Y i) a) X := (On.indep_compl o ((On _).finsetSup fun i _ => r i)).symm
  exact top_unique ((inf_pow_le_iff .top_left i n).1 (by simpa [cover] using (all F).1))

end GaussianFoundations.Roots
