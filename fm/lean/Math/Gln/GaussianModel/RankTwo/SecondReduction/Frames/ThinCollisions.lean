import Gln.GaussianModel.RankTwo.SecondReduction.Frames.RandomMarkedPoint
import Gln.GaussianModel.RankTwo.Leaf.Columns.Defs

noncomputable section
namespace RankTwoForms.Integers.Frames
open Lattices Filter Topology MeasureTheory Metric
open Congruence.Rows (marked integrable_marked)

variable {f : G → ℝ} {β : Type} [Finite β] {C δ η r : ℝ}

theorem tendsto_norm_mark (T : ℝ) : Tendsto (fun R => (marked R).real {g | ‖mark g‖ < T}) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ((eventually_gt_atTop 0).mono fun R p => le_trans (measureReal_mono fun g h => ?_) (boxLaw_axes (ε := max T 1 / R) p))
    (by simpa using (tendsto_id.const_div_atTop (max T 1)).const_mul axesConst)
  exact ⟨0, Classical.ofNonempty, (Adele.norm_apply_le ..).trans ((norm_le_pi_norm (mark g) 0).trans (by simpa [p.ne'] using Or.inl (le_of_lt h)))⟩

theorem exists_slow {f : ℕ → β → G → ℝ} (le : ∀ j k g, f j k g ≤ C) (h : ∀ᶠ j in atTop, ∀ k, Mostly δ (f j k)) (p : 0 < η) :
    ∃ j : ℝ → ℕ, Monotone j ∧ Tendsto j atTop atTop ∧ ∀ k, Mostly (2 * δ + η) fun g => f (j ‖mark g‖) k g := by
  classical
  obtain ⟨n, h⟩ := eventually_atTop.1 h
  choose e s l using fun j => h (j + n) (by simp)
  choose next lt good using fun (j) (T : ℝ) => ((eventually_ge_atTop (T + 1)).and (eventually_forall_ge_atTop.2 ((eventually_all.2 fun k => (s (j + 1) k).le.and (s (j + 2) k).le).and
    (((tendsto_norm_mark (T + 1)).mul_const |C|).eventually_le_const (u := η) (by simpa))))).exists
  let T (j : ℕ) : ℝ := j.rec 0 next
  have mono : Monotone T := monotone_nat_of_le_succ fun j => le_trans (by simp) (lt j (T j))
  have ge (j : ℕ) : j ≤ T j := j.rec (by simp [T]) fun j h => le_trans (by simpa) (lt j (T j))
  have ex (R : ℝ) : ∃ j, R ≤ T j := ⟨_, (Nat.le_ceil R).trans (ge _)⟩
  obtain ⟨i, gc⟩ : ∃ i : ℝ → ℕ, GaloisConnection i T := 
    ⟨fun R => sInf {j | R ≤ T j}, fun R _ => ⟨fun h => le_trans (Nat.sInf_mem (ex R)) (mono h), fun h => Nat.sInf_le h⟩⟩
  have t : Tendsto i atTop atTop := tendsto_atTop.2 fun j => (eventually_gt_atTop (T j)).mono fun _ h => (gc.lt_iff_lt.2 h).le
  refine ⟨(i · + n), gc.monotone_l.add_const n, (tendsto_add_atTop_nat n).comp t, fun k => ?_⟩
  have z (g) : 0 ≤ min (e (i ‖mark g‖) k g) |C| := le_min ((s ..).nonneg g) (abs_nonneg C)
  refine ⟨fun g => min (e (i ‖mark g‖) k g) |C|, ⟨.min ((measurable_from_prod_countable_left (f := fun x : G × ℕ => e x.2 k x.1) fun j => (s j k).measurable).comp
    (measurable_id.prodMk (gc.monotone_l.measurable.comp (by fun_prop)))) measurable_const, .of_mem fun g => ⟨z g, min_le_right ..⟩, z, ?_⟩,
    fun g => le_min (l ..) ((le ..).trans (le_abs_self C))⟩
  filter_upwards [t.eventually_ge_atTop 2, eventually_ge_atTop 1] with R h o
  obtain ⟨j, h⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨a, b⟩ := good j (T j) R (gc.lt_iff_lt.1 (show j + 1 < i R by omega)).le
  have int (j) := (s j k).integrable R
  have m : MeasurableSet {g : G | ‖mark g‖ < T j + 1} := measurableSet_lt (by fun_prop) measurable_const
  have c := (integrable_const (μ := marked R) |C|).indicator m
  refine (integral_mono_of_nonneg (.of_forall z) (((int (j + 1)).add (int (j + 2))).add c) ((Congruence.Rows.ae_box R).mono fun g m => ?_)).trans ?_
  · have := (s (j + 1) k).nonneg g; have := (s (j + 2) k).nonneg g
    have u := gc.monotone_l (mem_closedBall_zero_iff.1 ((mem_markBall o).1 m.1).2 : ‖mark g‖ ≤ R)
    simp only [Pi.add_apply, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs with v
    · exact min_le_of_right_le (by linarith)
    have v : j < i ‖mark g‖ := gc.lt_iff_lt.2 (by linarith)
    obtain h | h : i ‖mark g‖ = j + 1 ∨ i ‖mark g‖ = j + 2 := by omega
    all_goals exact min_le_of_left_le (by rw [h]; linarith)
  rw [integral_add' ((int _).add (int _)) c, integral_add' (int _) (int _), integral_indicator_const _ m, smul_eq_mul]
  linarith [(a k).1, (a k).2]

theorem exists_tame {t : ℕ → G → ℝ} {σ : G → ℝ} {f : β → G → ℝ} (b : ℝ) (ct : ∀ j, Continuous (t j)) (mem : ∀ j g, t j g ∈ Set.Icc 0 C) (cσ : Continuous σ)
    (leaf : ∀ g (θ : Adele), σ (g * slide θ) = σ g) (r0 : 0 < r) (near : ∀ ε > 0, Mostly ε (σ · - r)) (le : ∃ C, ∀ k g, f k g ≤ C)
    (h : ∀ᶠ j in atTop, ∀ k, Mostly δ fun g => f k g - t j g) (p : 0 < η) : ∃ (j : G → ℕ) (n c : G → ℝ), Tendsto j Leaf.long atTop ∧ Leaf.Column.Tame n ∧
      Leaf.Column.Tame c ∧ (∀ g, σ g * b ≤ σ g * n g + ∫ θ in Adele.cell 1, t (j g) (horo (mark g) θ)) ∧ (∀ᶠ R in atTop, ∫ g, r * n g + c g ∂marked R ≤ r * b + η) ∧
      ∀ k, Mostly (2 * δ + η) fun g => f k g - c g := by
  obtain ⟨B, le⟩ := le
  obtain ⟨j, mono, lim, h⟩ := exists_slow (fun j k g => (sub_le_self _ (mem j g).1).trans (le k g)) h p
  let u (z : Plane × Adele) := t (j ‖z.1‖) (horo z.1 z.2)
  have mu : Measurable u := (measurable_from_prod_countable_left (f := fun x : G × ℕ => t x.2 x.1) fun j => (ct j).measurable).comp
    (measurable_horo.prodMk (mono.measurable.comp (by fun_prop)))
  let c (g) := u (mark g, Angle.lift (angle g))
  let T (g) := ∫ θ in Adele.cell 1, u (mark g, θ)
  have tc : Leaf.Column.Tame c := ⟨by fun_prop, .of_mem fun _ => mem .., by simp [c, angle_mul_slide]⟩
  have iT (g) : T g ∈ Set.Icc 0 C := ⟨integral_nonneg fun _ => (mem ..).1,
    le_of_abs_le (abs_mean_le _ (.of_forall fun _ => (abs_of_nonneg (mem ..).1).trans_le (mem ..).2))⟩
  have mT : Measurable T := mu.stronglyMeasurable.integral_prod_right'.measurable.comp (by fun_prop)
  have C0 := (iT 1).1.trans (iT 1).2
  have tn : Leaf.Column.Tame fun g => b - T g / max (σ g) r := ⟨by fun_prop,
    .sub (.const _) (.of_mem fun g => ⟨div_nonneg (iT g).1 (by positivity), div_le_div₀ C0 (iT g).2 r0 (le_max_right ..)⟩), by simp [T, leaf]⟩
  refine ⟨(j ‖mark ·‖), _, c, lim.comp (tendsto_atTop_mono (fun _ => markLen_le _) tendsto_comap), tn, tc, fun g => ?_, ?_, fun k => ?_⟩
  · have := mul_le_mul_of_nonneg_right (le_max_left (σ g) r) (div_nonneg (iT g).1 (le_max_of_le_right (b := σ g) r0.le))
    rw [mul_div_cancel₀ _ (by positivity)] at this
    change _ ≤ _ + T g; linarith
  · obtain ⟨ε, e, l⟩ := exists_pos_mul_lt p (C / r)
    obtain ⟨e, s, le⟩ := near ε e
    filter_upwards [s.le, eventually_gt_atTop 0] with R small q
    have := isProbability_box (c := 0) q one_pos
    have ic := integrable_marked R c tc.1 tc.2
    have it := integrable_marked R T mT (.of_mem iT)
    have eq : ∫ g, c g ∂marked R = ∫ g, T g ∂marked R := by
      rw [(integral_marked R tc.1 tc.2).2, (integral_marked R mT (.of_mem iT)).2]
      refine integral_congr_ae ((ProbabilityTheory.ae_cond_mem measurableSet_markBall).mono fun y n => ?_)
      simp only [T, c, mark_horo n.1, angle_horo n.1, integral_const, probReal_univ, one_smul]
      exact setIntegral_congr_fun Adele.measurableSet_cell fun θ m => by simp only [Angle.lift_of_mem m]
    have ie := (s.integrable R).const_mul (C / r)
    have ib := integrable_const (μ := marked R) (r * b)
    refine (integral_mono (((integrable_marked R _ tn.1 tn.2).const_mul r).add ic) ((ib.add ie).add (ic.sub it)) fun g => ?_).trans ?_
    · have k : T g / max (σ g) r * (max (σ g) r - r) ≤ C / r * e g := mul_le_mul (div_le_div₀ C0 (iT g).2 r0 (le_max_right ..))
        (by rw [← max_sub_sub_right, sub_self]; exact max_le (le g) (s.nonneg g)) (by simp) (by positivity)
      rw [mul_sub, div_mul_cancel₀ _ (by positivity)] at k
      simp only [Pi.add_apply, Pi.sub_apply]; linarith
    grw [integral_add' (ib.add ie) (ic.sub it), integral_add' ib ie, integral_sub' ic it, eq, integral_const, integral_const_mul, small, l]; simp
  obtain ⟨e, s, le⟩ := h k
  have m : MeasurableSet (angle ⁻¹' Adele.cell 1)ᶜ := (continuous_angle.measurable Adele.measurableSet_cell).compl
  have z : Dense.Small 0 ((angle ⁻¹' Adele.cell 1)ᶜ.indicator fun _ => C) := ⟨measurable_const.indicator m, (Bdd.const C).indicator _,
    Set.indicator_nonneg fun _ _ => C0, .of_forall fun R => (integral_eq_zero_of_ae ((Congruence.Rows.ae_box R).mono fun _ h => Set.indicator_of_notMem (not_not.2 h.2) _)).le⟩
  refine ⟨_, (s.add z).mono (add_zero _).le, fun g => ?_⟩
  by_cases a : angle g ∈ Adele.cell 1
  · simpa only [c, u, Angle.lift_of_mem a, horo_mark] using le_add_of_le_of_nonneg (le g) (z.nonneg g)
  dsimp only; rw [Set.indicator_of_mem (s := (angle ⁻¹' _)ᶜ) a]
  linarith [le g, (mem (j ‖mark g‖) g).2, show 0 ≤ c g from (mem ..).1]

end RankTwoForms.Integers.Frames
