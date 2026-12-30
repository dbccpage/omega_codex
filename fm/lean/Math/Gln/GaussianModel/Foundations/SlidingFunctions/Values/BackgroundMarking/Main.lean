import Gln.GaussianModel.Foundations.SlidingFunctions.Values.BackgroundMarking.Marks

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Build
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
variable {L : Lin} [World L] {Z : Flow} {m : Z → L.SubspaceFlag} {U V : Set Z} {H : Subgroup GalQ} {δ B N ξ ρ : ℝ}

theorem Even.mono (h : Even U δ m) (s : V ⊆ U) : Even V δ m :=
  h.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, fun A k => h.2.2.2 A fun _ a _ b => s (k _ a _ b)⟩

theorem marking_mono (h : IsMarking B ξ m) (l : B ≤ N) (k : ξ ≤ ρ) : IsMarking N ρ m :=
  ⟨h.1, h.2, h.3, fun ζ => (h.4 ζ).mono l, fun n => (h.5 n).trans k⟩

theorem exists_lusin {α : Type*} [MetricSpace α] {f : Z → α} (h : StronglyMeasurable f) (μ : Measure Z) [IsFiniteMeasure μ] (p : 0 < δ) :
    ∃ K : Z → Prop, Nearly μ δ K ∧ ∀ᶠ r in 𝓝[>] 0, ∀ z z', K z → K z' → dist z z' < r → dist (f z) (f z') ≤ δ := by
  obtain ⟨n, a⟩ := ((tendstoInMeasure_iff_measureReal_dist.1 (tendstoInMeasure_of_tendsto_ae (μ := μ) (fun n => (h.approx n).aestronglyMeasurable)
    (.of_forall h.tendsto_approx)) _ (half_pos p)).eventually_le_const (half_pos p)).exists
  generalize h.approx n = g at a
  replace a : Nearly μ (δ / 2) fun z => dist (g z) (f z) < δ / 2 := by simpa [Nearly] using a
  choose K s k l using fun v => (g.measurableSet_fiber v).exists_isCompact_sdiff_lt (measure_ne_top μ _) (ε := .ofReal (δ / 2 / (g.range.card + 1))) (by positivity)
  refine ⟨_, (a.and (Nearly.all (P := fun v z => z ∉ g ⁻¹' {v} \ K v) (ε := δ / 2 / (g.range.card + 1)) g.range fun v _ => (Nearly.iff_le (by positivity)).2
    (by simpa only [not_not, ofPred_mem_eq] using (l v).le))).le (by field_simp; linarith), ?_⟩
  have : ∀ᶠ r in 𝓝[>] 0, ∀ v ∈ g.range, ∀ u ∈ g.range, v ≠ u → ∀ z ∈ K v, ∀ z' ∈ K u, ¬dist z z' < r := by
    simp only [eventually_all_finset, eventually_imp_distrib_left]; intro v _ u _ e
    obtain ⟨r, p, d⟩ := (((disjoint_singleton.2 e).preimage g).mono (s v) (s u)).exists_thickenings (k v) (k u).isClosed
    filter_upwards [Ioc_mem_nhdsGT p] with _ l z a z' b c
    exact disjoint_left.1 d (Metric.self_subset_thickening p _ a) (Metric.mem_thickening_iff.2 ⟨_, b, c.trans_le l.2⟩)
  refine this.mono fun r far z z' a b c => ?_
  have e : g z = g z' := by_contra fun n => far _ (g.mem_range_self z) _ (g.mem_range_self z') n z (by simpa using a.2 _ (g.mem_range_self z)) z'
    (by simpa using b.2 _ (g.mem_range_self z')) c
  linarith [e ▸ a.1, b.1, dist_triangle_left (f z) (f z') (g z')]

theorem exists_even (h : IsMarking N ρ m) (l : 1 ≤ N) (r : 0 ≤ ρ) (p : 0 < δ) : ∃ U ∈ 𝓝 1, Even U δ m := by
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt p (2 * (ρ + 1) + 2 * N)
  set S := Z.pos ⁻¹' Icc (-(ρ + 1)) (ρ + 1)
  have mS : MeasurableSet S := Z.measurable_pos measurableSet_Icc
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 (Z.isCompact_setOf_pos_mem_Icc _ _).measure_ne_top
  obtain ⟨K, a, b⟩ := exists_lusin h.measurable (volume.restrict S) η0
  obtain ⟨E, mE, lE, out⟩ := a.exists_set
  obtain ⟨d, near, d0, d1⟩ := (b.and (Ioc_mem_nhdsGT one_pos)).exists
  have i := (integrable_const (μ := volume.restrict S) (2 * N)).indicator mE
  have n : 0 ≤ S.indicator fun ζ => η + E.indicator (fun _ => 2 * N) ζ :=
    indicator_nonneg fun _ _ => add_nonneg η0.le (indicator_nonneg (fun _ _ => by positivity) _)
  refine ⟨_, Metric.ball_mem_nhds 1 d0, _, n, (integrable_indicator_iff mS).2 ((integrable_const η).add i), ?_, fun A k => ?_⟩
  · have := (integrable_and_integral_slab (Z := Z) (by positivity : 0 ≤ ρ + 1) η).2
    rw [constIndicatorProfile, integral_indicator mS] at this
    grw [integral_indicator mS, integral_add (integrable_const η) i, this, integral_indicator_const _ mE, smul_eq_mul, lE]; linarith
  replace k {ζ ζ'} (a : ζ ∈ A) (b : ζ' ∈ A) : dist ζ' ζ < d := by simpa [← dist_mul_left ζ (ζ⁻¹ * ζ')] using k ζ a ζ' b
  obtain rfl | ne := A.eq_empty_or_nonempty
  · simp
  obtain ⟨z, a, best⟩ : ∃ z ∈ A, ∀ ζ ∈ A, K ζ → K z := by
    by_cases e : ∃ z ∈ A, K z; exacts [e.imp fun _ k => ⟨k.1, fun _ _ _ => k.2⟩, ne.imp fun _ k => ⟨k, fun ζ a b => (e ⟨ζ, a, b⟩).elim⟩]
  refine ⟨z, fun ζ b => ?_⟩
  by_cases s : ζ ∈ S
  · by_cases e : ζ ∈ E <;> simp only [indicator_of_mem, indicator_of_notMem, s, e, not_false_iff, add_zero]
    · have := d2_triangle (m z) 0 (m ζ); rw [d2_comm 0, d2_zero, d2_zero] at this; linarith [(h.moment z).norm_le l, (h.moment ζ).norm_le l]
    · exact near z ζ (best ζ b (out ζ e)) (out ζ e) (k b a)
  have := (Z.abs_pos_sub_le z ζ).trans ((k b a).le.trans d1)
  rw [mem_preimage] at s
  rw [not_not.1 (mt (h.support (ζ := z)) (by clear * - this s; grind)), not_not.1 (mt (h.support (ζ := ζ)) (by clear * - s; grind)), d2_self]; exact n ζ

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {T : Tower D Z}

theorem even_of_steady (h : T.Steady U H δ m) (o : 1 ∈ U) (s : ∀ u ∈ V, ∃ a ∈ U, T.galois a ∈ H ∧ ∀ ζ, m (ζ * u) = m (ζ * a)) : Even V δ m :=
  h.imp fun _ ⟨i, l, k⟩ => ⟨fun ζ => (d2_nonneg ..).trans (k ζ 1 o (by simp)), i, l, fun A d => A.eq_empty_or_nonempty.elim (by simp +contextual)
    (Exists.imp fun z a ζ b => let ⟨_, x, y, e⟩ := s _ (d ζ b z a); by simpa [← e] using k ζ _ x y)⟩

theorem eventually_pow_le (k : ℕ) : ∀ᶠ j : ℝ in atTop, j ^ k ≤ exp j :=
  (isLittleO_pow_exp_atTop (n := k)).eventuallyLE.mono fun _ h => (le_abs_self _).trans (h.trans (abs_exp _).le)

theorem eventually_sizes {b ε : ℝ} {w : ℕ} (l : 4 ≤ N) (r : 0 ≤ ρ) (k : N ^ 3 * (8 * ρ + 4) ≤ b) (h : 4 * b ≤ w) (e : ε ∈ Ioc 0 (1 / 10000)) :
    ∀ᶠ j : ℕ in atTop, Sizes N ρ b w ε j j := by
  filter_upwards [eventually_cast_ge ((w / ε) ^ 80), eventually_cast_ge (exp ρ), eventually_cast_ge 1, (eventually_pow_le 300).natCast_atTop] with j a b c d
  exact ⟨l, r, k, h, e, a, b, c, le_rfl, d⟩

instance hasProbes_of_averaging [Averaging L] [HasCurves T] : HasPreliminaryModels T where
  fine a := by
    obtain ⟨Z₁, q, triv, cov⟩ := exists_trivial T
    refine ⟨(a + 2) * 3 + 2, fun c big e pos => ⟨(c + e) * 80 * 100, ?_⟩⟩
    filter_upwards [((tendsto_pow_atTop (n := (c + e) * 80) (by positivity)).eventually cov).natCast_atTop, eventually_cast_ge 10000,
      (eventually_pow_le ((c + e) * 80 * 300)).natCast_atTop, (tendsto_sqrt_atTop.eventually (eventually_pow_le (2 * (a + 2)))).natCast_atTop]
      with j cov l x y H m f S cS
    have one : (1 : ℝ) ≤ j := by linarith
    have lg := log_le_self j.cast_nonneg
    have le := le_self_pow₀ (n := (c + e) * 80) one (by positivity)
    rw [← Nat.cast_pow] at cov; rw [pow_mul, sq_sqrt j.cast_nonneg] at y
    refine (Cover.exists_background_marking (N := j ^ (a + 2)) (ρ := log j) (b := j ^ ((a + 2) * 3 + 2)) (w := j ^ c) (ε := ((j : ℝ) ^ e)⁻¹) (j := j) (x := 1) (y := 0)
      (η := ((j : ℝ) ^ a)⁻¹) (cov _ (by positivity)) ⟨?_, by positivity, ?_, ?_, ⟨by positivity, ?_⟩, by simp [pow_mul, pow_add],
        by simpa [exp_log (one_pos.trans_le one)], one, by simpa, by simpa [← pow_mul]⟩ f.tame (marking_mono f.1 (le_self_pow₀ one (by positivity)) le_rfl)
      (even_of_steady f.steady (by simp [exp_nonneg]) fun u k => ⟨u, k.2.1, k.2.2, fun _ => rfl⟩) (by simp) ?_ cS).imp fun κ k t => ?_
    · linarith [le_self_pow₀ (n := a + 2) one (by positivity)]
    · rw [pow_add _ (_ * 3), pow_mul]; gcongr; nlinarith only [l, lg]
    · grw [Nat.cast_pow, ← pow_le_pow_right₀ one big.nat_succ_le, pow_succ' _ (_ + 2)]; gcongr; linarith
    · grw [← le_self_pow₀ one pos.ne', ← l]; norm_num
    · grw [exp_neg, ← y, lg, pow_add]; field_simp; nlinarith only [l]
    obtain ⟨Y, r, A, p, ⟨e1, e2, e3, e4, -⟩, good, tiles⟩ := k t
    exact ⟨Y, r, A, p, e1, e2, e3, by simp [e4, pow_mul], tiles triv, fun p l => good p l fun u m => triv u (T.pos_inertia p u m)⟩
  steady B η p := by
    obtain ⟨N, N4, NB, Nη⟩ := ((eventually_cast_ge 4).and ((eventually_cast_ge B).and (eventually_cast_ge (16 / η)))).exists
    refine ⟨N ^ 3 * 8, η / 8, by positivity, fun w hw ε hε U n => ⟨100, by norm_num, ?_⟩⟩
    replace hw : 4 * ((N ^ 3 * 8 : ℕ) : ℝ) ≤ w := mod_cast hw
    have ν : 0 < ((ε / w) ^ 20) ^ 4 := by have := hε.1; have : (0 : ℝ) < w := lt_of_lt_of_le (by push_cast; positivity) hw; positivity
    obtain ⟨Z₁, q, W, lie, -, cov⟩ := exists_cover T ⊥ (by simp) bot_le n ν
    choose Y r V _ kill covs using fun p => have := T.normal p; exists_cover T (T.inertia p) (T.isClosed_inertia p) (T.pos_inertia p) n ν
    filter_upwards [eventually_sizes (ρ := 1 / 2) N4 (by norm_num) (by norm_num) hw hε, cov.natCast_atTop,
      (eventually_cofinite.1 (eventually_good T q lie)).eventually_all.2 fun p _ => (covs p).natCast_atTop] with j s cov covs H m tame h st t S p cS
    have hη : 4 * (η / 8 + (2 * (1 / 2) + 1) / N) ≤ η := by grw [← Nη]; field_simp; norm_num
    have hole (ζ) (k : -Z.pos ζ ∈ Icc (-2) (-1)) : m ζ = 0 := by_contra fun n => by linarith [le_of_abs_le (h.support n), k.2]
    replace h := marking_mono h NB le_rfl
    by_cases c : (¬∀ u ∈ T.inertia p, q u = 1) ∧ inertia p ≤ H ∧ ∀ u ∈ T.inertia p, ∀ ζ, m (ζ * u) = m ζ
    · obtain ⟨κ, k⟩ := (covs p c.1).1.exists_background_marking s tame h (even_of_steady st (mem_of_mem_nhds n) fun u k => ((covs p c.1).2 u k.1 k.2.1).imp fun a ⟨x, y⟩ =>
        ⟨x, by simpa [H.mul_mem_cancel_right k.2.2] using c.2.1 (T.galois_inertia p _ y), fun ζ => by simpa [mul_assoc] using c.2.2 _ y (ζ * a)⟩) hole hη cS
      obtain ⟨_, _, A, P, ⟨e1, e2, e3, e4, e5⟩, good, -⟩ := k t
      exact ⟨κ, _, _, A, P, e1, e2, e3, e4, e5, fun l _ => good p l (kill p)⟩
    · obtain ⟨κ, k⟩ := cov.1.exists_background_marking s tame h (even_of_steady st (mem_of_mem_nhds n) fun u k => (cov.2 u k.1 k.2.1).imp fun a ⟨x, y⟩ => by
        obtain rfl := inv_mul_eq_one.1 y; exact ⟨x, k.2.2, fun _ => rfl⟩) hole hη cS
      obtain ⟨_, _, A, P, ⟨e1, e2, e3, e4, e5⟩, good, -⟩ := k t
      exact ⟨κ, _, _, A, P, e1, e2, e3, e4, e5, fun l i => good p l (by_contra fun n => c ⟨n, l, i⟩)⟩
  fixed {B ξ m x y} h hole η p := by
    obtain ⟨N, N4, NB, Nη⟩ := ((eventually_ge_atTop 4).and ((eventually_ge_atTop B).and (eventually_ge_atTop (8 * (2 * |ξ| + 1) / η)))).exists
    replace h := marking_mono h NB (le_abs_self ξ)
    refine ⟨N ^ 3 * (8 * |ξ| + 4), fun ε hε S cS => ?_⟩
    obtain ⟨w, hw⟩ := exists_nat_ge (4 * (N ^ 3 * (8 * |ξ| + 4)))
    have ν : 0 < ((ε / w) ^ 20) ^ 4 := by have := hε.1; have : (0 : ℝ) < w := lt_of_lt_of_le (by positivity) hw; positivity
    obtain ⟨U, n, ev⟩ := exists_even h (by linarith) (abs_nonneg ξ) (by positivity : 0 < η / 8)
    obtain ⟨Z₁, q, W, -, -, cov⟩ := exists_cover T ⊥ (by simp) bot_le n ν
    have nf : NumberField (⊥ : IntermediateField ℚ Qbar) := ⟨⟩
    obtain ⟨j, s, cov, g⟩ := ((eventually_sizes N4 (abs_nonneg ξ) le_rfl hw hε).and
      (cov.natCast_atTop.and (eventually_cast_ge (genus (⊥ : IntermediateField ℚ Qbar))))).exists
    obtain ⟨κ, k⟩ := cov.1.exists_background_marking (η := η) s ⟨⊥, nf, isGalois_bot, IntermediateField.fixingSubgroup_bot, g, by simp⟩ h
      (ev.mono fun u k => let ⟨_, x, y⟩ := cov.2 u k.1 k.2.1; inv_mul_eq_one.1 y ▸ x) hole (by grw [← Nη]; field_simp; norm_num) cS
    exact ⟨κ, _, fun t => let ⟨_, _, A, P, ⟨e1, _, e3, e4, e5⟩, _⟩ := k t; ⟨_, _, A, P, e4, e1, e3, e5⟩⟩

end GaussianFoundations.SlidingFunctions.Cells.Build
