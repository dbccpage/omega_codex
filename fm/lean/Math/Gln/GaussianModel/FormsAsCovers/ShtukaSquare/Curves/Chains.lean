import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Curves.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Height
noncomputable section
namespace FormsAsCovers.Blur.Curves
open Grand Chain 𝔸 Hodge MeasureTheory Set Filter Topology
variable {n : ℕ} {c : Chain n} {K : Set (V n)} {f s ε : ℝ}

structure Legless (c : Chain n) : Prop where
  proper : IsProper c
  first : c.anomaly c.leg = 0
  second : c.mirror.anomaly c.mirror.leg = 0

theorem exists_integral_le {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : ℕ) (φ : Test (Fin n) F) :
    ∃ C, ∀ c : Chain n, HasHeight a c → ∀ μ ≤ whole c, ∫ x, ‖φ x‖ ∂μ ≤ C * height a c :=
  ⟨_, fun _ h _ l => (le_abs_self _).trans (h.abs_le_of_decay (A := φ.seminorm (n + a)) l φ.level_ne_zero one_pos le_rfl
    (fun x z => φ.hasLevel.support (norm_ne_zero_iff.1 z)) fun x => by simpa using φ.le_seminorm (n + a) x)⟩

theorem exists_tail_le (a : ℕ) (k : IsCompact K) : ∃ C, ∀ c : Chain n, HasHeight a c → (tail c).real K ≤ C * height a c := by
  obtain ⟨φ, b⟩ := exists_bump k isOpen_univ (subset_univ _)
  exact (exists_integral_le a φ).imp fun C l c h => le_trans (ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((b.measure_le (h.integrates φ)).trans (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (norm_integral_le_integral_norm (φ ·)))))) (l c h _ tail_le_whole)

theorem restrict_le_tail (h : Legless c) (f) : (c.fwd.green f (edge c)).restrict {0}ᶜ ≤ tail c :=
  Measure.restrict_mono' (((h.proper.ae_eq_zero h.first).filter_mono (ae_mono (c.fwd.green_le_early le_rfl))).mono fun _ k z e => z (k e)) (c.fwd.green_le_early le_rfl)

theorem integral_le_tail (h : Legless c) (φ : Test (Fin n) ℝ) (f) :
    ∫ x, φ x ∂c.fwd.green f (edge c) ≤ (c.fwd.green f (edge c)).real {0} * φ 0 + ∫ x, ‖φ x‖ ∂tail c := by
  rw [← integral_add_compl (measurableSet_singleton 0) (c.fwd.integrable ..), integral_singleton, smul_eq_mul, add_le_add_iff_left]
  exact ((le_abs_self _).trans (norm_integral_le_integral_norm (φ ·))).trans
    (integral_mono_measure (restrict_le_tail h f) (.of_forall fun _ => norm_nonneg _) (h.proper.integrates φ).norm)

theorem exists_last (h : Legless c) (k : IsCompact K) (p : 0 < ε) :
    ∃ f < edge c, (∀ x ∈ c.fwd.stab f, x ∈ K → x = 0) ∧ Sparse c K f ∧ (c.fwd.green f (edge c)).real {0} ≤ (tail c).real K + ε := by
  let Z := {s | edge c ≤ s ∨ ∃ x ∈ c.fwd.stab s, x ∈ K ∧ x ≠ 0}
  have b : BddBelow Z := h.proper.exists_first h.first |>.imp fun s ⟨a, z⟩ t m => le_of_not_ge fun l =>
    m.elim (fun e => (h.proper.atomic_iff.1 a).not_ge (e.trans l)) fun ⟨x, i, _, n⟩ => n (z x (c.stab_mono l i))
  obtain ⟨β, bump⟩ := exists_bump_at (u := (0 : V n)) univ_mem
  obtain ⟨d, q, near⟩ := Metric.continuousAt_iff.1 ((c.continuous_upto β).continuousAt (x := sInf Z)) _ (half_pos p)
  obtain ⟨s, m, le, close⟩ : ∃ s ∈ Z, s ≤ edge c ∧ s < sInf Z + d := by
    obtain ⟨s, m, l⟩ := Real.lt_sInf_add_pos (s := Z) ⟨_, .inl le_rfl⟩ q
    exact (le_total s (edge c)).elim (⟨s, m, ·, l⟩) fun k => ⟨_, .inl le_rfl, le_rfl, k.trans_lt l⟩
  have out : sInf Z - d / 2 ∉ Z := notMem_of_lt_csInf (by linarith) b
  have low := csInf_le b m
  have fs : sInf Z - d / 2 ≤ s := by linarith
  have n₁ := abs_lt.1 (@near (sInf Z - d / 2) (abs_lt.2 ⟨by linarith, by linarith⟩))
  have n₂ := abs_lt.1 (@near s (abs_lt.2 ⟨by linarith, by linarith⟩))
  generalize sInf Z - d / 2 = f at *
  simp only [Z, mem_ofPred, not_or, not_le, not_exists, not_and, not_not] at out
  refine ⟨f, out.1, out.2, fun t => measure_eq_zero_iff_ae_notMem.2 <|
    ((ae_early h.proper.sharp (h.proper.atomic_iff.2 out.1)).filter_mono (ae_mono (c.fwd.green_le_early le_rfl))).mono fun x i j => j.2 (out.2 x i j.1), ?_⟩
  rw [← c.fwd.add fs le, measureReal_add_apply isCompact_singleton.measure_ne_top isCompact_singleton.measure_ne_top, add_comm]
  refine add_le_add ?_ (ENNReal.toReal_le_of_le_ofReal p.le ((bump.measure_le (c.fwd.integrable β f s)).trans
    (ENNReal.ofReal_le_ofReal (by linarith [c.upto_sub fs β]))))
  obtain l | ⟨x, i, j, z⟩ := m
  · simp [c.fwd.eq_zero l]
  have := h.proper.finite_tail
  refine ENNReal.toReal_mono k.measure_ne_top (le_trans ?_ (restrict_le_tail h s K))
  conv_rhs => rw [Measure.restrict_apply k.measurableSet, ← i s (edge c) le_rfl, Measure.map_apply (by fun_prop) (k.measurableSet.inter (by simp))]
  exact measure_mono (by simp [j, z])

theorem exists_translateEnergyLe (a : ℕ) (k : IsCompact K) {φ : Ball.CompactlySupportedFunctions n} (p : φ.Nonneg) (t : Test.IsTest φ) :
    ∃ C, ∀ c : Chain n, Legless c → HasHeight a c → ∀ ε > 0, TranslateEnergyLe c K φ (C * height a c + ε) := by
  obtain ⟨κ, e⟩ : ∃ κ : Test (Fin n) ℝ, ∀ x, φ.cor φ x = κ x :=
    ⟨Test.map Complex.reCLM ((Test.toComplex ⟨φ, t⟩).conv (Test.toComplex (shrink (-1) ⟨φ, t⟩))), fun x => by
      have e (φ ψ : Test (Fin n) ℝ) : (Test.toComplex φ).conv (Test.toComplex ψ) x = (∫ y, φ y * ψ (x - y) : ℝ) := by simp [Test.conv_apply, ← integral_complex_ofReal]
      simp [e, Ball.CompactlySupportedFunctions.cor, Ball.CompactlySupportedFunctions.compactConvolution_apply, shrink_apply]⟩
  have pos (x) : 0 ≤ κ x := e x ▸ p.cor p x
  obtain ⟨C₁, one⟩ := exists_tail_le a k
  obtain ⟨C₂, two⟩ := exists_integral_le a κ
  obtain ⟨C₃, three⟩ := exists_integral_le a ((2 : ℝ) • Test.transform (Test.toComplex κ))
  refine ⟨C₁ * κ 0 + 2 * C₂ + C₃, fun c g h ε q => ?_⟩
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt q (κ 0)
  obtain ⟨f, lt, -, sparse, atom⟩ := exists_last g k pδ
  refine ⟨f, sparse, fun t w => ?_⟩
  simp only [e]
  replace three := three c h _ mirror_le_whole
  let ψ := κ - Test.translate (-w) κ
  have diff (t) : (∫ u, κ u ∂c.fwd.green f t) - ∫ u, κ (w + u) ∂c.fwd.green f t = ∫ u, ψ u ∂c.fwd.green f t :=
    .trans (by simp [add_comm]) (integral_sub (c.fwd.integrable κ ..) (c.fwd.integrable (Test.translate (-w) κ) ..)).symm
  have early {t} (l : t ≤ -edge c.mirror) : ∫ u, ψ u ∂c.fwd.green f t ≤ (C₁ * κ 0 + 2 * C₂) * height a c + ε := by
    rw [← diff]
    refine (sub_le_self _ (integral_nonneg fun _ => pos _)).trans ((integral_mono_measure (c.fwd.green_mono le_rfl l) (.of_forall pos) (c.fwd.integrable ..)).trans ?_)
    rw [← c.fwd.add lt.le h.edge_le, integral_add_measure (c.fwd.integrable ..) (c.fwd.integrable ..)]
    have mid : ∫ x, κ x ∂c.fwd.green (edge c) (-edge c.mirror) ≤ _ := ((le_abs_self _).trans (norm_integral_le_integral_norm (κ ·))).trans (two c h _ middle_le_whole)
    linarith [integral_le_tail g κ f, two c h _ tail_le_whole, mul_le_mul_of_nonneg_right (atom.trans (add_le_add (one c h) le_rfl)) (pos 0)]
  rw [diff]
  obtain l | l := le_total t (-edge c.mirror)
  · linarith [early l, le_trans (a := 0) (by positivity) three]
  rw [← c.fwd.add (lt.le.trans h.edge_le) l, integral_add_measure (c.fwd.integrable ..) (c.fwd.integrable ..)]
  have late := integral_le_tail ⟨g.proper.mirror, g.second, g.first⟩ (Test.mirror ψ) (-t)
  rw [show Test.mirror ψ 0 = 0 by simp [ψ, integral_add_right_eq_self (κ ·)], mul_zero, c.mirror.dual, neg_neg] at late
  refine (add_le_add (early le_rfl) (late.trans (add_le_add le_rfl (le_trans ?_ three)))).trans (by linarith)
  have int (L : ℂ →L[ℝ] ℝ) := h.mirror.integrates (Test.map L ((2 : ℝ) • Test.transform (Test.toComplex κ)))
  refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (Integrable.norm (Integrable.re_im_iff.1
    ⟨int Complex.reCLM, int Complex.imCLM⟩)) (.of_forall fun x => ?_)
  dsimp only [ψ]
  rw [map_sub, Test.sub_apply, Test.mirror_apply, Test.mirror_apply, show Test.toComplex (Test.translate (-w) κ) = Test.translate (-w) (Test.toComplex κ) from rfl, Test.transform_translate]
  exact (norm_sub_le_of_le (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)).trans (by simp; linarith)

theorem exists_deep (a : ℕ) {s} (m : s ∈ deep n) : ∀ᶠ C in atTop, ∀ c : Chain n, Legless c → HasHeight a c → ∀ η > 0, C * height a c ≤ η → (c, η) ∈ s := by
  induction m with
  | univ => simp
  | superset _ l ih => exact ih.mono fun _ h c g k η p q => l (h c g k η p q)
  | inter _ _ i j => exact (i.and j).mono fun _ h c g k η p q => ⟨h.1 c g k η p q, h.2 c g k η p q⟩
  | basic m =>
    obtain ⟨K, φ, ε, k, p, t, q, rfl⟩ := m
    obtain ⟨C, h⟩ := exists_translateEnergyLe a k p t
    refine (eventually_ge_atTop (2 * C / ε)).mono fun D l c g k η pη le => ⟨pη, (h c g k (ε * η / 2) (by positivity)).imp fun _ => And.imp_right fun h t w => (h t w).trans ?_⟩
    have := height_nonneg a c
    linear_combination (ε * le + height a c * (div_le_iff₀ q).1 l) / 2

theorem exists_collides (a : ℕ) (k : IsCompact K) : ∃ C, ∀ c : Chain n, Legless c → HasHeight a c → ∀ R, ∀ τ > 0, τ + C * height a c < shortTime c R →
    ∃ u ∈ box R 1, (∀ j : ℕ, 0 < j → j • u ∉ K) ∧ Collides c K τ u := (exists_tail_le a k).imp fun C bound c g h R τ p long => by
  obtain ⟨ε, q, long⟩ := exists_pos_add_of_lt' long
  obtain ⟨f, lt, none, sparse, atom⟩ := exists_last g k (half_pos q)
  by_contra! no
  have pos : 0 ≤ C * height a c := measureReal_nonneg.trans (bound c h)
  let Z := {t | t ∈ c.times 1 ∧ ∃ x ∈ c.group 1 t, x ≠ 0 ∧ x ∈ box R 1}
  suffices key : ∀ s ∈ Z, ∀ t ∈ Z, t - s ≤ τ + C * height a c + ε / 2 by
    have : shortTime c R ≤ τ + C * height a c + ε / 2 := ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((Real.volume_le_diam Z).trans (Metric.ediam_le_of_forall_dist_le fun s i t j => abs_sub_le_iff.2 ⟨key t j s i, key s i t j⟩))
    linarith
  rintro _ ⟨i, x, m, z, b⟩ _ ⟨j, -⟩
  obtain ⟨s, A, rfl⟩ := c.exists_time i
  obtain ⟨t, B, rfl⟩ := c.exists_time j
  obtain l | l := le_total t s
  · linarith [(c.timed 1).mono.monotoneOn B A l]
  rw [A.group_time 1] at m
  have mono {s s' t t'} (a : s' ≤ s) (b : t ≤ t') : (c.fwd.green s t).real {0} ≤ (c.fwd.green s' t').real {0} :=
    ENNReal.toReal_mono isCompact_singleton.measure_ne_top (c.fwd.green_mono a b _)
  have time : c.time 1 t - c.time 1 s ≤ (c.fwd.green s t).real {0} := ((c.beginsSharp h.sharp).time_sub 1 B l).trans_le <|
    ENNReal.toReal_mono isCompact_singleton.measure_ne_top (measure_mono_ae ((h.ae_green g.first B s).mono fun x e m => e (norm_le_zero_iff.1 m.1)))
  have last := (h.atomic_iff.1 B).le
  obtain l | l := le_total f s
  · linarith [mono l last, bound c h]
  have short : (c.fwd.green s f).real {0} < τ := not_le.1 fun long => no x b (fun j p i => z (by
    simpa [← Nat.cast_smul_eq_nsmul ℚ, p.ne'] using none _ (c.stab_mono l (nsmul_mem m j)) i)) ⟨s, f, m, sparse, long⟩
  have := mono (le_refl s) last
  rw [← c.fwd.add l lt.le, measureReal_add_apply isCompact_singleton.measure_ne_top isCompact_singleton.measure_ne_top] at this
  linarith [bound c h]

end FormsAsCovers.Blur.Curves
