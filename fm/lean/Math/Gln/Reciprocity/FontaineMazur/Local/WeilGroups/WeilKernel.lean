import Gln.Reciprocity.FontaineMazur.Local.Tower
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.InvariantMeasure
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.ExplicitFormulaMeasure
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.SubfieldPairing

noncomputable section

open MeasureTheory Real Set Filter Topology Metric Module NumberField
open scoped ENNReal

namespace FontaineMazurTheory.Local

open Groups Zeros

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {A : Set (Pt K)} {s : Set ℝ} {D : ℝ → ℝ}

def rectangle (s : Set ℝ) (S : Set K) : Set (Pt K) := {φ | φ.u ∈ s ∧ φ.sheet ∈ S}

omit [Group K] [TowerGroup K] in
@[simp] theorem mem_rectangle {S : Set K} {φ : Pt K} : φ ∈ rectangle s S ↔ φ.u ∈ s ∧ φ.sheet ∈ S := .rfl

omit [Group K] [TowerGroup K] in
@[gcongr] theorem rectangle_mono {s' : Set ℝ} {S S' : Set K} (h : s ⊆ s') (k : S ⊆ S') : rectangle s S ⊆ rectangle s' S' :=
  fun _ m => ⟨h m.1, k m.2⟩

theorem measurableSet_rectangle {S : Set K} (hs : MeasurableSet s) (hS : MeasurableSet S) : MeasurableSet (rectangle s S) :=
  (TowerGroup.continuous_u.measurable hs).inter (TowerGroup.continuous_sheet.measurable hS)

theorem isAway_rectangle {S : Set K} (hs : IsCompact s) (hS : IsClosed S) (off : 0 ∈ s → 1 ∉ S) : IsAway (rectangle s S) :=
  ⟨(TowerGroup.isometryProd (K := K)).toHomeomorph.isCompact_preimage.2 (hs.prod hS.isCompact), fun h => off h.1 h.2⟩

namespace Sites

variable (T : Sites K Λ)

theorem measurable_kernel_apply (h : MeasurableSet A) : Measurable fun v => T.kernel v A :=
  (Measure.measurable_coe h).comp T.measurable_kernel

theorem total_apply (h : MeasurableSet A) : T.total A = ∫⁻ v, T.kernel v A :=
  Measure.bind_apply h T.measurable_kernel.aemeasurable

theorem ae_ae_of_total {P : Pt K → Prop} (h : ∀ᵐ φ ∂T.total, P φ) : ∀ᵐ v, ∀ᵐ φ ∂T.kernel v, P φ :=
  Measure.ae_ae_of_ae_bind T.measurable_kernel.aemeasurable h

theorem lintegral_total {f : Pt K → ℝ} (h : IsOff f) :
    ∫⁻ φ, .ofReal (f φ) ∂T.total = .ofReal (∫ v, ∫ φ, f φ ∂T.kernel v) := by
  rw [total, Measure.lintegral_bind T.measurable_kernel.aemeasurable h.continuous.measurable.ennreal_ofReal.aemeasurable,
    ofReal_integral_eq_lintegral_ofReal (T.integrable_kernel h) (.of_forall fun _ => integral_nonneg h.nonneg)]
  exact lintegral_congr fun v =>
    (ofReal_integral_eq_lintegral_ofReal ((T.isLocalKernel v).integrable_of_isOff h) (.of_forall h.nonneg)).symm

theorem total_ne_top (h : IsAway A) : T.total A ≠ ⊤ := by
  obtain ⟨m, off⟩ := (eventually_isOff_lipschitzCutoff h).exists
  refine ne_top_of_le_ne_top ((T.lintegral_total (off (f := fun _ => 1) continuous_const fun _ => zero_le_one)).trans_ne
    ENNReal.ofReal_ne_top) ?_
  rw [← lintegral_indicator_one h.measurableSet]
  exact lintegral_mono (indicator_le fun φ mem => by simp [lipschitzCutoff_of_mem mem])

def frequencies (S : Set K) : Measure ℝ := (T.total.restrict (Pt.sheet ⁻¹' S)).map Pt.u

theorem frequencies_apply (S : Set K) (hs : MeasurableSet s) : T.frequencies S s = T.total (rectangle s S) := by
  rw [frequencies, Measure.map_apply TowerGroup.continuous_u.measurable hs,
    Measure.restrict_apply (TowerGroup.continuous_u.measurable hs)]
  rfl

variable {T} {K' : Type} [Group K'] [SheetGroup K'] [Finite K'] {law : Cover.FrobeniusLaw K'} {pr : K →* K'}
  {V : Cover.Places T.primes law} {Q : Cover.Form K'} (h : T.IsCover G pr V Q) {S : Set K'}
include h

theorem IsCover.lintegral_frequencies (hD : Weil.IsTest D) (nonneg : 0 ≤ D) (off : 0 ∈ tsupport D → 1 ∉ S) :
    ∫⁻ t, .ofReal (D t) ∂T.frequencies (pr ⁻¹' S) ≤ .ofReal (atOne Q (S.indicator 1) D) := by
  have closed := (isClosed_discrete S).preimage h.continuous
  have cont := hD.contDiff.continuous
  have pos : 0 ≤ outer D (S.indicator 1) := fun x => mul_nonneg (nonneg _) (indicator_nonneg (by simp) _)
  have support (x : Pt K') (ne : outer D (S.indicator 1) x ≠ 0) : x.u ∈ tsupport D ∧ x.sheet ∈ S :=
    ⟨subset_tsupport D (left_ne_zero_of_mul ne), mem_of_indicator_ne_zero (right_ne_zero_of_mul ne)⟩
  have below := closure_minimal (s := Function.support (outer D (S.indicator 1))) support
    (((isClosed_tsupport D).preimage Pt.continuous_u).inter ((isClosed_discrete S).preimage Pt.continuous_sheet))
  have away := isAway_rectangle hD.hasCompactSupport closed (by simpa using off)
  have above : tsupport (fun φ => outer D (S.indicator 1) (project pr φ)) ⊆ rectangle (tsupport D) (pr ⁻¹' S) :=
    closure_minimal (fun φ => support (project pr φ)) away.1.isClosed
  refine le_of_eq_of_le ?_ (ENNReal.ofReal_le_ofReal
    (h.total_le ⟨isTest_outer hD (.of_finite _), pos⟩ fun m => off (below m).1 (below m).2))
  rw [← T.lintegral_total (f := fun φ => outer D (S.indicator 1) (project pr φ)) ⟨fun _ => pos _,
      (cont.comp TowerGroup.continuous_u).mul ((continuous_of_discreteTopology (f := S.indicator (1 : K' → ℝ))).comp
        (h.continuous.comp TowerGroup.continuous_sheet)),
      away.1.of_isClosed_subset (isClosed_tsupport _) above, fun m => away.2 (above m)⟩,
    frequencies, lintegral_map (by fun_prop) TowerGroup.continuous_u.measurable,
    ← lintegral_indicator (closed.preimage TowerGroup.continuous_sheet).measurableSet]
  exact lintegral_congr fun φ => by by_cases mem : pr φ.sheet ∈ S <;> simp [outer, mem]

theorem IsCover.total_le_terms {f ν} (terms : HasTerms f ν) (eq : ∀ D, Weil.IsTest D → atOne Q (S.indicator 1) D = f D)
    (hs : MeasurableSet s) (sub : s ⊆ Ioi 0) : T.total (rectangle s (pr ⁻¹' S)) ≤ ν s := by
  rw [← T.frequencies_apply _ hs]
  exact terms.measure_le (fun D hD nonneg sub =>
    eq D hD ▸ h.lintegral_frequencies hD nonneg fun m => (lt_irrefl (0 : ℝ) (sub m)).elim) sub

theorem IsCover.terms_le_total {ν : Measure ℝ}
    (le : ∀ D, Weil.IsTest D → 0 ≤ D → tsupport D ⊆ Ioi 0 → ∫⁻ t, .ofReal (D t) ∂ν ≤ .ofReal (atOne Q (S.indicator 1) D))
    (hs : MeasurableSet s) (sub : s ⊆ Ioi 0) (finite : T.total (rectangle s univ) ≠ ⊤)
    (full : termMeasure ArithmeticFunction.vonMangoldt 0 s ≤ T.total (rectangle s univ)) :
    ν s ≤ T.total (rectangle s (pr ⁻¹' S)) := by
  have key := hasTerms_base.measure_le (μ := ν + T.frequencies (pr ⁻¹' Sᶜ)) (fun D hD nonneg sub => by
    have off : 0 ∉ tsupport D := fun m => lt_irrefl (0 : ℝ) (sub m)
    have pos (S : Set K') : 0 ≤ atOne Q (S.indicator 1) D :=
      h.hasCurve.choose_spec.seesPrimes.nonneg (isTest_outer hD (.of_finite _))
        (fun x => mul_nonneg (nonneg _) (indicator_nonneg (by simp) _)) (by simp [outer, image_eq_zero_of_notMem_tsupport off])
    grw [lintegral_add_measure, le D hD nonneg sub, h.lintegral_frequencies hD nonneg (absurd · off),
      ← ENNReal.ofReal_add (pos _) (pos _), ← atOne_add Q (.of_finite _) (.of_finite _) hD, indicator_self_add_compl,
      atOne_one Q hD]) sub
  rw [Measure.add_apply, T.frequencies_apply _ hs] at key
  refine ENNReal.le_of_add_le_add_right (measure_ne_top_of_subset (rectangle_mono subset_rfl (subset_univ _)) finite)
    (key.trans <| full.trans <| le_trans (measure_mono fun φ m => ?_) (measure_union_le _ _))
  exact (em (pr φ.sheet ∈ S)).imp (⟨m.1, ·⟩) (⟨m.1, ·⟩)

end Sites

namespace Tower

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] (T : Tower K Ω G) (N : Level Ω) {q j : ℕ}

def sheetsOver (S : Set Gal(N.Fixed/ℚ)) : Set K := N.res.comp T.gal ⁻¹' S

@[simp] theorem mem_sheetsOver {S k} : k ∈ T.sheetsOver N S ↔ N.res (T.gal k) ∈ S := .rfl

theorem isClopen_sheetsOver (S) : IsClopen (T.sheetsOver N S) :=
  (isClopen_discrete S).preimage (N.continuous_res.comp T.continuous_gal)

theorem measurableSet_sheetsOver (S) : MeasurableSet (T.sheetsOver N S) := (T.isClopen_sheetsOver N S).1.measurableSet

theorem total_base_le (hs : MeasurableSet s) (sub : s ⊆ Ioi 0) :
    T.total (rectangle s univ) ≤ termMeasure ArithmeticFunction.vonMangoldt 0 s := by
  obtain ⟨V, Q, h⟩ := T.galoisCover { toSubgroup := ⊤, isOpen' := isOpen_univ }
  exact h.total_le_terms (S := univ) hasTerms_base (fun D hD => by rw [indicator_univ, atOne_one Q hD]) hs sub

section Subgroup

variable (H : Subgroup Gal(N.Fixed/ℚ)) (F : Type) [Field F] [NumberField F] [Algebra F N.Fixed] [IsGaloisGroup H F N.Fixed]

theorem total_subgroup (hs : MeasurableSet s) (sub : s ⊆ Ioi 0) (finite : T.total (rectangle s univ) ≠ ⊤)
    (full : termMeasure ArithmeticFunction.vonMangoldt 0 s ≤ T.total (rectangle s univ)) :
    T.total (rectangle s (T.sheetsOver N H)) = fieldMeasure F s := by
  obtain ⟨V, Q, h⟩ := T.galoisCover N
  have eq (D) (hD : Weil.IsTest D) := eq_div_of_mul_eq (Nat.cast_ne_zero.2 finrank_pos.ne')
    ((mul_comm ..).trans (atOne_subgroup H F h.hasCurve hD))
  exact (h.total_le_terms (hasTerms_field F) eq hs sub).antisymm
    (h.terms_le_total (fun D hD a b => eq D hD ▸ (hasTerms_field F D hD a b).le) hs sub finite full)

theorem total_inertia_le :
    T.total (rectangle {0} (T.sheetsOver N (H \ {1}))) ≤ .ofReal (logRootDiscr N.Fixed - logRootDiscr F) := by
  obtain ⟨V, Q, h⟩ := T.galoisCover N
  have lim (a : ℝ) : Tendsto (fun r => a + r) (𝓝[>] 0) (𝓝 a) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto (ENNReal.tendsto_ofReal (lim _)) ?_
  filter_upwards [Ioo_mem_nhdsGT (log_pos one_lt_two)] with r hr
  obtain ⟨D, hD, nonneg, le, one, sub⟩ := exists_test_between isCompact_singleton isOpen_ball
    (singleton_subset_iff.2 (mem_ball_self (x := (0 : ℝ)) hr.1))
  have small := sub.trans (ball_subset_ball hr.2.le)
  rw [← T.frequencies_apply _ (measurableSet_singleton 0)]
  refine (measure_le_lintegral_test (measurableSet_singleton 0) one).trans <|
    (h.lintegral_frequencies hD nonneg (by simp)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [indicator_sdiff (by simp), atOne_sub Q (.of_finite _) (.of_finite _) hD, ← unitSheetIndicator,
    eq_div_of_mul_eq (Nat.cast_ne_zero.2 finrank_pos.ne') ((mul_comm ..).trans (h.hasCurve.atOne_unitSheetIndicator hD)),
    eq_div_of_mul_eq (Nat.cast_ne_zero.2 finrank_pos.ne') ((mul_comm ..).trans (atOne_subgroup H F h.hasCurve hD)),
    fieldPairing_div_of_small _ small, fieldPairing_div_of_small _ small, one 0 rfl]
  nlinarith [signTerm_le_of_small nonneg le hr.1 sub, Weil.Conductor.signTerm_nonneg nonneg, (complexShare_mem F).1,
    (complexShare_mem N.Fixed).2]

end Subgroup

theorem isAway_ramification : IsAway {φ : Pt K | φ.u = 0 ∧ T.gal φ.sheet ∉ N} :=
  isAway_rectangle (s := {0}) isCompact_singleton (N.isOpen.preimage T.continuous_gal).isClosed_compl (by simp)

theorem lintegral_ramification_le :
    ∫⁻ v, T.kernel v {φ | φ.u = 0 ∧ T.gal φ.sheet ∉ N} ≤ .ofReal (logRootDiscr N.Fixed) := by
  obtain ⟨F, _, _, _, _⟩ := exists_fixed (⊤ : Subgroup Gal(N.Fixed/ℚ))
  rw [← T.total_apply (T.isAway_ramification N).measurableSet]
  exact le_trans (measure_mono fun φ m => by simpa using m) <| (T.total_inertia_le N ⊤ F).trans <|
    ENNReal.ofReal_le_ofReal (sub_le_self _ (logRootDiscr_nonneg F))

section Prime

variable (hq : q.Prime) (pos : 0 < j)
include hq pos

theorem degree_subset : {j * log q} ⊆ Ioi (0 : ℝ) :=
  singleton_subset_iff.2 (mul_pos (Nat.cast_pos.2 pos) (Primes.log_prime_pos hq))

theorem termMeasure_degree (a : ℕ → ℝ) (c : ℝ) : termMeasure a c {j * log q} = .ofReal (a (q ^ j)) := by
  simpa using termMeasure_singleton (a := a) (c := c) (Nat.one_lt_pow pos.ne' hq.one_lt)

theorem baseMeasure_degree : termMeasure ArithmeticFunction.vonMangoldt 0 {j * log q} = .ofReal (log q) := by
  rw [termMeasure_degree hq pos, ArithmeticFunction.vonMangoldt_apply_pow pos.ne', ArithmeticFunction.vonMangoldt_apply_prime hq]

theorem total_degree : T.total (rectangle {j * log q} univ) = .ofReal (log q) := by
  refine ((T.total_base_le (measurableSet_singleton _) (degree_subset hq pos)).trans (baseMeasure_degree hq pos).le).antisymm ?_
  have set := measurableSet_rectangle (K := K) (measurableSet_singleton (j * log q)) .univ
  rw [← T.volume_prime hq, T.total_apply set]
  refine le_trans (measure_mono_ae (T.one_le_kernel hq pos)) (meas_le_lintegral₀ (T.measurable_kernel_apply set).aemeasurable
    fun v hv => le_trans hv (measure_mono fun _ m => ⟨m, trivial⟩))

theorem total_ofDegree : T.total (ofDegree q j) = .ofReal (log q) := by
  simpa [rectangle, ofDegree] using T.total_degree hq pos

theorem ae_exists_actsAsPow : ∀ᵐ φ ∂T.total, φ.u = j * log q → ∃ (i : ℕ) (Q : IsDedekindDomain.HeightOneSpectrum (𝓞 N.Fixed)),
    Q.residueChar = q ∧ ActsAsPow (N.res (T.gal φ.sheet))⁻¹ (q ^ i) Q := by
  classical
  have finite := (T.total_degree hq pos).trans_ne ENNReal.ofReal_ne_top
  have ne (S) := measure_ne_top_of_subset (rectangle_mono subset_rfl (subset_univ S)) finite
  let m (g) := T.total.real (rectangle {j * log q} (T.sheetsOver N {g}))
  let f (g) := m g - frobeniusVonMangoldt N.Fixed g⁻¹ (q ^ j) / finrank ℚ N.Fixed
  have sum (H : Subgroup Gal(N.Fixed/ℚ)) : ∑ g with g ∈ H, f g = 0 := by
    obtain ⟨F, _, _, _, _⟩ := exists_fixed H
    have := congrArg ENNReal.toReal (T.total_subgroup N H F (measurableSet_singleton _) (degree_subset hq pos) finite
      (by rw [T.total_degree hq pos, baseMeasure_degree hq pos]))
    rw [fieldMeasure, termMeasure_degree hq pos,
      ENNReal.toReal_ofReal (div_nonneg (Weil.field_vonMangoldt_nonneg F _) (by positivity)), vonMangoldt_fixed H] at this
    rw [Finset.sum_sub_distrib, sub_eq_zero, ← this, ← measureReal_biUnion_finset
      (fun g _ k _ ne => disjoint_left.2 fun _ a b => ne (a.2.symm.trans b.2))
      (fun _ _ => measurableSet_rectangle (measurableSet_singleton _) (T.measurableSet_sheetsOver N _)) fun _ _ => ne _]
    exact congrArg T.total.real (by ext; simp)
  have cyclic (H : Subgroup Gal(N.Fixed/ℚ)) : ∑ g with Subgroup.zpowers g = H, f g = 0 := by
    induction H using WellFoundedLT.induction with | ind H ih =>
    have := Fintype.ofFinite (Subgroup Gal(N.Fixed/ℚ))
    have := Finset.sum_fiberwise_eq_sum_filter .univ (Finset.univ.filter (· ≤ H)) Subgroup.zpowers f
    rw [Finset.sum_eq_single_of_mem H (by simp) fun H' le ne => ih H' (ne.lt_of_le (by simpa using le))] at this
    simpa [sum] using this
  filter_upwards [ae_all_iff.2 fun g => ae_all_iff.2 fun zero : m g = 0 =>
    measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff (ne _)).1 zero)] with φ hφ u
  have := cyclic (.zpowers (N.res (T.gal φ.sheet)))
  rw [Finset.sum_sub_distrib, sub_eq_zero] at this
  obtain ⟨g, same, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (this.symm.trans_ne fun zero =>
    hφ _ ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => measureReal_nonneg).1 zero (N.res (T.gal φ.sheet)) (by simp)) ⟨u, rfl⟩)
  rw [Primes.frobeniusVonMangoldt_pow_eq_sum hq pos] at ne
  obtain ⟨Q, hQ⟩ := Finset.nonempty_of_sum_ne_zero (right_ne_zero_of_mul (div_ne_zero_iff.1 ne).1)
  obtain ⟨a, e⟩ := mem_powers_iff_mem_zpowers.2 ((Finset.mem_filter.1 same).2.ge (Subgroup.mem_zpowers _))
  exact ⟨j * a, Q, by simpa using (Finset.mem_filter.1 hQ).1, by
    simpa only [← e, pow_mul, inv_pow] using (Finset.mem_filter.1 hQ).2.pow a⟩

end Prime

theorem ae_frobeniusVonMangoldt_ne_zero (hq : q.Prime) (good : q ∉ Primes.ramified N.Fixed) (pos : 0 < j) :
    ∀ᵐ φ ∂T.total, φ.u = j * log q → frobeniusVonMangoldt N.Fixed (N.res (T.gal φ.sheet))⁻¹ (q ^ j) ≠ 0 := by
  obtain ⟨V, Q, h⟩ := T.galoisCover N
  have good : (Cover.galoisLaw N.Fixed).Good q := ⟨hq, good⟩
  have := (Cover.galoisLaw N.Fixed).isProbabilityMeasure good
  let S := {g : Gal(N.Fixed/ℚ) | frobeniusVonMangoldt N.Fixed g⁻¹ (q ^ j) ≠ 0}
  have full : log q * ∫ g, S.indicator 1 (g ^ j) ∂(Cover.galoisLaw N.Fixed).measure q = log q := by
    refine (log_mul_integral_pow good pos _).trans (.trans ?_ ((log_mul_integral_pow good pos fun _ => 1).symm.trans
      (by rw [integral_const, probReal_univ, one_smul, mul_one])))
    exact Finset.sum_congr rfl fun g _ => by by_cases e : frobeniusVonMangoldt N.Fixed g⁻¹ (q ^ j) = 0 <;> simp [S, e]
  rw [mul_eq_left₀ (Primes.log_prime_pos hq).ne', Cover.galoisLaw_measure] at full
  have le := h.terms_le_total (S := S) (ν := ENNReal.ofReal (log q) • .dirac (j * log q)) (fun D hD nonneg sub => by
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ← ENNReal.ofReal_mul' (nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ (h.hasCurve.choose_spec.seesPrimes (outer D (S.indicator 1))
      ⟨isTest_outer hD (.of_finite _), fun x => mul_nonneg (nonneg _) (indicator_nonneg (by simp) _)⟩
      (by simp [outer, image_eq_zero_of_notMem_tsupport fun m => lt_irrefl (0 : ℝ) (sub m)]) {(q, (j : ℤ))}))
    simp [outer, integral_const_mul, full, one_le_pow₀ (show (1 : ℝ) ≤ q from mod_cast hq.pos)])
    (measurableSet_singleton _) (degree_subset hq pos) ((T.total_degree hq pos).trans_ne ENNReal.ofReal_ne_top)
    (by rw [T.total_degree hq pos, baseMeasure_degree hq pos])
  rw [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_singleton _), smul_eq_mul, mul_one, ← T.total_ofDegree hq pos] at le
  filter_upwards [(ae_eq_of_subset_of_measure_ge (fun _ m => m.1) le
    (measurableSet_rectangle (measurableSet_singleton _) (T.measurableSet_sheetsOver N S)).nullMeasurableSet
    (T.total_ne_top (isAway_ofDegree hq.one_lt pos))).mem_iff] with φ iff u using (iff.2 u).2

end Tower

end FontaineMazurTheory.Local
