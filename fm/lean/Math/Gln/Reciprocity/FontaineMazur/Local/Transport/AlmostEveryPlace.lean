import Gln.Reciprocity.FontaineMazur.Local.Transport.Stable

noncomputable section

open MeasureTheory Set Real Filter Topology Function

namespace FontaineMazurTheory.Local

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ} {q : ℕ}

namespace Transport

theorem margin_nonneg (k : ℕ) : 0 ≤ margin k := sqrt_nonneg _

theorem margin_sq (k : ℕ) : margin k ^ 2 = √k := sq_sqrt (sqrt_nonneg _)

theorem tendsto_margin : Tendsto margin atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem eventually_le_exp_margin (c : ℝ) (C : ℕ) : ∀ᶠ k : ℕ in atTop, c * k ^ C ≤ exp (margin k) := by
  filter_upwards [tendsto_margin.eventually ((tendsto_exp_div_pow_atTop (2 * 2 * C)).eventually_ge_atTop c),
    eventually_gt_atTop 0] with k h pos
  rwa [pow_mul, pow_mul, margin_sq, sq_sqrt k.cast_nonneg, le_div_iff₀ (by positivity)] at h

theorem eventually_le_sum {f : ℕ → ℝ} (nonneg : ∀ t, 0 ≤ f t) {b : ℝ} (hb : 0 ≤ b) {n d : ℕ}
    (h : ∀ᶠ t in atTop, ∃ a < n, b < f (t + a * d)) : ∀ᶠ L : ℕ in atTop, L * b ≤ 2 * n * ∑ t ∈ .range L, f t := by
  obtain ⟨t₀, h⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (2 * (t₀ + n * d))] with L le
  obtain ⟨m, eq⟩ : ∃ m, L = m + (t₀ + n * d) := ⟨L - (t₀ + n * d), by omega⟩
  have one : ∑ _ ∈ .range m, b ≤ ∑ t ∈ .range m, ∑ a ∈ .range n, f (t₀ + t + a * d) := Finset.sum_le_sum fun t _ => by
    obtain ⟨a, lt, h⟩ := h (t₀ + t) (by omega)
    exact h.le.trans (Finset.single_le_sum (f := fun a => f (t₀ + t + a * d)) (fun _ _ => nonneg _) (Finset.mem_range.2 lt))
  have two : ∑ a ∈ .range n, ∑ t ∈ .range m, f (t₀ + t + a * d) ≤ ∑ _ ∈ .range n, ∑ t ∈ .range L, f t :=
    Finset.sum_le_sum fun a ha => by
      have := Nat.mul_le_mul_right d (Finset.mem_range.1 ha).le
      rw [← Finset.sum_image (f := f) (g := fun t => t₀ + t + a * d) fun _ _ _ _ => by simp]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 fun t ht => by simp at ht ⊢; omega)
        fun _ _ _ => nonneg _
  have := one.trans (Finset.sum_comm.trans_le two)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  have half : (L : ℝ) ≤ 2 * m := by norm_cast; omega
  nlinarith

theorem volume_bad_le (T : Sites K Λ) (hq : q.Prime) {ex : ℕ → Set T.Place → ℝ} {c η : ℝ} {n : ℕ} (pos : 0 < c)
    (nonneg : ∀ t A, T.IsBand q A → 0 ≤ ex t A) (sum_le : ∀ t (s : Finset ℕ) (A : ℕ → Set T.Place),
      (∀ i ∈ s, T.IsBand q (A i)) → Pairwise (Disjoint on A) → ∑ i ∈ s, ex t (A i) ≤ η)
    {ι : Type} [Countable ι] {B : ι → Set T.Place} (meas : ∀ i, MeasurableSet (B i)) (sub : ∀ i, B i ⊆ {v | T.prime v = q})
    (bad : ∀ i, ∀ A ⊆ B i, T.IsBand q A → ∃ d, ∀ᶠ t in atTop, ∃ a < n, c * volume.real A < ex (t + a * d) A) :
    volume (⋃ i, B i) ≤ .ofReal (2 * n * η / c) := by
  cases isEmpty_or_nonempty ι
  · simp
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  have mA := MeasurableSet.disjointed fun i => meas (e i)
  rw [← he.iUnion_comp, ← iUnion_disjointed, measure_iUnion (disjoint_disjointed _) mA, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  rw [← Finset.sum_filter_ne_zero]
  set A := disjointed fun i => B (e i)
  have band : ∀ i ∈ s.filter (fun i => volume (A i) ≠ 0), T.IsBand q (A i) := fun i hi =>
    ⟨hq, mA i, (disjointed_subset ..).trans (sub _), (Finset.mem_filter.1 hi).2⟩
  generalize s.filter (fun i => volume (A i) ≠ 0) = s at band ⊢
  obtain ⟨L, L0, h⟩ := ((eventually_gt_atTop 0).and <| (eventually_all_finset s).2 fun i hi =>
    eventually_le_sum (f := (ex · (A i))) (b := c * volume.real (A i)) (n := n) (fun t => nonneg t _ (band i hi)) (by positivity)
      (bad _ _ (disjointed_subset (fun i => B (e i)) i) (band i hi)).choose_spec).exists
  have := Finset.sum_le_sum h
  simp only [← Finset.mul_sum] at this
  grw [Finset.sum_comm, Finset.sum_le_sum fun t _ => sum_le t s A band (disjoint_disjointed _)] at this
  rw [Finset.sum_congr rfl fun i hi => (ofReal_measureReal (band i hi).ne_top).symm,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => measureReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀' pos).2 (le_of_mul_le_mul_left (this.trans_eq ?_) (Nat.cast_pos.2 L0)))
  simp; ring

open TopologicalSpace in
theorem exists_base (T : Sites K Λ) : ∃ (ι : Type) (_ : Countable ι) (B : ι → Set T.Place), (∀ i, MeasurableSet (B i)) ∧
    ∀ v, ∀ W ∈ T.near v, ∃ i, v ∈ B i ∧ B i ⊆ W := by
  classical
  refine ⟨Finset (Finset (countableBasis (Pt K)) × ℚ), inferInstance,
    fun s => ⋂ p ∈ s, {w | .ofReal p.2 < T.kernel w (⋃ O ∈ p.1, O.1)}, fun s => s.measurableSet_biInter fun p _ =>
    measurableSet_lt measurable_const ((Measure.measurable_coe
      (isOpen_biUnion fun O _ => isOpen_of_mem_countableBasis O.2).measurableSet).comp T.measurable_kernel), fun v W h => ?_⟩
  induction h with
  | univ => exact ⟨∅, by simp⟩
  | superset _ le ih => exact ih.imp fun _ h => ⟨h.1, h.2.trans le⟩
  | inter _ _ a b =>
    obtain ⟨⟨s, hs, les⟩, t, ht, le⟩ := a, b
    refine ⟨s ∪ t, ?_⟩
    simp only [Finset.set_biInter_inter]
    exact ⟨⟨hs, ht⟩, inter_subset_inter les le⟩
  | basic h =>
    obtain ⟨O, a, hO, lt, rfl⟩ := h
    obtain ⟨r, -, ar, lt⟩ := ENNReal.lt_iff_exists_rat_btwn.1 lt
    let F (s : Finset (countableBasis (Pt K))) := ⋃ U ∈ s.filter (·.1 ⊆ O), U.1
    have mono : Monotone F := fun s t le => biUnion_subset_biUnion_left (Finset.filter_subset_filter _ le)
    have cover : O ⊆ ⋃ s, F s := fun x hx => by
      obtain ⟨U, hU, mem, le⟩ := (isBasis_countableBasis _).exists_subset_of_mem_open hx hO
      exact mem_iUnion.2 ⟨{⟨U, hU⟩}, mem_iUnion₂.2 ⟨⟨U, hU⟩, by simpa, mem⟩⟩
    obtain ⟨s, hs⟩ := lt_iSup_iff.1 ((lt.trans_le (measure_mono cover)).trans_eq mono.measure_iUnion)
    refine ⟨{(s.filter (·.1 ⊆ O), r)}, ?_⟩
    simp only [Finset.set_biInter_singleton]
    exact ⟨hs, fun w hw => (ar.trans hw).trans_le (measure_mono (iUnion₂_subset fun U hU => (Finset.mem_filter.1 hU).2))⟩

theorem exists_u_eq_mul_log_of_returns {κ : Measure (Pt K)} (h : IsPrimeKernel q κ) {p : Pt K → Prop} (hp : ∀ᶠ φ in recurrenceFilter₂ κ, p φ) :
    ∃ (φ : Pt K) (d : ℕ), φ.u = d * log q ∧ p φ := by
  obtain ⟨φ, mem, eq⟩ := h.exists_mem 1
  have pow (d : ℕ) : (φ ^ d).u = d * log q ∧ (φ ^ d).sheet = φ.sheet ^ d := by simp [eq]
  obtain ⟨U, le, lim⟩ := mapClusterPt_iff_ultrafilter.1 (mapClusterPt_one_atTop_pow φ.sheet)
  have : Tendsto (φ ^ ·) U (recurrenceFilter₂ κ) := by
    simp only [recurrenceFilter₂, tendsto_inf, tendsto_comap_iff, tendsto_principal, comp_def, pow]
    exact ⟨.of_forall (h.pow_mem mem), h.tendsto_degree.mono_left le, lim⟩
  obtain ⟨d, hd⟩ := (this.eventually hp).exists
  exact ⟨_, d, (pow d).1, hd⟩

theorem exists_diagonal {X : Type} {base : ℕ → X → Prop} {Q : ℕ → ℕ → X → Prop} (ex : ∀ k, ∃ x, base k x)
    (h : ∀ m, ∃ᶠ k in atTop, ∃ x, base k x ∧ Q m k x) : ∃ (U : Ultrafilter ℕ) (x : ℕ → X), (U : Filter ℕ) ≤ atTop ∧
      (∀ k, base k (x k)) ∧ ∀ m₀, ∀ᶠ k in U, ∃ m ≥ m₀, Q m k (x k) := by
  obtain ⟨k, mono, h⟩ := extraction_forall_of_frequently h
  choose x hx hQ using h
  choose y hy using ex
  refine ⟨(Ultrafilter.of atTop).map k, extend k x y, mono.tendsto_atTop.mono_left (Ultrafilter.of_le _), fun n => ?_,
    fun m₀ => Ultrafilter.of_le atTop ((eventually_ge_atTop m₀).mono fun m le => ⟨m, le, ?_⟩)⟩
  · by_cases e : ∃ m, k m = n
    · obtain ⟨m, rfl⟩ := e
      rw [mono.injective.extend_apply]; exact hx m
    · rw [extend_apply' _ _ _ e]; exact hy n
  · rw [mono.injective.extend_apply]; exact hQ m

variable (T : Tower K Ω G) (D : TransportConstraints T.toSites q) {N : ℕ → Level Ω}

variable (N) in
def IsTypical (m k : ℕ) (v : T.Place) : Prop :=
  ∀ W ∈ T.near v, ∃ A ⊆ W, T.IsBand q A ∧ (∃ n, ∀ w ∈ A, D.part k w = n) ∧
    (∀ w ∈ A, IsPrimeKernel q (T.kernel w) ∧ T.kernel w (T.nontrivialOnLevelPoints (N k)) ≤ .ofReal (exp (margin k))) ∧
    ∀ d, ∃ᶠ t in atTop, ∀ a < m + 2, D.excess k (D.start k + (t + a * d : ℕ) * log q) A ≤ k / (m + 1) * volume.real A

theorem volume_not_typical (hq : q.Prime) (mild : T.IsMild q N) (m : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ k in atTop, volume {v | T.prime v = q ∧ ¬IsTypical T D N m k v} ≤ .ofReal ε + .ofReal ε := by
  obtain ⟨C, mild⟩ := mild
  obtain ⟨ι, _, B, mB, base⟩ := exists_base T.toSites
  obtain ⟨S, ae, mS, hS⟩ := (T.ae_isPrimeKernel hq).exists_measurable_mem
  have all := (T.isBand_over hq).measurableSet
  filter_upwards [mild, eventually_le_exp_margin ε⁻¹ C, eventually_gt_atTop 0,
    D.sum_le (ε / (2 * (m + 2) * (m + 1))) (by positivity)] with k mild large k0 sum
  let ex (t : ℕ) := D.excess k (D.start k + t * log q)
  let cell (i : ι × ℕ) := {v | T.prime v = q} ∩ (S ∩ (B i.1 ∩ (D.part k ⁻¹' {i.2} ∩
    {v | T.kernel v (T.nontrivialOnLevelPoints (N k)) ≤ .ofReal (exp (margin k))})))
  let Bad i := ∀ A ⊆ cell i, T.IsBand q A → ∃ d, ∀ᶠ t in atTop, ∃ a < m + 2, k / (m + 1) * volume.real A < ex (t + a * d) A
  have one := volume_bad_le T.toSites hq (ex := ex) (B := fun i : Subtype Bad => cell i) (c := k / (m + 1)) (by positivity)
    (fun _ => D.nonneg _ _) (fun t => sum _ (le_add_of_nonneg_right (by positivity)))
    (fun i => all.inter (mS.inter ((mB _).inter ((D.measurable_part k (.singleton _)).inter
      (measurableSet_le (T.measurable_nontrivialOnLevelPoints _) measurable_const))))) (fun _ => inter_subset_left) fun i => i.2
  have two := meas_ge_le_lintegral_div (μ := volume.restrict {v | T.prime v = q})
    (T.measurable_nontrivialOnLevelPoints (N k)).aemeasurable (ENNReal.ofReal_pos.2 (exp_pos (margin k))).ne' ENNReal.ofReal_ne_top
  grw [mild, ← ENNReal.ofReal_div_of_pos (exp_pos _), Measure.restrict_apply' all] at two
  refine ((measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add one two))).trans ?_
  · filter_upwards [ae] with v mem ⟨hv, bad⟩
    rcases le_total (.ofReal (exp (margin k))) (T.kernel v (T.nontrivialOnLevelPoints (N k))) with le | le
    · exact .inr ⟨le, hv⟩
    refine .inl (by_contra fun out => bad fun W hW => ?_)
    obtain ⟨i, hi, sub⟩ := base v W hW
    have : ¬Bad (i, D.part k v) := fun h => out (mem_iUnion.2 ⟨⟨_, h⟩, hv, mem, hi, rfl, le⟩)
    simp only [Bad] at this
    push Not at this
    obtain ⟨A, hA, band, good⟩ := this
    exact ⟨A, fun w h => sub (hA h).2.2.1, band, ⟨_, fun w h => (hA h).2.2.2.1⟩,
      fun w h => ⟨hS w (hA h).2.1 (hA h).1, (hA h).2.2.2.2⟩, good⟩
  · gcongr
    · apply le_of_eq; push_cast; field_simp
    · rwa [div_le_iff₀ (exp_pos _), ← inv_mul_le_iff₀ pos]

theorem ae_typical (hq : q.Prime) (mild : T.IsMild q N) {good : ℕ → Prop} (often : ∃ᶠ k in atTop, good k) :
    ∀ᵐ v, ∀ m k₀, T.prime v = q → ∃ k ≥ k₀, good k ∧ IsTypical T D N m k v := by
  refine ae_all_iff.2 fun m => ae_all_iff.2 fun k₀ => nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε pos _ => ?_)
  obtain ⟨k, hk, le, small⟩ := (often.and_eventually ((eventually_ge_atTop k₀).and
    (volume_not_typical T D hq mild m (half_pos (NNReal.coe_pos.2 pos))))).exists
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at small
  refine (measure_mono fun v h => ?_).trans (small.trans (by simp))
  exact ⟨of_not_imp h, fun t => h fun _ => ⟨k, le, hk, t⟩⟩

end Transport

namespace Tower

open Transport

variable (T : Tower K Ω G)

theorem ae_frequently_stable (hq : q.Prime) {N : ℕ → Level Ω} (mild : T.IsMild q N)
    {P : Situation T.toSites q → Prop} (generic : ∀ᶠ s in T.generic q, P s) {good : ℕ → Prop}
    (often : ∃ᶠ k in atTop, good k) :
    ∀ᵐ v, T.prime v = q → ∃ᶠ s in T.stable v N P, ∀ᶠ k in s.filter, good k := by
  obtain ⟨D, hP⟩ := generic
  filter_upwards [ae_typical T D hq mild often, T.ae_isPrimeKernel hq] with v typical kernel hv ⟨S⟩
  let X := Set T.Place × (Fin 2 → ℝ) × (Fin 2 → ℝ)
  let read (x : X) i : ℝ × Λ := (x.2.1 i, exp (x.2.2 i) • T.depth x.1)
  let base (k : ℕ) (x : X) := T.IsBand q x.1 ∧ (∃ n, ∀ w ∈ x.1, D.part k w = n) ∧
    ∀ i, D.start k ≤ x.2.1 i ∧ x.2.1 i - 1 - √k ≤ x.2.2 i ∧ x.2.2 i ≤ x.2.1 i - 1
  let Q (m k : ℕ) (x : X) := good k ∧ S.rel k (read x 0) (read x 1) ∧
    S.score k (read x 0) - S.score k (read x 1) ≤ S.bound k / (m + 1) ∧
    ∀ i, D.excess k (x.2.1 i) x.1 / volume.real x.1 ≤ k / (m + 1)
  have all := T.isBand_over hq
  have default k : ∃ x, base k x := by
    obtain ⟨n, hn⟩ : ∃ n, volume ({v | T.prime v = q} ∩ D.part k ⁻¹' {n}) ≠ 0 := by
      by_contra! h
      refine all.ne_zero (measure_mono_null ?_ (measure_iUnion_null h))
      exact fun v hv => mem_iUnion.2 ⟨_, hv, rfl⟩
    exact ⟨(_, fun _ => D.start k, fun _ => D.start k - 1), ⟨hq, all.2.inter (D.measurable_part k (.singleton n)),
      inter_subset_left, hn⟩, ⟨n, fun _ h => h.2⟩, by simp⟩
  have main (m : ℕ) : ∃ᶠ k in atTop, ∃ x, base k x ∧ Q m k x := by
    refine (frequently_atTop.2 fun k₀ => typical m k₀ hv).mp ?_
    filter_upwards [S.compares, tendsto_margin.eventually_ge_atTop (2 * (m + 1))] with k compares large ⟨hk, typical⟩
    obtain ⟨φ, d, degree, h⟩ := exists_u_eq_mul_log_of_returns (kernel hv) compares
    obtain ⟨W, hW, h⟩ := eventually_smallSets.1 h
    obtain ⟨A, sub, band, part, nice, excess⟩ := typical W hW
    have w0 := margin_nonneg k
    let r (a : ℕ) := 1 + 2 * margin k * (m + 1 - a)
    have range (a : ℕ) (le : a ≤ m + 1) : 1 ≤ r a ∧ r a ≤ 1 + √k := by
      have : (a : ℝ) ≤ m + 1 := mod_cast le
      rw [← margin_sq]
      constructor <;> simp only [r] <;> nlinarith [a.cast_nonneg (α := ℝ)]
    have far a : Tendsto (fun t : ℕ => D.start k + (t + a * d : ℕ) * log q) atTop atTop :=
      tendsto_atTop_add_const_left _ _ ((kernel hv).tendsto_degree.comp (tendsto_add_atTop_nat _))
    obtain ⟨t, excess, rel⟩ := ((excess d).and_eventually ((eventually_all_finset (.range (m + 1))).2 fun a ha =>
      (far a).eventually (h A sub band nice (r (a + 1)) (zero_le_one.trans (range _ (Finset.mem_range.1 ha)).1)))).exists
    let u (a : ℕ) := D.start k + (t + a * d : ℕ) * log q
    let f a := S.score k (u a, exp (u a - r a) • T.depth A)
    obtain ⟨a, ha, le⟩ : ∃ a ∈ Finset.range (m + 1), f a - f (a + 1) ≤ S.bound k / (m + 1) := by
      refine Finset.exists_le_of_sum_le (by simp) ?_
      rw [Finset.sum_range_sub', Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ, mul_div_cancel₀ _ (by positivity)]
      exact (sub_le_self _ (S.mem ..).1).trans (S.mem ..).2
    have lt := Finset.mem_range.1 ha
    refine ⟨(A, fun i => u (a + i), fun i => u (a + i) - r (a + i)), ⟨band, part, fun i => ?_⟩, hk, ?_, le,
      fun i => (div_le_iff₀ band.real_pos).2 (excess _ (by omega))⟩
    · have := range (a + i) (by omega)
      exact ⟨le_add_of_nonneg_right (by positivity), by linarith, by linarith⟩
    · have e₁ : u (a + 1) = u a + φ.u := by simp only [u, degree]; push_cast; ring
      have e₂ : u a - r a = u a - r (a + 1) - 2 * margin k := by simp only [r]; push_cast; ring
      show S.rel k (u a, exp (u a - r a) • _) (u (a + 1), exp (u (a + 1) - _) • _)
      rw [e₁, e₂]; exact rel a ha
  obtain ⟨U, x, le, hx, hQ⟩ := exists_diagonal default main
  let s i : Situation T.toSites q := ⟨U, le, fun k => (x k).2.1 i, fun k => exp ((x k).2.2 i),
    fun k => exp_le_exp.2 ((hx k).2.2 i).2.1, fun k => exp_le_exp.2 ((hx k).2.2 i).2.2, _, fun k => (hx k).1⟩
  have small {f b : ℕ → ℝ} (hb : (s 0).scale.Bounded b) (h : ∀ m k, Q m k (x k) → f k ≤ b k / (m + 1)) :
      (s 0).scale.Small f := fun ε pos => by
    obtain ⟨C, hC⟩ := hb
    filter_upwards [hQ ⌈(C + 1) / ε⌉₊, hC 1 one_pos] with k ⟨m, le, hm⟩ (bound : b k - C * k ≤ 1 * k)
    have := (div_le_iff₀ pos).1 (Nat.ceil_le.1 le)
    refine (h m k hm).trans ((div_le_iff₀ (by positivity)).2 ?_)
    nlinarith [k.cast_nonneg (α := ℝ)]
  have meets i : P (s i) := hP _ ⟨fun k => ((hx k).2.2 i).1, fun k => (hx k).2.1,
    small (s 0).scale.bounded_size fun _ _ h => h.2.2.2 i⟩
  exact (S.rises (s 0) (s 1) (meets 0) (meets 1) rfl ((hQ 0).mono fun _ ⟨_, _, h⟩ => h.2.1)).2
    (small (S.bounded _) fun _ _ h => h.2.2.1) ((hQ 0).mono fun _ ⟨_, _, h⟩ => h.1)

end Tower

end FontaineMazurTheory.Local
