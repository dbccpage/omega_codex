import Gln.Reciprocity.FontaineMazur.Local.Fibres.SharpCells.Defects

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice RealFiltration
open scoped NNReal CatZeroCone RealInnerProductSpace

namespace FontaineMazurTheory.Local

open Cover

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K} {T : Sites K Λ}
  {bad : Finset ℕ} {x : Pt K} {Z : Set (Pt K)} {η : Pt K → RealFiltration G.Sub} {r X₀ δ₀ δ₁ ε ε' κ ω e u : ℝ}
  {δ : T.Place → ℝ} {j : T.Place → ℕ}

namespace Step

variable (g) in
theorem exists_pieces {F : T.Place → Pt K} {A : Set T.Place} (hF : Measurable F) (hA : MeasurableSet A) (meas : Measurable δ)
    (int : Integrable δ) (pos : ∀ v ∈ A, 0 < δ v) (hr : 0 < r) (lt : e < ∫ v in A, δ v) :
    ∃ (s : Finset T.Place) (B : T.Place → Set T.Place), (s : Set T.Place).PairwiseDisjoint B ∧ e ≤ ∑ i ∈ s, ∫ v in B i, δ v ∧
      ∀ i ∈ s, MeasurableSet (B i) ∧ i ∈ B i ∧ B i ⊆ A ∧ ∀ v ∈ B i, ∀ w ∈ B i, g.dist (F v) (F w) ≤ r ∧ δ v ≤ 2 * δ w := by
  classical
  obtain ⟨q, dense⟩ := TopologicalSpace.exists_dense_seq (Pt K × ℝ)
  have ex v : ∃ n, v ∈ A → g.dist (q n).1 (F v) < r / 2 ∧ (q n).2 < δ v ∧ δ v < 2 * (q n).2 := by
    by_cases m : v ∈ A
    · refine (dense.exists_mem_open (s := {a | g.dist a.1 (F v) < r / 2 ∧ a.2 < δ v ∧ δ v < 2 * a.2}) ?_
        ⟨(F v, 2 / 3 * δ v), by simpa, by linarith [pos v m], by linarith [pos v m]⟩).imp fun _ h _ => h
      refine (isOpen_lt ?_ ?_).and ((isOpen_lt ?_ ?_).and (isOpen_lt ?_ ?_)) <;> fun_prop
    · exact ⟨0, (absurd · m)⟩
  obtain ⟨k, hk, spec⟩ : ∃ k : T.Place → ℕ, Measurable k ∧ ∀ v ∈ A,
      g.dist (q (k v)).1 (F v) < r / 2 ∧ (q (k v)).2 < δ v ∧ δ v < 2 * (q (k v)).2 :=
    ⟨_, measurable_find ex fun n => MeasurableSet.imp hA ((hF (g.isOpen_ball _ _).measurableSet).inter (meas measurableSet_Ioo)),
      fun v => Nat.find_spec (ex v)⟩
  have m n : MeasurableSet (A ∩ k ⁻¹' {n}) := hA.inter (hk (measurableSet_singleton n))
  have disj {a b} (ne : a ≠ b) : Disjoint (A ∩ k ⁻¹' {a}) (A ∩ k ⁻¹' {b}) :=
    disjoint_left.2 fun _ h h' => ne (h.2.symm.trans h'.2)
  have sum := hasSum_integral_iUnion m (fun _ _ => disj) int.integrableOn
  rw [show ⋃ n, A ∩ k ⁻¹' {n} = A by ext; simp] at sum
  obtain ⟨N, le⟩ := (sum.tendsto_sum_nat.eventually_const_le lt).exists
  obtain ⟨s, sub, inj, eq⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := k) A {n ∈ Finset.range N | n ∈ k '' A}
    fun n h => (Finset.mem_filter.1 h).2
  refine ⟨s, fun i => A ∩ k ⁻¹' {k i}, fun i hi j hj ne => disj (inj.ne hi hj ne), le.trans_eq ?_,
    fun i hi => ⟨m _, ⟨sub hi, rfl⟩, inter_subset_left, fun v hv w hw => ?_⟩⟩
  · rw [← Finset.sum_image (f := fun n => ∫ v in A ∩ k ⁻¹' {n}, δ v) inj, eq, Finset.sum_filter_of_ne]
    exact fun n _ ne => (exists_ne_zero_of_setIntegral_ne_zero ne).imp fun _ h => h.1
  · have a := spec v hv.1
    have b := spec w hw.1
    rw [show k v = k w from hv.2.trans hw.2.symm, g.dist_comm] at a
    constructor <;> linarith [g.dist_triangle (F v) (q (k w)).1 (F w)]

variable (T) in
structure IsSystem (bad : Finset ℕ) (δ : T.Place → ℝ) (j : T.Place → ℕ) (δ₀ u X₀ : ℝ) : Prop where
  measurable : Measurable δ
  integrable : Integrable δ
  measurable_exponent : Measurable j
  mem : ∀ v, δ v ∈ Icc 0 δ₀
  good : ∀ v, 0 < δ v → (T.prime v).Prime ∧ T.prime v ∉ bad ∧ 1 ≤ j v ∧ X₀ ≤ T.prime v ^ j v * exp u

namespace IsSystem

variable (S : IsSystem T bad δ j δ₀ u X₀)
include S

theorem measurable_pow : Measurable fun v => T.frob v ^ j v := by
  have := (T.measurable_frob_inv_mul.comp (f := fun v => ((1 : Pt K), v)) (by fun_prop)).inv
  exact Measurable.pow (by convert this using 1; ext1; simp) S.measurable_exponent

theorem far {v} (pos : 0 < δ v) : X₀ ≤ exp ((T.frob v ^ j v).u + u) := by
  obtain ⟨prime, -, -, le⟩ := S.good v pos
  have : (0 : ℝ) < T.prime v := mod_cast prime.pos
  simpa [exp_add, Sites.frob, exp_nat_mul, exp_log this] using le

theorem agreesOn {h : RealFiltration G.Sub} (f : IsFibreOn g T bad η Z x h r X₀ δ₁ ε κ) (steady : IsSteady g η Z r ε')
    (hZ : MeasurableSet Z) (hx : u ≤ x.u) (hr : 0 < r) (h₀ : 0 ≤ δ₀) (hδ : 2 * δ₀ ≤ δ₁) (ε0 : 0 ≤ ε) (hε : 4 * ε ≤ ε')
    (lt : (∫ v in {v | T.frob v ^ j v * x ∉ Z}, δ v) + δ₀ * κ < ε' * ∫ v, δ v) :
    T.AgreesOn δ h (fun v => η (T.frob v ^ j v * x)) ε' := by
  classical
  set F := fun v => T.frob v ^ j v * x
  have hF : Measurable F := S.measurable_pow.mul_const x
  obtain ⟨s, B, disj, sum, spec⟩ := exists_pieces g (e := (1 - ε') * (∫ v, δ v) + δ₀ * κ) hF
    ((hF hZ).inter (S.measurable (measurableSet_Ioi (a := 0)))) S.measurable S.integrable (fun _ h => h.2) hr <| by
    rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hF hZ) (inter_subset_left (t := δ ⁻¹' Ioi 0))
      fun v h => le_antisymm (not_lt.1 fun k => h.2 ⟨h.1, k⟩) (S.mem v).1]
    change (∫ v in (F ⁻¹' Z)ᶜ, δ v) + _ < _ at lt
    linarith [integral_add_compl (hF hZ) S.integrable]
  choose meas mem sub near using spec
  have pos i hi : 0 < δ i := (sub i hi (mem i hi)).2
  have half i (hi : i ∈ s) v (hv : v ∈ B i) : δ i / 2 ≤ δ v := by linarith [(near i hi i (mem i hi) v hv).2]
  have takes i (hi : i ∈ s) : Takes g T bad x (F i) r (B i) := ⟨meas i hi,
    ((measure_mono (half i hi)).trans_lt (S.integrable.measure_ge_lt_top (half_pos (pos i hi)))).ne, fun v hv =>
    let ⟨a, b, c, _⟩ := S.good v (sub i hi hv).2
    ⟨a, b, _, c, (near i hi v hv i (mem i hi)).1⟩⟩
  let p i := Close (δ₁ • T.depth (B i)) ε h (η (F i))
  refine ⟨s.filter p, B, disj.subset (Finset.coe_subset.2 (s.filter_subset _)), ?_, fun i hi => ?_⟩
  · have few := f (s.filter (¬p ·)) B F (disj.subset (Finset.coe_subset.2 (s.filter_subset _))) fun i hi => by
      obtain ⟨hi, k⟩ := Finset.mem_filter.1 hi
      exact ⟨(sub i hi (mem i hi)).1, (S.far (pos i hi)).trans (exp_le_exp.2 (add_le_add le_rfl hx)), takes i hi, k⟩
    have : ∑ i ∈ s.filter (¬p ·), ∫ v in B i, δ v ≤ δ₀ * κ := by
      grw [← few, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => (setIntegral_mono S.integrable.integrableOn
        (integrableOn_const (takes i (Finset.mem_filter.1 hi).1).2) fun v => (S.mem v).2).trans_eq (by simp [mul_comm])
    linarith [s.sum_filter_add_sum_filter_not p fun i => ∫ v in B i, δ v]
  obtain ⟨hi, c⟩ := Finset.mem_filter.1 hi
  refine ⟨meas i hi, mem i hi, fun v hv => ⟨(sub i hi hv).2,
    steady _ (sub i hi (mem i hi)).1 _ (sub i hi hv).1 (near i hi i (mem i hi) v hv).1⟩, ?_⟩
  have t := takes i hi
  have two := mul_pos two_pos (pos i hi)
  have le : T.chart ((B i).indicator δ) ≤ (2 * δ i) • T.depth (B i) := by
    rw [Sites.depth, ← T.chart.indicator_const t.1 t.2]
    exact T.chart.mono (S.integrable.indicator t.1) (t.integrable _) fun v =>
      indicator_le_indicator' fun hv => (near i hi v hv i (mem i hi)).2
  refine (Deeper.defect_mono (T.chart.indicator_nonneg S.integrable (fun v => (S.mem v).1) t.1) le _ _).trans
    (((t.lower c two (by linarith [(S.mem i).2])).defect_le (t.nonneg two.le)).trans ?_)
  have := pos i hi
  rw [t.size_eq]
  linarith [mul_le_mul hε (setIntegral_ge_of_const_le_real t.1 t.2 (half i hi) S.integrable.integrableOn) (by positivity)
    (by linarith)]

theorem volume_le (ample : IsAmple Z X₀ (e * ω)) (he : 0 < e) (hω : 0 ≤ ω) (pos : 0 < ∫ v, δ v) :
    volume {x ∈ strip u (u + 1) | e * ∫ v, δ v ≤ ∫ v in {v | T.frob v ^ j v * x ∉ Z}, δ v} ≤ .ofReal ω := by
  let F (x : Pt K) (v : T.Place) : ENNReal := Zᶜ.indicator 1 (T.frob v ^ j v * x) * .ofReal (δ v)
  have hF : Measurable (Function.uncurry F) := ((measurable_one.indicator ample.1.compl).comp
    ((S.measurable_pow.comp measurable_snd).mul measurable_fst)).mul (S.measurable.comp measurable_snd).ennreal_ofReal
  have nonneg {μ : Measure T.Place} : 0 ≤ᵐ[μ] δ := ae_of_all _ fun v => (S.mem v).1
  have each v : ∫⁻ x in strip u (u + 1), F x v ≤ .ofReal (e * ω) * .ofReal (δ v) := by
    obtain zero | pos := (S.mem v).1.eq_or_lt
    · simp [F, ← zero]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_left (le_trans ?_ (ample.volume_le (S.far pos))) _
    generalize T.frob v ^ j v = φ
    refine (lintegral_indicator_one (measurable_const_mul φ ample.1.compl)).trans_le ?_
    rw [Measure.restrict_apply' measurableSet_strip, ← measure_preimage_mul volume φ (_ \ Z)]
    exact measure_mono fun x ⟨a, b⟩ => ⟨⟨add_le_add le_rfl b.1, (add_le_add le_rfl b.2).trans_eq (add_assoc ..).symm⟩, a⟩
  have markov := mul_meas_ge_le_lintegral (μ := volume.restrict (strip u (u + 1))) (hF.lintegral_prod_right (ν := volume))
    (.ofReal (e * ∫ v, δ v))
  rw [lintegral_lintegral_swap hF.aemeasurable, Measure.restrict_apply' measurableSet_strip] at markov
  replace markov := markov.trans (lintegral_mono each)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ofReal_integral_eq_lintegral_ofReal S.integrable nonneg,
    ← ENNReal.ofReal_mul' pos.le, mul_right_comm, ENNReal.ofReal_mul' hω,
    ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (mul_pos he pos)).ne' ENNReal.ofReal_ne_top] at markov
  refine le_trans (measure_mono ?_) markov
  refine fun x ⟨m, le⟩ => ⟨(ENNReal.ofReal_le_ofReal le).trans_eq ?_, m⟩
  rw [ofReal_integral_eq_lintegral_ofReal S.integrable.integrableOn nonneg,
    ← lintegral_indicator (by exact S.measurable_pow.mul_const x ample.1.compl)]
  refine lintegral_congr fun v => ?_
  by_cases k : T.frob v ^ j v * x ∈ Z <;> simp [F, k]

end IsSystem

end Step

end FontaineMazurTheory.Local
