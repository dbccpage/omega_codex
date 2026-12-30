import Mathlib

noncomputable section

open MeasureTheory Set Filter Function

namespace GlobalDeRham

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}

theorem exists_pieces (hS : MeasurableSet S) (ne0 : μ S ≠ 0) (fin : μ S ≠ ⊤) {part : X → ℕ} (hpart : Measurable part)
    {ι : Type*} [Countable ι] (A : ι → Set X) (meas : ∀ i, MeasurableSet (A i))
    (big : μ {v | v ∈ S ∧ ∀ i, v ∉ A i} ≤ μ S / 2) :
    ∃ (t : Finset ℕ) (B : ℕ → Set X), Pairwise (Disjoint on B) ∧
      (∀ j ∈ t, MeasurableSet (B j) ∧ B j ⊆ S ∧ μ (B j) ≠ 0 ∧ (∃ n, ∀ v ∈ B j, part v = n) ∧ ∃ i, B j ⊆ A i) ∧
      μ.real S / 4 < ∑ j ∈ t, μ.real (B j) := by
  classical
  have half : μ S / 2 < μ S := ENNReal.half_lt_self ne0 fin
  have ne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : {v | v ∈ S ∧ ∀ i, v ∉ A i} = S := by ext v; simp
    rw [this] at big
    exact half.not_ge big
  obtain ⟨e, he⟩ := exists_surjective_nat (ι × ℕ)
  let C : ℕ → Set X := fun j => S ∩ A (e j).1 ∩ part ⁻¹' {(e j).2}
  have mC : ∀ j, MeasurableSet (C j) := fun j => (hS.inter (meas _)).inter (hpart (.singleton _))
  have mB : ∀ j, MeasurableSet (disjointed C j) := MeasurableSet.disjointed mC
  have sB : ∀ j, disjointed C j ⊆ C j := disjointed_subset C
  have fB : ∀ j, μ (disjointed C j) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top fin (measure_mono fun v hv => (sB j hv).1.1)
  have cover : S ⊆ {v | v ∈ S ∧ ∀ i, v ∉ A i} ∪ ⋃ j, disjointed C j := by
    intro v hv
    by_cases h : ∀ i, v ∉ A i
    · exact Or.inl ⟨hv, h⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      obtain ⟨j, hj⟩ := he (i, part v)
      refine Or.inr ?_
      rw [iUnion_disjointed]
      exact mem_iUnion.2 ⟨j, by simp [C, hj, hv, hi]⟩
  have le : μ S / 2 ≤ ∑' j, μ (disjointed C j) := by
    have h1 : μ S / 2 + μ S / 2 ≤ μ S / 2 + ∑' j, μ (disjointed C j) := by
      rw [ENNReal.add_halves]
      exact (measure_mono cover).trans ((measure_union_le _ _).trans (add_le_add big (measure_iUnion_le _)))
    exact (ENNReal.add_le_add_iff_left (half.trans_le le_top).ne).1 h1
  have lt : μ S / 2 / 2 < ∑' j, μ (disjointed C j) :=
    (ENNReal.half_lt_self (ENNReal.half_pos ne0).ne' (half.trans_le le_top).ne).trans_le le
  rw [ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at lt
  obtain ⟨t, ht⟩ := lt
  refine ⟨t.filter fun j => μ (disjointed C j) ≠ 0, disjointed C, disjoint_disjointed C, fun j hj => ?_, ?_⟩
  · exact ⟨mB j, fun v hv => (sB j hv).1.1, (Finset.mem_filter.1 hj).2, ⟨(e j).2, fun v hv => (sB j hv).2⟩,
      (e j).1, fun v hv => (sB j hv).1.2⟩
  · rw [Finset.sum_filter_of_ne (p := fun j => μ (disjointed C j) ≠ 0) (f := fun j => μ.real (disjointed C j))
      (fun j _ h h0 => h (by simp [Measure.real, h0]))]
    have := (ENNReal.toReal_lt_toReal (ht.trans_le le_top).ne (ENNReal.sum_ne_top.2 fun j _ => fB j)).2 ht
    rw [ENNReal.toReal_sum fun j _ => fB j] at this
    simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat] at this
    simp only [Measure.real]
    linarith

theorem exists_least_ratio (t : Finset ℕ) (x m : ℕ → ℝ) {M : ℝ} (hM : 0 < M) (pos : ∀ j ∈ t, 0 < m j)
    (nonneg : ∀ j ∈ t, 0 ≤ x j) (lt : M / 4 < ∑ j ∈ t, m j) :
    ∃ j ∈ t, x j / m j ≤ 4 / M * ∑ i ∈ t, x i := by
  have ne : t.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp only [Finset.sum_empty] at lt
    linarith
  obtain ⟨j, hj, min⟩ := t.exists_min_image (fun j => x j / m j) ne
  refine ⟨j, hj, ?_⟩
  have r : 0 ≤ x j / m j := div_nonneg (nonneg j hj) (pos j hj).le
  have h1 : x j / m j * ∑ i ∈ t, m i ≤ ∑ i ∈ t, x i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => (le_div_iff₀ (pos i hi)).1 (min i hi)
  have h2 : x j / m j * (M / 4) ≤ ∑ i ∈ t, x i := (mul_le_mul_of_nonneg_left lt.le r).trans h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hM]
  linarith

theorem exists_piece (hS : MeasurableSet S) (ne0 : μ S ≠ 0) (fin : μ S ≠ ⊤) {part : X → ℕ} (hpart : Measurable part)
    {ι : Type*} [Countable ι] (A : ι → Set X) (meas : ∀ i, MeasurableSet (A i))
    (big : μ {v | v ∈ S ∧ ∀ i, v ∉ A i} ≤ μ S / 2) {Band : Set X → Prop}
    (hBandProperty : ∀ B, MeasurableSet B → B ⊆ S → μ B ≠ 0 → Band B) (P : ι → Set X → ℝ → Prop)
    (hP : ∀ i B, Band B → B ⊆ A i → ∀ᶠ u in atTop, P i B u) (start : ℝ) (ex : ℝ → Set X → ℝ)
    (nonneg : ∀ u B, Band B → 0 ≤ ex u B) :
    ∃ (B : Set X) (u : ℝ), Band B ∧ start ≤ u ∧ (∃ n, ∀ v ∈ B, part v = n) ∧ (∃ i, P i B u) ∧
      ∀ c : ℝ, (∀ u ≥ start, ∀ (t : Finset ℕ) (D : ℕ → Set X), (∀ i ∈ t, Band (D i)) → Pairwise (Disjoint on D) →
        ∑ i ∈ t, ex u (D i) ≤ c) → ex u B / μ.real B ≤ 4 / μ.real S * c := by
  obtain ⟨t, B, dj, hB, lt⟩ := exists_pieces hS ne0 fin hpart A meas big
  have band : ∀ j ∈ t, Band (B j) := fun j hj => hBandProperty _ (hB j hj).1 (hB j hj).2.1 (hB j hj).2.2.1
  have ev : ∀ᶠ u in atTop, ∀ j ∈ t, ∃ i, P i (B j) u := (eventually_all_finset t).2 fun j hj => by
    obtain ⟨i, hi⟩ := (hB j hj).2.2.2.2
    exact (hP i _ (band j hj) hi).mono fun u hu => ⟨i, hu⟩
  obtain ⟨u, hu, le⟩ := (ev.and (eventually_ge_atTop start)).exists
  have hM : 0 < μ.real S := ENNReal.toReal_pos ne0 fin
  obtain ⟨j, hj, least⟩ := exists_least_ratio t (fun j => ex u (B j)) (fun j => μ.real (B j)) hM
    (fun j hj => ENNReal.toReal_pos (hB j hj).2.2.1 (ne_top_of_le_ne_top fin (measure_mono (hB j hj).2.1)))
    (fun j hj => nonneg u _ (band j hj)) lt
  exact ⟨B j, u, band j hj, le, (hB j hj).2.2.2.1, hu j hj, fun c hc =>
    least.trans (mul_le_mul_of_nonneg_left (hc u le t B band dj) (by positivity))⟩

theorem exists_choice (hS : MeasurableSet S) (ne0 : μ S ≠ 0) (fin : μ S ≠ ⊤) {part : ℕ → X → ℕ}
    (hpart : ∀ k, Measurable (part k)) {ι : ℕ → Type*} [∀ k, Countable (ι k)] (A : ∀ k, ι k → Set X)
    (meas : ∀ k i, MeasurableSet (A k i)) (big : ∀ᶠ k in atTop, μ {v | v ∈ S ∧ ∀ i, v ∉ A k i} ≤ μ S / 2)
    {Band : Set X → Prop} (hBandProperty : ∀ B, MeasurableSet B → B ⊆ S → μ B ≠ 0 → Band B)
    (P : ∀ k, ι k → Set X → ℝ → Prop)
    (hP : ∀ᶠ k in atTop, ∀ i B, Band B → B ⊆ A k i → ∀ᶠ u in atTop, P k i B u) (start : ℕ → ℝ)
    (ex : ℕ → ℝ → Set X → ℝ) (nonneg : ∀ k u B, Band B → 0 ≤ ex k u B)
    (sum_le : ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ u ≥ start k, ∀ (t : Finset ℕ) (D : ℕ → Set X),
      (∀ i ∈ t, Band (D i)) → Pairwise (Disjoint on D) → ∑ i ∈ t, ex k u (D i) ≤ ε * k) :
    ∃ (B : ℕ → Set X) (u : ℕ → ℝ), (∀ k, Band (B k)) ∧ (∀ k, start k ≤ u k) ∧ (∀ k, ∃ n, ∀ v ∈ B k, part k v = n) ∧
      (∀ᶠ k in atTop, ∃ i, P k i (B k) (u k)) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ex k (u k) (B k) / μ.real (B k) ≤ ε * k := by
  have key (k : ℕ) : ∃ (B : Set X) (u : ℝ), Band B ∧ start k ≤ u ∧ (∃ n, ∀ v ∈ B, part k v = n) ∧
      ((μ {v | v ∈ S ∧ ∀ i, v ∉ A k i} ≤ μ S / 2 ∧ ∀ i B, Band B → B ⊆ A k i → ∀ᶠ u in atTop, P k i B u) →
        ∃ i, P k i B u) ∧
      ∀ c : ℝ, (∀ u ≥ start k, ∀ (t : Finset ℕ) (D : ℕ → Set X), (∀ i ∈ t, Band (D i)) → Pairwise (Disjoint on D) →
        ∑ i ∈ t, ex k u (D i) ≤ c) → ex k u B / μ.real B ≤ 4 / μ.real S * c := by
    by_cases h : μ {v | v ∈ S ∧ ∀ i, v ∉ A k i} ≤ μ S / 2 ∧ ∀ i B, Band B → B ⊆ A k i → ∀ᶠ u in atTop, P k i B u
    · obtain ⟨B, u, h1, h2, h3, h4, h5⟩ :=
        exists_piece hS ne0 fin (hpart k) (A k) (meas k) h.1 hBandProperty (P k) h.2 (start k) (ex k) (nonneg k)
      exact ⟨B, u, h1, h2, h3, fun _ => h4, h5⟩
    · obtain ⟨B, u, h1, h2, h3, -, h5⟩ :=
        exists_piece hS ne0 fin (hpart k) (fun _ : Unit => univ) (fun _ => .univ) (by simp) hBandProperty (fun _ _ _ => True)
          (fun _ _ _ _ => .of_forall fun _ => trivial) (start k) (ex k) (nonneg k)
      exact ⟨B, u, h1, h2, h3, fun h' => (h h').elim, h5⟩
  choose B u h1 h2 h3 h4 h5 using key
  refine ⟨B, u, h1, h2, h3, (big.and hP).mono h4, fun ε pos => ?_⟩
  have hM : 0 < μ.real S := ENNReal.toReal_pos ne0 fin
  filter_upwards [sum_le (μ.real S / 4 * ε) (by positivity)] with k hk
  refine (h5 k _ hk).trans_eq ?_
  field_simp

theorem depth_range (u θ : ℝ) (k : ℕ) (range : Real.exp (-1 - √k) ≤ θ ∧ θ ≤ Real.exp (-1)) :
    Real.exp (u - 1 - √k) ≤ Real.exp u * θ ∧ Real.exp u * θ ≤ Real.exp (u - 1) := by
  have e1 : Real.exp (u - 1 - √k) = Real.exp u * Real.exp (-1 - √k) := by rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (u - 1) = Real.exp u * Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
  rw [e1, e2]
  exact ⟨mul_le_mul_of_nonneg_left range.1 (Real.exp_pos u).le, mul_le_mul_of_nonneg_left range.2 (Real.exp_pos u).le⟩

theorem hyperfilter_le : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

end GlobalDeRham
