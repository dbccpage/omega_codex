import Gln.PadicHodgeTheory.DeRham.PeriodRings.CyclotomicPeriod

noncomputable section

namespace DeRhamLocal.CycloAux

open Filter Topology

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

theorem one_lt_p : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
theorem q_pos : (0 : ℝ) < 𝐪 := inv_pos.2 (lt_trans one_pos one_lt_p)
theorem q_lt_one : 𝐪 < 1 := inv_lt_one_of_one_lt₀ one_lt_p

theorem norm_pow_sub_one_le {A : Type} [NormedRing A] [IsUltrametricDist A] {x : A} (h : ‖x‖ ≤ 1) (l : ℕ) :
    ‖x ^ l - 1‖ ≤ ‖x - 1‖ := by
  induction l with
  | zero => simp
  | succ l ih =>
    have e : x ^ (l + 1) - 1 = x * (x ^ l - 1) + (x - 1) := by rw [mul_sub, pow_succ', mul_one]; abel
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) h).trans ih)

theorem norm_eq_of_sub_lt {A : Type} [NormedAddCommGroup A] [IsUltrametricDist A] {a b : A}
    (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have e : a = (a - b) + b := by abel
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne, max_eq_right h.le]

variable {B : Type} [NontriviallyNormedField B] [IsUltrametricDist B] [NormedAlgebra ℚ_[p] B]

theorem norm_zpow_sub_one_le {w : B} (h : ‖w‖ = 1) (i : ℤ) : ‖w ^ i - 1‖ ≤ ‖w - 1‖ := by
  have w0 : w ≠ 0 := by rintro rfl; simp at h
  obtain ⟨l, rfl | rfl⟩ := i.eq_nat_or_neg
  · simpa using norm_pow_sub_one_le h.le l
  · have e : w ^ (-(l : ℤ)) - 1 = -((w ^ l)⁻¹ * (w ^ l - 1)) := by
      rw [zpow_neg, zpow_natCast]; field_simp; ring
    rw [e, norm_neg, norm_mul, norm_inv, norm_pow, h]
    simpa using norm_pow_sub_one_le h.le l

omit [IsUltrametricDist B] in
theorem norm_term {T : B} {c : ℚ_[p]} (hc : c ≠ 0) (i : ℤ) : ‖c • T ^ i‖ = 𝐪 ^ c.valuation * ‖T‖ ^ i := by
  rw [norm_smul, norm_zpow, Padic.norm_eq_zpow_neg_valuation hc, inv_zpow']

omit [IsUltrametricDist B] in
theorem eq_of_norm_term_eq {T : B} {α : ℝ} (irr : Irrational α) (hT : ‖T‖ = 𝐪 ^ α) {c d : ℚ_[p]} {i k : ℤ}
    (hc : c ≠ 0) (hd : d ≠ 0) (h : ‖c • T ^ i‖ = ‖d • T ^ k‖) : i = k := by
  rw [norm_term hc, norm_term hd, hT, ← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_intCast,
    ← Real.rpow_intCast, ← Real.rpow_mul q_pos.le, ← Real.rpow_mul q_pos.le, ← Real.rpow_add q_pos,
    ← Real.rpow_add q_pos, Real.rpow_right_inj q_pos q_lt_one.ne] at h
  by_contra ne
  have := irr.mul_intCast (m := i - k) (sub_ne_zero.2 ne)
  exact this.ne_int (d.valuation - c.valuation) (by push_cast; linarith)

theorem exists_dominant_sum {T : B} {α : ℝ} (irr : Irrational α) (hT : ‖T‖ = 𝐪 ^ α) (s : Finset ℤ)
    (c : ℤ → ℚ_[p]) {i : ℤ} (hi : i ∈ s) (ne : c i ≠ 0) :
    ∃ j ∈ s, c j ≠ 0 ∧ (∀ k ∈ s, ‖c k • T ^ k‖ ≤ ‖c j • T ^ j‖) ∧
      ‖∑ k ∈ s, c k • T ^ k - c j • T ^ j‖ < ‖c j • T ^ j‖ := by
  have T0 : T ≠ 0 := by
    rw [← norm_pos_iff, hT]; exact Real.rpow_pos_of_pos q_pos _
  obtain ⟨j, hj, mx⟩ := s.exists_max_image (fun k => ‖c k • T ^ k‖) ⟨i, hi⟩
  have pos : 0 < ‖c j • T ^ j‖ :=
    lt_of_lt_of_le (norm_pos_iff.2 (smul_ne_zero ne (zpow_ne_zero _ T0))) (mx i hi)
  have cj : c j ≠ 0 := by rintro e; simp [e] at pos
  refine ⟨j, hj, cj, mx, ?_⟩
  rw [← Finset.add_sum_erase s _ hj, add_sub_cancel_left]
  refine Finset.sum_induction _ (fun x => ‖x‖ < ‖c j • T ^ j‖) (fun a b ha hb => ?_) (by simpa only [norm_zero] using pos) ?_
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  · intro k hk
    obtain ⟨kj, ks⟩ := Finset.mem_erase.1 hk
    by_cases ck : c k = 0
    · simpa only [ck, zero_smul, norm_zero] using pos
    · exact lt_of_le_of_ne (mx k ks) fun e => kj (eq_of_norm_term_eq irr hT ck cj e)

theorem norm_term_le {T : B} {α : ℝ} (irr : Irrational α) (hT : ‖T‖ = 𝐪 ^ α) (s : Finset ℤ)
    (c : ℤ → ℚ_[p]) {i : ℤ} (hi : i ∈ s) : ‖c i • T ^ i‖ ≤ ‖∑ k ∈ s, c k • T ^ k‖ := by
  by_cases ne : c i = 0
  · simp [ne]
  obtain ⟨j, -, -, mx, lt⟩ := exists_dominant_sum irr hT s c hi ne
  rw [norm_eq_of_sub_lt lt]; exact mx i hi

omit [IsUltrametricDist B] in
theorem exists_laurent {E : B} (T0 : E - 1 ≠ 0) {a : B} (h : a ∈ Algebra.adjoin ℚ_[p] {E, (E - 1)⁻¹}) :
    ∃ (s : Finset ℤ) (c : ℤ → ℚ_[p]), a = ∑ k ∈ s, c k • (E - 1) ^ k := by
  set M := Submodule.span ℚ_[p] (Set.range fun k : ℤ => (E - 1) ^ k) with hM
  have mem : ∀ k : ℤ, (E - 1) ^ k ∈ M := fun k => Submodule.subset_span ⟨k, rfl⟩
  have mul : M * M ≤ M := by
    rw [hM, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
    have := mem (i + k)
    rwa [zpow_add₀ T0] at this
  have : a ∈ M := by
    induction h using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · simpa using add_mem (mem 1) (mem 0)
      · simpa using mem (-1)
    | algebraMap r => simpa [Algebra.algebraMap_eq_smul_one] using M.smul_mem r (mem 0)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul (Submodule.mul_mem_mul hx hy)
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 this
  exact ⟨c.support, c, rfl⟩

theorem exists_dominant_closure {E : B} {α : ℝ} (irr : Irrational α) (hT : ‖E - 1‖ = 𝐪 ^ α) {a : B}
    (h : a ∈ (Algebra.adjoin ℚ_[p] {E, (E - 1)⁻¹}).topologicalClosure) (ne : a ≠ 0) :
    ∃ (c : ℚ_[p]) (j : ℤ), c ≠ 0 ∧ ‖a - c • (E - 1) ^ j‖ < ‖c • (E - 1) ^ j‖ := by
  have T0 : E - 1 ≠ 0 := by
    rw [← norm_pos_iff, hT]; exact Real.rpow_pos_of_pos q_pos _
  obtain ⟨b, hb, lt⟩ := Metric.mem_closure_iff.1 h ‖a‖ (norm_pos_iff.2 ne)
  rw [dist_comm, dist_eq_norm] at lt
  have eq := norm_eq_of_sub_lt lt
  obtain ⟨s, c, rfl⟩ := exists_laurent T0 hb
  have b0 : ∑ k ∈ s, c k • (E - 1) ^ k ≠ 0 := by rw [← norm_pos_iff, eq]; exact norm_pos_iff.2 ne
  obtain ⟨i, hi, ci⟩ := Finset.exists_ne_zero_of_sum_ne_zero b0
  obtain ⟨j, -, cj, -, lt'⟩ := exists_dominant_sum irr hT s c hi (left_ne_zero_of_smul ci)
  refine ⟨c j, j, cj, ?_⟩
  rw [norm_sub_rev, ← eq, norm_eq_of_sub_lt lt'] at lt
  have := IsUltrametricDist.norm_add_le_max (a - ∑ k ∈ s, c k • (E - 1) ^ k)
    (∑ k ∈ s, c k • (E - 1) ^ k - c j • (E - 1) ^ j)
  rw [sub_add_sub_cancel] at this
  exact this.trans_lt (max_lt lt lt')

theorem inv_mem_closure {E : B} {α : ℝ} (irr : Irrational α) (hT : ‖E - 1‖ = 𝐪 ^ α) {a : B}
    (h : a ∈ (Algebra.adjoin ℚ_[p] {E, (E - 1)⁻¹}).topologicalClosure) :
    a⁻¹ ∈ (Algebra.adjoin ℚ_[p] {E, (E - 1)⁻¹}).topologicalClosure := by
  by_cases ne : a = 0
  · simp [ne]
  obtain ⟨c, j, c0, lt⟩ := exists_dominant_closure irr hT h ne
  set K := (Algebra.adjoin ℚ_[p] {E, (E - 1)⁻¹}).topologicalClosure
  have h1 : E - 1 ∈ K :=
    sub_mem (Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin (by simp))) (one_mem _)
  have h2 : (E - 1)⁻¹ ∈ K := Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin (by simp))
  have hz : ((E - 1) ^ j)⁻¹ ∈ K := by
    obtain ⟨l, rfl | rfl⟩ := j.eq_nat_or_neg
    · simpa using pow_mem h2 l
    · simpa using pow_mem h1 l
  have hu : (c • (E - 1) ^ j)⁻¹ ∈ K := by rw [smul_inv₀]; exact K.smul_mem hz _
  set u := c • (E - 1) ^ j
  have pos : 0 < ‖u‖ := (norm_nonneg _).trans_lt lt
  have u0 : u ≠ 0 := norm_pos_iff.1 pos
  have hx : ‖1 - a * u⁻¹‖ < 1 := by
    have : 1 - a * u⁻¹ = -(a - u) / u := by field_simp; ring
    rwa [this, norm_div, norm_neg, div_lt_one pos]
  have xm : 1 - a * u⁻¹ ∈ K := sub_mem (one_mem _) (mul_mem h hu)
  have lim := (hasSum_geometric_of_norm_lt_one hx).tendsto_sum_nat
  have : (1 - (1 - a * u⁻¹))⁻¹ ∈ K := (Subalgebra.isClosed_topologicalClosure _).mem_of_tendsto lim
    (Eventually.of_forall fun n => sum_mem fun i _ => pow_mem xm i)
  have e : a⁻¹ = (1 - (1 - a * u⁻¹))⁻¹ * u⁻¹ := by rw [sub_sub_cancel]; field_simp
  rw [e]; exact mul_mem this hu

theorem norm_map_sub_le {E : B} {α : ℝ} (irr : Irrational α) (hT : ‖E - 1‖ = 𝐪 ^ α) (f : B →ₐ[ℚ_[p]] B)
    (iso : ∀ b, ‖f b‖ = ‖b‖) (cont : Continuous f) {a : B}
    (h : a ∈ (Algebra.adjoin ℚ_[p] {E, (E - 1)⁻¹}).topologicalClosure) :
    ‖f a - a‖ * ‖E - 1‖ ≤ ‖f E - E‖ * ‖a‖ := by
  have pos : 0 < ‖E - 1‖ := by rw [hT]; exact Real.rpow_pos_of_pos q_pos _
  have T0 : E - 1 ≠ 0 := norm_pos_iff.1 pos
  have closed : IsClosed {a : B | ‖f a - a‖ * ‖E - 1‖ ≤ ‖f E - E‖ * ‖a‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine closure_minimal (fun b hb => ?_) closed h
  obtain ⟨s, c, rfl⟩ := exists_laurent T0 hb
  have eE : f E - E = f (E - 1) - (E - 1) := by simp
  rw [Set.mem_ofPred_eq, eE]
  set T := E - 1
  have hw : ‖f T / T‖ = 1 := by rw [norm_div, iso, div_self pos.ne']
  rw [map_sum, ← Finset.sum_sub_distrib, ← norm_mul, Finset.sum_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk => ?_
  have e : (f (c k • T ^ k) - c k • T ^ k) * T = (((f T / T) ^ k - 1) * T) * (c k • T ^ k) := by
    have := zpow_ne_zero k T0
    rw [map_smul, map_zpow₀, div_zpow, Algebra.smul_def, Algebra.smul_def]; field_simp
  have e' : f T - T = (f T / T - 1) * T := by field_simp
  rw [e, e', norm_mul, norm_mul, norm_mul]
  gcongr
  · exact norm_zpow_sub_one_le hw k
  · exact norm_term_le irr hT s c hk

end DeRhamLocal.CycloAux
