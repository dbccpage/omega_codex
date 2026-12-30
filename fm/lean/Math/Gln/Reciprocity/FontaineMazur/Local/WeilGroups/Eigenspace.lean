import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.Cesaro
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.Frequencies

noncomputable section

open MeasureTheory Real Set Filter Topology Module
open scoped Matrix

namespace FontaineMazurTheory.Local

open Groups

variable {K : Type} [Group K] [TowerGroup K] {κ : Measure (Pt K)} {q r : ℕ} {φ : Pt K} {ω : ℂ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

def twistedMean (κ : Measure (Pt K)) (q : ℕ) (ω : ℂ) (f : K → V) (n : ℕ) : V :=
  (n⁻¹ : ℝ) • ∑ j ∈ Finset.range n, ω⁻¹ ^ (j + 1) • ∫ x in ofDegree q (j + 1), f x.sheet ∂κ

namespace IsPrimeKernel

variable (h : IsPrimeKernel q κ) {f : K → V}
include h

theorem integrableOn_sheet (hf : Continuous f) (j : ℕ) : IntegrableOn (fun x => f x.sheet) (ofDegree q (j + 1)) κ :=
  h.integrableOn_of_isAway (isAway_ofDegree h.one_lt j.succ_pos) (by fun_prop)

theorem norm_term_le (big : 1 ≤ ‖ω‖) {M : ℝ} (le : ∀ k, ‖f k‖ ≤ M) (j : ℕ) :
    ‖ω⁻¹ ^ (j + 1) • ∫ x in ofDegree q (j + 1), f x.sheet ∂κ‖ ≤ M := by
  grw [norm_smul, norm_pow, norm_inv, ← big, inv_one, one_pow, one_mul,
    norm_setIntegral_le_of_norm_le_const (by simp [h.measure_ofDegree]) fun (x : Pt K) _ => le x.sheet,
    h.real_ofDegree j.succ_pos, mul_one]

theorem map_twistedMean {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] (L : V →L[ℂ] W)
    (hf : Continuous f) (n : ℕ) : L (twistedMean κ q ω f n) = twistedMean κ q ω (fun k => L (f k)) n := by
  simp only [twistedMean, L.map_smul_of_tower, map_sum, L.integral_comp_comm (h.integrableOn_sheet hf _)]

theorem tendsto_twistedMean_sub (big : 1 ≤ ‖ω‖) (hf : Continuous f) (mem : φ ∈ localSet κ) (u : φ.u = log q) :
    Tendsto (fun n => twistedMean κ q ω (fun k => f (φ.sheet * k)) n - ω • twistedMean κ q ω f n) atTop (𝓝 0) := by
  have ne : ω ≠ 0 := norm_pos_iff.1 (one_pos.trans_le big)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have near : Tendsto (fun j => (∫ x in ofDegree q (j + 1), f (φ.sheet * x.sheet) ∂κ) -
      ∫ x in ofDegree q (j + 1 + 1), f x.sheet ∂κ) atTop (𝓝 0) := by
    let e := (finBasis ℝ V).equivFunL
    refine e.toHomeomorph.isInducing.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun i => ?_)
    let L : V →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
    change Tendsto (fun j => L _) _ (𝓝 (L 0))
    simp only [map_sub, map_zero, ← L.integral_comp_comm (h.integrableOn_sheet hf _),
      ← L.integral_comp_comm (h.integrableOn_sheet (f := fun k => f (φ.sheet * k)) (by fun_prop) _)]
    exact (h.tendsto_integral_sub (L.continuous.comp hf) mem (m := 1) (by simpa)).comp (tendsto_add_atTop_nat 1)
  have first := (IsBoundedUnder.smul_tendsto_zero (f := fun j : ℕ => ω⁻¹ ^ (j + 1))
    (isBoundedUnder_of ⟨1, fun j => by simpa using inv_le_one_of_one_le₀ (one_le_pow₀ big)⟩) near).cesaro_smul
  let A (j : ℕ) := ω⁻¹ ^ (j + 1) • ∫ x in ofDegree q (j + 1), f x.sheet ∂κ
  have bound := h.norm_term_le big fun k => hM k trivial
  have second := ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).zero_smul_isBoundedUnder_le (g := fun n => A n - A 0)
    (isBoundedUnder_of ⟨_, fun n => norm_sub_le_of_le (bound n) (bound 0)⟩)).const_smul ω
  convert first.add second using 2 with n
  · rw [← Finset.sum_range_sub A]
    simp only [twistedMean, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, A]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ _ (j + 1)]
    match_scalars <;> field
  · simp

theorem tendsto_trace (big : 1 ≤ ‖ω‖) {U : K → V →L[ℂ] V} (cont : Continuous U) (mul : ∀ a b x, U (a * b) x = U a (U b x))
    {E : Submodule ℂ V} (hE : ∀ x, x ∈ E ↔ ∀ φ ∈ localSet κ, φ.u = log q → U φ.sheet x = ω • x) :
    Tendsto (twistedMean κ q ω fun k => LinearMap.trace ℂ V (U k)) atTop (𝓝 (finrank ℂ E)) := by
  have ne : ω ≠ 0 := norm_pos_iff.1 (one_pos.trans_le big)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn cont.continuousOn
  have := FiniteDimensional.proper ℂ (V →L[ℂ] V)
  refine (tendsto_iff_ultrafilter ..).2 fun 𝒰 top => ?_
  obtain ⟨B, -, (lim : Tendsto (twistedMean κ q ω U) (𝒰 : Filter ℕ) (𝓝 B))⟩ := (isCompact_closedBall 0 M).ultrafilter_le_nhds' (𝒰.map (twistedMean κ q ω U))
    (Ultrafilter.mem_map.2 <| univ_mem' fun n => mem_closedBall_zero_iff.2 (norm_cesaro_le (h.norm_term_le big fun k => hM k trivial) n))
  have value (x : V) : Tendsto (twistedMean κ q ω (U · x)) 𝒰 (𝓝 (B x)) :=
    (((ContinuousLinearMap.apply ℂ V x).continuous.tendsto B).comp lim).congr (h.map_twistedMean _ cont)
  have proj : LinearMap.IsProj E (B : V →ₗ[ℂ] V) := by
    refine ⟨fun x => (hE _).2 fun φ mem u => ?_, fun x mem => tendsto_nhds_unique (value x) (.mono_left ?_ top)⟩
    · have cx : Continuous (U · x) := by fun_prop
      have := (h.tendsto_twistedMean_sub big cx mem u).mono_left top
      simp only [mul, ← h.map_twistedMean (U φ.sheet) cx] at this
      exact sub_eq_zero.1 (tendsto_nhds_unique ((((U φ.sheet).continuous.tendsto _).comp (value x)).sub ((value x).const_smul ω)) this)
    obtain ⟨g, hg, ug⟩ := h.exists_mem 1
    have acts (j : ℕ) : ∀ φ ∈ localSet κ, φ ∈ ofDegree q (j + 1) → U φ.sheet x = ω ^ (j + 1) • x := by
      induction j with
      | zero => simpa using (hE x).1 mem
      | succ j ih =>
        intro φ hφ u
        rw [← inv_mul_cancel_right φ g, Pt.mul_sheet, mul, (hE x).1 mem g hg (by simpa using ug), map_smul,
          ih _ (h.mul_mem hφ (h.inv_mem hg)) (by simp [mem_ofDegree.1 u, ug]; ring), smul_smul, ← pow_succ']
    refine (tendsto_const_nhds.congr fun j => ?_).cesaro_smul
    rw [setIntegral_congr_ae (isCompact_ofDegree ..).measurableSet ((ae_mem_localSet κ).mono (acts j))]
    simp [h.real_ofDegree, ne]
  rw [← proj.trace]
  obtain ⟨L, eq⟩ : ∃ L : (V →L[ℂ] V) →L[ℂ] ℂ, ∀ A : V →L[ℂ] V, LinearMap.trace ℂ V A = L A :=
    ⟨(LinearMap.trace ℂ V ∘ₗ ContinuousLinearMap.coeLM ℂ).toContinuousLinearMap, fun _ => by simp⟩
  simp only [eq]
  exact ((L.continuous.tendsto B).comp lim).congr (h.map_twistedMean L cont)

theorem tendsto_matrix_trace (big : 1 ≤ ‖ω‖) {U : K → Matrix (Fin r) (Fin r) ℂ} (cont : Continuous U)
    (mul : ∀ a b, U (a * b) = U a * U b) {E : Submodule ℂ (Fin r → ℂ)}
    (hE : ∀ x, x ∈ E ↔ ∀ φ ∈ localSet κ, φ.u = log q → U φ.sheet *ᵥ x = ω • x) :
    Tendsto (twistedMean κ q ω fun k => (U k).trace) atTop (𝓝 (finrank ℂ E)) := by
  simpa using h.tendsto_trace big (U := fun k => (U k).toLin'.toContinuousLinearMap)
    (continuous_clm_apply.2 fun _ => cont.matrix_mulVec continuous_const) (by simp [mul]) hE

end IsPrimeKernel

variable {Λ : DepthSpace} {G : Ground Λ} {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]

open ProbabilityTheory in
theorem Sites.setIntegral_total (T : Sites K Λ) {A : Set (Pt K)} (hA : IsAway A) {f : Pt K → V} (hf : Continuous f) :
    Integrable (fun v => ∫ x in A, f x ∂T.kernel v) ∧ ∫ x in A, f x ∂T.total = ∫ v, ∫ x in A, f x ∂T.kernel v := by
  have : Integrable (A.indicator f) ((⟨T.kernel, T.measurable_kernel⟩ ∘ₖ Kernel.const Unit volume) ()) :=
    (hf.continuousOn.integrableOn_of_subset_isCompact hA.1 hA.measurableSet subset_rfl (T.total_ne_top hA)).integrable_indicator
      hA.measurableSet
  simp only [← integral_indicator hA.measurableSet]
  exact ⟨this.integral_comp, Kernel.integral_comp this⟩

namespace Tower

variable (T : Tower K Ω G) (hq : q.Prime) (big : 1 ≤ ‖ω‖) {U : K → Matrix (Fin r) (Fin r) ℂ} (cont : Continuous U)
  (mul : ∀ a b, U (a * b) = U a * U b) {E : T.Place → Submodule ℂ (Fin r → ℂ)}
  (hE : ∀ v x, x ∈ E v ↔ ∀ φ ∈ localSet (T.kernel v), φ.u = log q → U φ.sheet *ᵥ x = ω • x)
  {α : Multiset ℂ} (small : ∀ a ∈ α, ‖a‖ ≤ 1)
  (terms : ∀ j > 0, ∫ x in ofDegree q j, (U x.sheet).trace ∂T.total = log q * (α.map (· ^ j)).sum)
include hq big cont mul hE small terms

theorem integral_finrank : IntegrableOn (fun v => (finrank ℂ (E v) : ℝ)) {v | T.prime v = q} ∧
    ∫ v in {v | T.prime v = q}, (finrank ℂ (E v) : ℝ) = log q * α.count ω := by
  have ne : ω ≠ 0 := norm_pos_iff.1 (one_pos.trans_le big)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn cont.matrix_trace.continuousOn
  have := isFiniteMeasure_restrict.2 ((T.volume_prime hq).trans_ne ENNReal.ofReal_ne_top)
  have prime := (ae_restrict_iff' (measurableSet_eq_fun T.measurable_prime measurable_const)).2 (T.ae_isPrimeKernel hq)
  have fubini (j : ℕ) := T.setIntegral_total (isAway_ofDegree hq.one_lt j.succ_pos) (f := fun x => (U x.sheet).trace) (by fun_prop)
  have int (j : ℕ) := ((fubini j).1.fun_smul (ω⁻¹ ^ (j + 1))).restrict (s := {v | T.prime v = q})
  have meas (n : ℕ) := ((integrable_finset_sum (.range n) fun j _ => int j).fun_smul (n⁻¹ : ℝ)).1
  have each := prime.mono fun v h => h.tendsto_matrix_trace big cont mul (hE v)
  have lim := tendsto_integral_of_dominated_convergence _ meas (integrable_const M)
    (fun n => prime.mono fun v h => norm_cesaro_le (h.norm_term_le big fun k => hM k trivial) n) each
  have mean (j : ℕ) : ∫ v in {v | T.prime v = q}, ∫ x in ofDegree q (j + 1), (U x.sheet).trace ∂T.kernel v =
      log q * (α.map (· ^ (j + 1))).sum := by
    rw [← terms _ j.succ_pos, (fubini j).2]
    exact setIntegral_eq_integral_of_ae_compl_eq_zero (T.ae_kernel_ofDegree.mono fun v h other =>
      setIntegral_measure_zero _ ((h q _ hq j.succ_pos).trans (if_neg other)))
  simp only [integral_smul, integral_finset_sum _ fun j _ => int j, Nat.succ_eq_add_one, mean] at lim
  refine ⟨Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae _ meas each).re r
    (.of_forall fun v => by simpa using (E v).finrank_le), Complex.ofReal_injective ?_⟩
  rw [← integral_complex_ofReal]
  refine tendsto_nhds_unique lim ?_
  clear lim mean terms
  induction α using Multiset.induction with
  | empty => simp
  | cons a α ih =>
    convert ((tendsto_cesaro_pow (x := a / ω) (by grw [norm_div, small a (by simp), ← big, div_one])).const_mul
      (log q * (a / ω))).add (ih fun b m => small b (by simp [m])) using 2
    · simp only [Multiset.map_cons, Multiset.sum_cons, Complex.real_smul, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    · obtain rfl | other := eq_or_ne a ω
      · simp [ne]; ring
      · simp [div_eq_one_iff_eq ne, other, other.symm]

theorem le_count {m : ℕ} (le : ∀ᵐ v, T.prime v = q → m ≤ finrank ℂ (E v)) : m ≤ α.count ω := by
  obtain ⟨int, eq⟩ := T.integral_finrank hq big cont mul hE small terms
  have pos := Primes.log_prime_pos hq
  have := setIntegral_mono_on_ae (integrableOn_const (C := (m : ℝ)) ((T.volume_prime hq).trans_ne ENNReal.ofReal_ne_top)) int
    (measurableSet_eq_fun T.measurable_prime measurable_const) (le.mono fun v h above => Nat.cast_le.2 (h above))
  simpa [eq, Measure.real, T.volume_prime hq, pos, pos.le] using this

end Tower

end FontaineMazurTheory.Local
