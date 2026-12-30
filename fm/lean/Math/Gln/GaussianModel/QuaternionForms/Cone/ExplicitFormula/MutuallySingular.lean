import Gln.GaussianModel.QuaternionForms.Cone.Defs

noncomputable section
namespace QuaternionForms.Cone
open GaussianFoundations Zeros MeasureTheory Set
variable {Z : Flow} {κ ν : Measure Z} {D : Spot → Subgroup Z} {μ : Spot → Measure Z} {s : Set ℝ}

theorem log_prime_pos (p : Nat.Primes) : 0 < Real.log p := p.2.log_pos
theorem Spot.vol_pos (v : Spot) : 0 < v.vol := by cases v <;> simp [vol, log_prime_pos]

theorem eq_of_mul_log {p q : Nat.Primes} {m n : ℤ} (ne : n ≠ 0) (e : m * Real.log q = n * Real.log p) : q = p := by
  have : q.1 ^ m.natAbs = p.1 ^ n.natAbs := Nat.cast_injective (R := ℝ) <| Real.log_injOn_pos (by simp [q.2.pos]) (by simp [p.2.pos]) <| by
    simpa [abs_of_pos (log_prime_pos _)] using congrArg abs e
  exact Subtype.ext (Nat.prime_eq_prime_of_dvd_pow p.2 q.2 ((dvd_pow_self _ (by simpa)).trans this.symm.dvd)).symm

theorem lintegral_conjMean [SFinite ν] {f : Z → ENNReal} (m : Measurable f) (c : ∀ x y, f (x * y) = f (y * x)) :
    ∫⁻ z, f z ∂conjMean ν = ∫⁻ z, f z ∂ν := by
  rw [conjMean, lintegral_map m (by fun_prop), lintegral_prod _ (by fun_prop)]
  simp [c _ _⁻¹]

theorem conjMean_restrict [SFinite ν] (m : MeasurableSet s) : (conjMean ν).restrict (Z.pos ⁻¹' s) = conjMean (ν.restrict (Z.pos ⁻¹' s)) := by
  rw [conjMean, conjMean, Measure.restrict_map (by fun_prop) (Z.measurable_pos m)]
  conv_rhs => rw [← (haar Z).restrict_univ, Measure.prod_restrict]
  congr 2; ext; simp [Z.pos_mul]

theorem sigmaFinite_of (one : ∀ᵐ z ∂ν, z ≠ 1) (fin : ∀ {C}, IsCompact C → 1 ∉ C → ν C < ⊤) : SigmaFinite ν := by
  have : LocallyCompactSpace ({1}ᶜ : Set Z) := isOpen_compl_singleton.locallyCompactSpace
  obtain ⟨C, c, e⟩ := isSigmaCompact_iff_sigmaCompactSpace.2 (inferInstance : SigmaCompactSpace ({1}ᶜ : Set Z))
  exact Measure.sigmaFinite_of_countable ((countable_range C).insert {1}) (forall_mem_insert.2 ⟨(measure_eq_zero_iff_ae_notMem.2 one).trans_lt (by simp),
    forall_mem_range.2 fun n => fin (c n) fun m => e.le (mem_iUnion_of_mem n m) rfl⟩) (by rw [sUnion_insert, sUnion_range, e, union_compl_self])

namespace Splits
variable (h : Splits κ D μ)
include h

theorem sigmaFinite (v) : SigmaFinite (μ v) := sigmaFinite_of ((h.mem v).mono fun _ => And.right) (h.finite v)

theorem ae_pos (v) : ∀ᵐ z ∂μ v, Z.pos z ∈ v.periods := (h.mem v).mono fun z m => (h.periods v).le ⟨z, m.1, rfl⟩

theorem null_countable (c : s.Countable) : μ none (Z.pos ⁻¹' s) = 0 := (measure_preimage_eq_zero_iff_of_countable c).2 fun t _ => h.null t

theorem lintegral_eq {f : Z → ENNReal} (m : Measurable f) (c : ∀ x y, f (x * y) = f (y * x)) : ∫⁻ z, f z ∂κ = ∑' v, ∫⁻ z, f z ∂μ v := by
  have := h.sigmaFinite
  simp only [h.sum, lintegral_sum_measure, lintegral_conjMean m c]

theorem restrict_eq (m : MeasurableSet s) {v} (z : ∀ w ≠ v, μ w (Z.pos ⁻¹' s) = 0) :
    κ.restrict (Z.pos ⁻¹' s) = conjMean ((μ v).restrict (Z.pos ⁻¹' s)) := by
  have := h.sigmaFinite
  ext A a
  rw [h.sum, Measure.restrict_sum_of_countable, Measure.sum_apply _ a, tsum_eq_single v, conjMean_restrict m]
  intro w n
  rw [conjMean_restrict m, Measure.restrict_zero_set (z w n)]; simp [conjMean]

theorem restrict_prime (p : Nat.Primes) {n : ℤ} (ne : n ≠ 0) :
    κ.restrict (Z.pos ⁻¹' {n * Real.log p}) = conjMean ((μ p).restrict (Z.pos ⁻¹' {n * Real.log p})) := by
  refine h.restrict_eq (.singleton _) ?_
  rintro (_ | q) d
  · exact h.null _
  refine measure_eq_zero_iff_ae_notMem.2 ((h.ae_pos q).mono fun z ⟨m, e⟩ k => d (congrArg _ (eq_of_mul_log (m := m) ne ?_)))
  simpa using e.trans k

theorem restrict_infinity : κ.restrict {z | ∀ (p : Nat.Primes) (n : ℤ), Z.pos z ≠ n * Real.log p} = conjMean (μ none) := by
  have c := countable_range fun x : Nat.Primes × ℤ => x.2 * Real.log x.1
  convert h.restrict_eq c.measurableSet.compl (v := none) ?_ using 2
  · ext; simp [eq_comm]
  · exact (Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 (h.null_countable c))).symm
  rintro (_ | q) d
  · cases d rfl
  exact measure_eq_zero_iff_ae_notMem.2 ((h.ae_pos q).mono fun z ⟨m, e⟩ k => k ⟨(q, m), by simpa using e⟩)

end Splits
end QuaternionForms.Cone
