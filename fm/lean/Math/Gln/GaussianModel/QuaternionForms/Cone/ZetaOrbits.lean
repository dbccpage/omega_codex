import Gln.GaussianModel.QuaternionForms.Cone.ConeFromCrossingMeasure

noncomputable section
namespace QuaternionForms.Cone
open MeasureTheory Set Filter
open GaussianFoundations.Zeros (primeMeasure)
open GaussianFoundations.Motives.Conductors (atom_eq)
open scoped ENNReal
variable {s : Set ℝ} {t : ℝ}

theorem le_measure {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] (Y : Shape D) (m : MeasurableSet s)
    (h : ∀ ξ ∈ s, Real.exp (-ξ / 2) ≤ t) : .ofReal ((1 + t) ^ 2)⁻¹ * haar D (pos ⁻¹' s) ≤ Y.measure 1 1 (pos ⁻¹' s) := by
  rw [Shape.measure, withDensity_apply _ (measurable_pos m), ← setLIntegral_const]
  refine setLIntegral_mono' (measurable_pos m) fun σ k => Y.density_one_one σ ▸ le_trans ?_ (le_newton ..)
  simp only [norm_one, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, Real.abs_exp]
  gcongr; exact h _ k

theorem eventually_small : ∀ᶠ ξ in atTop, Real.exp (-ξ / 2) ≤ 1 / 4 :=
  (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const two_pos)).eventually_le_const (by simp)

theorem exists_multiple (p : 0 < t) : ∃ n : ℕ, 0 < n ∧ Real.exp (-(n * t) / 2) ≤ 1 / 4 :=
  ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const p).eventually eventually_small)).exists

theorem Spot.exists_window (v : Spot) : ∃ s ⊆ v.own, MeasurableSet s ∧ v.measure s = 1 ∧ ∀ ξ ∈ s, Real.exp (-ξ / 2) ≤ 1 / 4 := by
  obtain _ | p := v
  · obtain ⟨t, p, h⟩ := ((eventually_gt_atTop 0).and (eventually_forall_ge_atTop.2 eventually_small)).exists
    exact ⟨Icc t (t + 1) ∩ own none, inter_subset_right, measurableSet_Icc.inter (measurableSet _), (measure_congr (t := Icc t (t + 1))
      ((ae_mem_own_none_of_noAtoms (ν := volume) (by simp)).mono fun ξ k => propext (and_iff_left_of_imp fun m => k (p.trans_le m.1)))).trans (by simp), fun ξ m => h ξ m.1.1⟩
  obtain ⟨n, z, h⟩ := exists_multiple (log_prime_pos p)
  have m : n * Real.log p ∈ periods p := ⟨n, by simp⟩
  exact ⟨{n * Real.log p}, by simp [own_prime_eq_Ioi_inter_periods, z, log_prime_pos, m], .singleton _, by simp [measure, m], by simpa only [mem_singleton_iff, forall_eq]⟩

theorem Spot.periods_injective : Function.Injective fun v : Spot => (v.periods : Set ℝ) := by
  suffices ∀ (v : Spot) (p : Nat.Primes), (v.periods : Set ℝ) = periods p → v = p by
    rintro v (_ | p) e; exacts [by cases v; exacts [rfl, (this _ _ e.symm).symm], this v p e]
  intro v p e
  obtain ⟨s, sub, -, one, -⟩ := v.exists_window
  obtain ⟨ξ, m⟩ := nonempty_of_measure_ne_zero (one.trans_ne one_ne_zero)
  exact by_contra fun n => (sub m).2 (mem_iUnion₂.2 ⟨p, n, e.le (sub m).1.2⟩)

theorem exists_equiv {I : Type} {G : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, Scaled (G i)]
    (Y : ∀ i, Shape (G i)) {vol : I → ℝ} (line : ∀ i, Scaled.Line (G i) → vol i = 1) (cyc : ∀ i ℓ, Scaled.Cyclic (G i) ℓ → vol i = ℓ)
    (sum : ∀ s ⊆ Ioi 0, MeasurableSet s → primeMeasure s = ∑' i, .ofReal (vol i) * (Y i).measure 1 1 (pos ⁻¹' s)) :
    ∃ e : I ≃ Spot, ∀ i, range (pos : G i → ℝ) = (e i).periods := by
  have spot (i) : ∃ v : Spot, range (pos : G i → ℝ) = v.periods ∧ vol i = v.vol := by
    obtain h | ⟨ℓ, h⟩ := Scaled.line_or_cyclic (G i)
    · exact ⟨none, h.range_eq, line i h⟩
    obtain ⟨θ, e⟩ := h.exists_frobenius
    have low {n : ℕ} (z : 0 < n) {t} (l : Real.exp (-(n * ℓ) / 2) ≤ t) : .ofReal (ℓ * ((1 + t) ^ 2)⁻¹) ≤ primeMeasure {n * ℓ} := by
      have := h.haar_fibre (θ ^ n)
      rw [pos_pow, e] at this
      grw [sum _ (by simpa [h.pos]) (.singleton _), ← ENNReal.le_tsum i, ← le_measure (t := t) (Y i) (.singleton _) (by simpa), cyc i ℓ h, ENNReal.ofReal_mul h.pos.le]
      erw [this, mul_one]
    have atom := (low one_pos le_rfl).trans_lt' (ENNReal.ofReal_pos.2 (mul_pos h.pos (by positivity)))
    obtain ⟨n, rfl, q⟩ : ∃ n : ℕ, Real.log n = ℓ ∧ IsPrimePow n := by
      simpa [GaussianFoundations.Zeros.primeMeasure_singleton, ArithmeticFunction.vonMangoldt_pos_iff] using atom.ne'
    obtain ⟨p, j, hp, z, rfl⟩ := (isPrimePow_nat_iff n).1 q
    obtain ⟨n, y, l⟩ := exists_multiple h.pos
    replace low := low y l
    rw [Nat.cast_pow, Real.log_pow, ← mul_assoc, ← Nat.cast_mul, atom_eq hp (by positivity), ENNReal.ofReal_le_ofReal_iff hp.log_pos.le] at low
    obtain rfl : j = 1 := Nat.eq_of_le_of_lt_succ z (by rify; nlinarith [hp.log_pos])
    rw [pow_one] at h
    exact ⟨some ⟨p, hp⟩, h.range_eq.trans (congrArg range (funext fun _ => (zsmul_eq_mul ..).symm)), cyc i _ h⟩
  choose e per eq using spot
  refine ⟨.ofBijective e (Function.bijective_iff_existsUnique _ |>.2 fun v => ?_), per⟩
  obtain ⟨s, sub, m, one, small⟩ := v.exists_window
  have p : s ⊆ Ioi 0 := fun _ k => (sub k).1.1
  have mass (i) : haar (G i) (pos ⁻¹' s) = (e i).measure s := by rw [← Spot.map_haar (per i), Measure.map_apply measurable_pos m]
  replace sum := sum s p m
  rw [← Measure.restrict_eq_self _ sub, Spot.primeMeasure_restrict_own, Measure.smul_apply, withDensity_apply _ m, Measure.restrict_restrict_of_subset p, smul_eq_mul] at sum
  refine existsUnique_of_exists_of_unique (by_contra fun n => ?_) fun i j x y => by_contra fun n => ?_
  · replace sum := sum.trans (ENNReal.tsum_eq_zero.2 fun i => mul_eq_zero_of_right _ (withDensity_absolutelyContinuous _ _ ((mass i).trans ?_)))
    · have := (setLIntegral_mono' m fun ξ k => ENNReal.one_le_ofReal.2 (v.one_le_density (p k))).trans_eq
        ((mul_eq_zero.1 sum).resolve_left (by simp [v.vol_pos]))
      simp [one] at this
    rcases f : e i with _ | q
    · obtain _ | q := v; exacts [(n ⟨i, f⟩).elim, ((Spot.countable q).mono fun _ k => (sub k).1.2).measure_zero volume]
    · exact measure_eq_zero_iff_ae_notMem.2 (ae_restrict_of_forall_mem (Spot.countable q).measurableSet fun ξ a b =>
        (sub b).2 (mem_iUnion₂.2 ⟨q, fun k => n ⟨i, f.trans k.symm⟩, a⟩))
  classical
  have le := (ENNReal.sum_le_tsum {i, j}).trans sum.ge
  have up : ∫⁻ ξ in s, .ofReal (v.density ξ) ∂v.measure ≤ ∫⁻ _ in s, .ofReal (5 / 4) ∂v.measure := setLIntegral_mono' m fun ξ k => ENNReal.ofReal_le_ofReal <| by
    cases v; exacts [inv_le_of_inv_le₀ (by simp) (by grw [small ξ k]; norm_num), by norm_num [Spot.density]]
  grw [Finset.sum_pair n, ← le_measure (Y i) m small, ← le_measure (Y j) m small, up] at le
  rw [mass, mass, eq, eq, x, y, setLIntegral_const, one, ← mul_add, ENNReal.mul_le_mul_iff_right (by simp [v.vol_pos]) (by simp), mul_one, mul_one,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at le
  norm_num at le

end QuaternionForms.Cone
