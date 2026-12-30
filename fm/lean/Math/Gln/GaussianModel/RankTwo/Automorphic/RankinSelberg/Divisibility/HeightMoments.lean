import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.PointMass.PrimitiveVectors
import Gln.GaussianModel.RankTwo.Automorphic.StandardLFunction.TateConvergence

noncomputable section
namespace Automorphic.Rankin
open NumberField Filter Topology ComplexConjugate GaussianFoundations.Ideles RankTwoForms.Statement
open MeasureTheory hiding integral
open Complex (I)
open mixedEmbedding (mixedSpace)
open scoped SchwartzMap Classical
variable {F : Type} [Field F] [NumberField F]
open scoped ENNReal Pointwise Matrix
variable {σ : ℝ}

theorem finite_of_cover {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} (ν : Measure Y) [SFinite μ] [SFinite ν] {M : X → ℝ≥0∞}
    (k : X × Y → ℝ≥0∞) (m : Measurable k) {b : Y → ℝ} (i : Integrable b ν) {c C D : ℝ≥0∞} (p : c ≠ 0) (q : C ≠ ⊤) (r : D ≠ ⊤)
    (l : ∀ᵐ x ∂μ, M x * c ≤ C * ∫⁻ y, k (x, y) ∂ν) (h : ∀ y, ∫⁻ x, k (x, y) ∂μ ≤ .ofReal (b y) * D) : ∫⁻ x, M x ∂μ < ⊤ := by
  refine ENNReal.lt_top_of_mul_ne_top_left (((lintegral_mul_const_le ..).trans (lintegral_mono_ae l)).trans_lt ?_).ne p
  rw [lintegral_const_mul' _ _ q, lintegral_lintegral_swap (f := fun x y => k (x, y)) m.aemeasurable]
  refine ENNReal.mul_lt_top q.lt_top ((lintegral_mono h).trans_lt ?_)
  rw [lintegral_mul_const' _ _ r]; exact ENNReal.mul_lt_top i.lintegral_lt_top r.lt_top

theorem finite_height (S : Finset (Place F)) (p : 0 < σ) {Φ : (Fin 2 → Adele F) → ℂ} (r : Tate.Rapid Φ) {Ω : Set (GA F)} (o : IsCompact Ω)
    {X : Set (Fin 2 → Adele F)} {M : (Fin 2 → Adele F) → ℝ≥0∞} {C : ℝ≥0∞} (f : C ≠ ⊤)
    (h : ∀ᵐ y ∂volume.restrict X, ∃ d ∈ unitsOff S, ∃ k ∈ Ω, y = d.1 • k.1 1 ∧ M y ≤ C * .ofReal (inorm d ^ (σ - 2))) :
    ∫⁻ y in X, ‖Φ y‖ₑ * M y < ⊤ := by
  have w : Continuous fun t : Idele F => inorm t ^ (σ - 2) := continuous_inorm.rpow_const fun t => .inl (inorm_pos t).ne'
  obtain ⟨V, n, s, v⟩ := local_compact_nhds (inter_mem (isOpen_unitsOff.mem_nhds (unitsOff S).one_mem)
    ((w.tendsto 1).eventually_const_le (u := 1 / 2) (by norm_num)))
  have o' := (v.prod o).image (f := fun z => diagonalGL 1 z.1⁻¹ * z.2) (by fun_prop)
  have z := o'.image (f := fun g : GA F => g.1 1) (continuous_pi (Units.continuous_val.matrix_elem 1))
  obtain ⟨N, n0, e⟩ := r.le_envelope o'
  obtain ⟨B, b⟩ := exists_nat_gt (Module.finrank ℚ F * σ)
  have i := integrableOn_envelope_rpow (S := S) n0 p b
  obtain ⟨D, d0, e⟩ := e B
  set Z := (fun g : GA F => g.1 1) '' _
  have c := r.continuous
  refine finite_of_cover _ ({q : _ × Idele F | q.2⁻¹.1 • q.1 ∈ Z}.indicator fun q => .ofReal (‖Φ q.1‖ * (2 * inorm q.2 ^ (σ - 2))))
    (.indicator (.ennreal_ofReal (by fun_prop)) (z.isClosed.preimage (by fun_prop)).measurableSet) (i.const_mul (2 * D))
    (Measure.measure_pos_of_mem_nhds volume n).ne' f (z.measure_lt_top (μ := volume)).ne (h.mono ?_) fun t => ?_
  · rintro y ⟨d, m, k, a, e, l⟩
    have sub : (d⁻¹ * ·) ⁻¹' V ⊆ unitsOff S := fun t h => (mul_mem_cancel_left (inv_mem m)).1 (s h).1
    grw [l]
    rw [mul_left_comm, mul_assoc, ← measure_preimage_mul _ d⁻¹, ← Measure.restrict_eq_self _ sub,
      ← lintegral_indicator_const (v.measurableSet.preimage (by fun_prop))]
    refine mul_le_mul_right (lintegral_mono (Set.indicator_le' (fun t m => ?_) (by simp))) _
    obtain ⟨t, rfl⟩ := mul_left_surjective d t
    rw [Set.mem_preimage, inv_mul_cancel_left] at m
    rw [Set.indicator_of_mem, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    · gcongr
      rw [map_mul, Real.mul_rpow (inorm_pos d).le (inorm_pos t).le]
      nlinarith [(s m).2.out, Real.rpow_pos_of_pos (inorm_pos d) (σ - 2)]
    refine ⟨_, ⟨(t, k), ⟨m, a⟩, rfl⟩, funext fun j => ?_⟩
    simp [e, Matrix.mul_apply, mul_assoc]
  have vol : volume ((t⁻¹.1 • ·) ⁻¹' Z) = .ofReal (inorm t ^ 2) * volume Z := by
    simp [(preserving_idele_smul t⁻¹).measure_preimage z.measurableSet.nullMeasurableSet]
  refine (lintegral_mono' Measure.restrict_le_self fun y => ?_).trans ((lintegral_indicator_const_le ((t⁻¹.1 • ·) ⁻¹' Z)
    (.ofReal (D * Tate.envelope N B t.1 * (2 * inorm t ^ (σ - 2))))).trans_eq ?_)
  · refine Set.indicator_apply_le' (fun m => ?_) (by simp)
    rw [Set.indicator_of_mem (by exact m)]
    obtain ⟨g, m, q⟩ := m
    have := inorm_pos t
    gcongr
    have a : ![0, t.1] ᵥ* g.1 = y := funext fun j => by simp [Matrix.vecMul, dotProduct, show g.1 1 = _ from q]
    have b : Tate.envelope N B (0 : Adele F) = 1 := by simp [Tate.envelope]
    simpa only [a, Fin.prod_univ_two, Matrix.cons_val_zero, b, one_mul, Matrix.cons_val_one] using e g m ![0, t.1]
  rw [vol, ← mul_assoc, ← ENNReal.ofReal_mul' (sq_nonneg _), Real.rpow_sub (inorm_pos t), Real.rpow_two]
  have := inorm_pos t
  congr 2; field_simp

end Automorphic.Rankin
