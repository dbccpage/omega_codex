import Gln.GaussianModel.Ramanujan.Automorphic.BoundedForms.ConvolutionGrowth
import Gln.GaussianModel.Ramanujan.Automorphic.BoundedForms.Statement

noncomputable section
namespace RamanujanBound.Cusp.Bounded
open NumberField MeasureTheory Measure GaussianFoundations.Ideles RamanujanBound.Statement Matrix Topology Filter Function
open scoped Pointwise ENNReal

section
variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X] [MeasurableSpace X]
  (ν : Measure X) [SMulInvariantMeasure G X ν] {B C : Set G}

theorem doubling (b : B ∈ 𝓝 1) (c : IsCompact C) : ∃ N : ℕ, ∀ x : X, ν ((· • x) '' C) ≤ N * ν ((· • x) '' B) := by
  obtain ⟨s, h⟩ := compact_covered_by_mul_left_translates c ⟨1, mem_interior_iff_mem_nhds.2 b⟩
  refine ⟨s.card, fun x => (measure_mono ?_).trans ((measure_biUnion_finset_le s fun g => (g • ·) ⁻¹' ((· • x) '' B)).trans (by simp))⟩
  rintro _ ⟨c, m, rfl⟩
  obtain ⟨g, p, q⟩ := Set.mem_iUnion₂.1 (h m)
  exact Set.mem_biUnion p ⟨_, q, mul_smul ..⟩

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSMul₂ G X] [SFinite ν] [SigmaCompactSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  {F : X → ℝ≥0∞}

theorem lintegral_mul_ball_le (m : Measurable F) (s : MeasurableSet (B * C)) (x : X) :
    (∫⁻ h in C, F (h⁻¹ • x) ∂μ) * ν ((· • x) '' B) ≤ (∫⁻ x, F x ∂ν) * μ (B * C) := by
  have k : Measurable (uncurry fun (x : X) (h : G) => F (h⁻¹ • x)) := by fun_prop
  have : ∫⁻ x, ∫⁻ h in B * C, F (h⁻¹ • x) ∂μ ∂ν = (∫⁻ x, F x ∂ν) * μ (B * C) := by
    simp only [lintegral_lintegral_swap k.aemeasurable, fun h : G => (measurePreserving_smul h ν).lintegral_comp m, setLIntegral_const]
  refine le_trans ?_ ((mul_meas_ge_le_lintegral k.lintegral_prod_right (∫⁻ h in C, F (h⁻¹ • x) ∂μ)).trans_eq this)
  gcongr
  rintro _ ⟨b, o, rfl⟩
  refine le_of_le_of_eq ?_ ((measurePreserving_mul_left μ b).setLIntegral_comp_preimage s (by fun_prop))
  simpa [mul_smul] using lintegral_mono_set (t := (b * ·) ⁻¹' (B * C)) fun c => Set.mul_mem_mul o

theorem lintegral_pow_le [LocallyCompactSpace G] [T2Space G] [MulAction.IsPretransitive G X] [NeZero ν] (m : Measurable F) (i : ∫⁻ x, F x ∂ν ≠ ⊤)
    {T : Set G} (t : IsCompact T) (x : X) :
    ∃ N : ℕ, ∀ C, IsCompact C → ∃ A ≠ ⊤, ∀ a ∈ T, ∀ k : ℕ, ∫⁻ h in C, F (h⁻¹ • a ^ k • x) ∂μ ≤ A * N ^ k := by
  obtain ⟨B, b, nhd⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨N, h⟩ := doubling ν nhd (b.mul t.inv)
  have pos : ν ((· • x) '' B) ≠ 0 := fun z => NeZero.ne (ν .univ) <| by
    rw [← (MulAction.surjective_smul G x).range_eq, ← Set.image_univ, ← iUnion_compactCovering, Set.image_iUnion]
    exact measure_iUnion_null fun k => (doubling ν nhd (isCompact_compactCovering G k)).elim fun N h => by simpa [z] using h x
  refine ⟨N, fun C c => ⟨_, ENNReal.div_ne_top (ENNReal.mul_ne_top i ((b.mul c).measure_ne_top (μ := μ))) pos, fun a o k => ?_⟩⟩
  have : ν ((· • x) '' B) ≤ N ^ k * ν ((· • a ^ k • x) '' B) := by
    induction k with
    | zero => simp
    | succ k e =>
      grw [e, pow_succ, mul_assoc, ← h]
      gcongr _ * ν ?_
      rintro _ ⟨b, m, rfl⟩
      exact ⟨_, Set.mul_mem_mul m (Set.inv_mem_inv.2 o), by simp [pow_succ', mul_smul]⟩
  rw [← ENNReal.mul_div_right_comm, ENNReal.le_div_iff_mul_le (.inl pos) (.inr (by finiteness [(b.mul c).measure_ne_top (μ := μ)]))]
  grw [this, mul_left_comm, lintegral_mul_ball_le ν μ m (b.mul c).measurableSet, mul_comm]

end

variable {n : ℕ} {E : Type} [Field E] [NumberField E] {f : GA n E → ℝ} {φ : GA n E → ℂ}

variable (E) in
theorem exists_pow (t : Fin n → ℝ) : ∃ a ∈ torus (n := n) E '' Metric.closedBall 0 1, ∀ h : GA n E,
    ((torus E t * h)⁻¹ : GA n E) = h⁻¹ • a ^ (⌊spread t⌋₊ + 1) • ((1 : GA n E) : _ ⧸ centreMulRational n E) := by
  obtain ⟨z, u, l, e⟩ := exists_shift E t
  have p (u : Fin n → ℝ) (k : ℕ) : torus E u ^ k = torus E ((k : ℝ) • u) := by
    induction k with
    | zero => simp
    | succ k e => rw [pow_succ, e, Nat.cast_succ, add_smul, one_smul, torus_add]
  replace l := l.trans (Nat.lt_succ_floor _).le
  refine ⟨_, ⟨((⌊spread t⌋₊ + 1 : ℕ) : ℝ)⁻¹ • -u, ?_, rfl⟩, fun h => QuotientGroup.eq.2 (Subgroup.mem_sup_left ⟨z, ?_⟩)⟩
  · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_natCast, norm_neg]; exact inv_mul_le_one_of_le₀ l (Nat.cast_nonneg _)
  · rw [p, smul_inv_smul₀ (by positivity), torus_neg, e]; simp only [smul_eq_mul]; group

def MeanGrows (s : ℝ) (φ : GA n E → ℂ) : Prop :=
  ∀ C, IsCompact C → ∃ A ≥ 0, ∀ t, ∫⁻ h in C, ‖φ (torus E t * h)‖ₑ ∂haar ≤ .ofReal (A * Real.exp (s * spread t))

theorem exists_meanGrows [MeasurableSpace (_ ⧸ centreMulRational n E)] [BorelSpace (_ ⧸ centreMulRational n E)]
    {ν : Measure (_ ⧸ centreMulRational n E)} [NeZero ν] [SigmaFinite ν] [SMulInvariantMeasure (GA n E) _ ν] {F : _ → ℝ}
    (m : Measurable F) (i : MemLp F 2 ν) (e : ∀ᵐ g ∂haar, ‖φ g‖ = F (QuotientGroup.mk g⁻¹)) : ∃ s, MeanGrows s φ := by
  obtain ⟨N, h⟩ := lintegral_pow_le ν haar (m.pow_const 2).enorm i.integrable_sq.2.ne
    ((isCompact_closedBall 0 1).image (continuous_torus (n := n) (E := E))) (1 : GA n E)
  have one : (1 : ℝ) ≤ N + 1 := by simp
  refine ⟨Real.log (N + 1), fun C c => ?_⟩
  obtain ⟨A, ne, h⟩ := h C c
  refine ⟨(haar.real C + A.toReal) * (N + 1), by positivity, fun t => ?_⟩
  obtain ⟨a, o, p⟩ := exists_pow E t
  specialize h a o (⌊spread t⌋₊ + 1)
  simp only [← p] at h
  calc _ ≤ ∫⁻ h in C, 1 + ‖F ↑(torus E t * h)⁻¹ ^ 2‖ₑ ∂haar :=
        lintegral_mono_ae <| ae_restrict_of_ae <| ((measurePreserving_mul_left haar (torus E t)).quasiMeasurePreserving.ae e).mono fun h e => by
          rw [← e, ← ofReal_norm, Real.enorm_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith only [sq_nonneg (‖φ (torus E t * h)‖ - 1)])
    _ ≤ .ofReal (haar.real C + A.toReal * N ^ (⌊spread t⌋₊ + 1)) := by
      grw [lintegral_add_left measurable_const, h, setLIntegral_one, ENNReal.ofReal_add (by positivity) (by positivity),
        ofReal_measureReal c.measure_ne_top]
      simp [ne]
    _ ≤ _ := ENNReal.ofReal_le_ofReal <| by
      rw [← Real.rpow_def_of_pos (by positivity)]
      grw [← Real.rpow_le_rpow_of_exponent_le one (Nat.floor_le spread_nonneg), Real.rpow_natCast, mul_assoc, ← pow_succ', add_mul]
      gcongr
      exacts [le_mul_of_one_le_right measureReal_nonneg (one_le_pow₀ one), by simp]

theorem MeanGrows.locallyIntegrable {s} (G : MeanGrows s φ) (m : Measurable φ) : LocallyIntegrable φ haar :=
  locallyIntegrable_iff.2 fun C c => have ⟨_, _, h⟩ := G C c
    ⟨m.aestronglyMeasurable, by simpa only [torus_zero, one_mul, HasFiniteIntegral] using (h 0).trans_lt ENNReal.ofReal_lt_top⟩

theorem MeanGrows.conv {s} (G : MeanGrows s φ) (k : IsKernel f) : Grows s (conv f φ) := by
  intro C c
  obtain ⟨A, p, a⟩ := G _ (c.mul k.2)
  obtain ⟨B, b⟩ := k.2.exists_bound_of_continuous k.1
  have q := (norm_nonneg _).trans (b 1)
  refine ⟨B * A, fun t _ c m => (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_⟩
  grw [conv_mul_eq f m, ofReal_norm, enorm_integral_le_lintegral_enorm, mul_assoc, ENNReal.ofReal_mul q, ← a,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun h => by grw [enorm_smul, ← ofReal_norm, b]

end RamanujanBound.Cusp.Bounded
