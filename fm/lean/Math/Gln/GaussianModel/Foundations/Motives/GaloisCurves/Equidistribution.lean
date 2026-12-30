import Gln.GaussianModel.Foundations.Integers.Main
import Gln.GaussianModel.Foundations.Statement.Towers

noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Filter Topology Set Integers MeasureTheory
variable {Z : Flow} {f g : Z → ℝ}

theorem exists_eq_zero_of_pos_notMem_Icc (k : HasCompactSupport f) : ∃ r ≥ 0, ∀ z, Z.pos z ∉ Icc (-r) r → f z = 0 := by
  obtain ⟨r, p, h⟩ := (k.image Z.continuous_pos).isBounded.exists_pos_norm_le
  exact ⟨r, p.le, fun z n => image_eq_zero_of_notMem_tsupport fun m => n (abs_le.1 (h _ ⟨z, m, rfl⟩))⟩

theorem exists_lie_above (c : Continuous f) (k : HasCompactSupport f) {a : ℝ} (l : ∫ z, f z < a) :
    ∃ (Z' : Flow) (q : Z.Hom Z') (g : Z' → ℝ), Z'.Lie ∧ Continuous g ∧ HasCompactSupport g ∧ f ≤ g ∘ q ∧ ∫ z, g z < a := by
  obtain ⟨r, r0, zero⟩ := exists_eq_zero_of_pos_notMem_Icc k
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt (sub_pos.2 l) (r + r)
  obtain ⟨δ, d, near⟩ := Metric.uniformContinuous_iff.1 (k.uniformContinuous_of_continuous c) ε e
  obtain ⟨Z', q, lie, ker⟩ := exists_lie_hom (Metric.ball_mem_nhds (1 : Z) d)
  let g z := sSup (f '' (q ⁻¹' {z}))
  have eq z : g (q z) = sSup ((fun u => f (z * u)) '' (q ⁻¹' {1})) := by
    rw [← image_image f, image_mul_left]; simp [g, preimage, inv_mul_eq_one, eq_comm (a := q z)]
  have cpt z := q.isProperMap.isCompact_preimage (isCompact_singleton (x := z))
  have cg : Continuous g := q.isOpenQuotientMap.continuous_comp_iff.1 (((cpt 1).continuous_sSup (by fun_prop)).congr fun z => (eq z).symm)
  have out z (n : Z'.pos z ∉ Icc (-r) r) : g z = 0 := by
    simp only [g]
    rw [image_congr (s := q ⁻¹' {z}) fun u (m : q u = z) => zero u (by simpa [← m] using n), Nonempty.image_const (s := q ⁻¹' {z}) (q.surjective z), csSup_singleton]
  have kg := HasCompactSupport.intro (Z'.isCompact_setOf_pos_mem_Icc (-r) r) out
  refine ⟨Z', q, g, lie, cg, kg, fun z => le_csSup ((cpt _).image c).bddAbove ⟨z, rfl, rfl⟩, ?_⟩
  have m : MeasurableSet (Z.pos ⁻¹' Icc (-r) r) := Z.measurable_pos measurableSet_Icc
  have i := (integrableOn_const (C := ε) (μ := volume) (Z.isCompact_setOf_pos_mem_Icc (-r) r).measure_ne_top).integrable_indicator m
  rw [← q.measurePreserving.map_eq, integral_map q.measurePreserving.aemeasurable cg.aestronglyMeasurable]
  refine (integral_mono (q.measurePreserving.integrable_comp_of_integrable (cg.integrable_of_hasCompactSupport kg))
    ((c.integrable_of_hasCompactSupport k).add i) fun z => ?_).trans_lt ?_
  · by_cases h : Z.pos z ∈ Icc (-r) r
    · refine (eq z).trans_le (csSup_le ⟨_, 1, by simp, rfl⟩ (forall_mem_image.2 fun u m => ?_))
      rw [Pi.add_apply, indicator_of_mem (by exact h)]
      linarith [(abs_lt.1 (near (a := z * u) (b := z) (by simpa [← dist_mul_left z u] using ker u m))).2]
    · rw [Pi.add_apply, indicator_of_notMem (by exact h)]; simp [zero z h, out (q z) (by rwa [q.pos_map])]
  · rw [integral_add' (c.integrable_of_hasCompactSupport k) i, integral_indicator_const _ (by exact m), Measure.real, Z.volume_pos_mem_Icc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    linarith

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {θ : PrimePlace L → Z}

theorem equidistributed_of_lie (m : Measurable θ) (pos : ∀ x, Z.pos (θ x) = Real.log x.1)
    (h : ∀ (Z' : Flow) (q : Z.Hom Z'), Z'.Lie → Equidistributed D (q ∘ θ)) : Equidistributed D θ := by
  let term (f : Z → ℝ) t (p : Nat.Primes) := Real.log p / p * ∫ v, f (Z.real (-t) * θ (p, v)) ∂placesOver D p
  have sum {f} (k : HasCompactSupport f) t : Summable (term f t) := by
    obtain ⟨r, -, z⟩ := exists_eq_zero_of_pos_notMem_Icc k
    refine summable_zero.congr_cofinite ((tendsto_log_prime.eventually_gt_atTop (t + r)).mono fun p l => ?_)
    simp [term, show ∀ v, f (Z.real (-t) * θ (p, v)) = 0 from fun v => z _ (by simp [pos, l])]
  have int {f : Z → ℝ} (c : Continuous f) (k : HasCompactSupport f) t p : Integrable (fun v => f (Z.real (-t) * θ (p, v))) (placesOver D p) :=
    let ⟨C, b⟩ := c.bounded_above_of_compact_support k
    .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) C (.of_forall fun _ => b _)
  have up {f : Z → ℝ} (c : Continuous f) (k : HasCompactSupport f) {a} (l : ∫ z, f z < a) : ∀ᶠ t in atTop, ∑' p, term f t p < a := by
    obtain ⟨Z', q, g, lie, cg, kg, le, l⟩ := exists_lie_above c k l
    have k' : HasCompactSupport (g ∘ q) := .intro (q.isProperMap.isCompact_preimage kg) fun _ n => image_eq_zero_of_notMem_tsupport (f := g) n
    have : Tendsto (fun t => ∑' p, term (g ∘ q) t p) atTop (𝓝 (∫ z, g z)) := by simpa [term] using h Z' q lie g cg kg
    exact (this.eventually_lt_const l).mono fun t => LE.le.trans_lt <| (sum k t).tsum_le_tsum (g := term (g ∘ q) t)
      (fun p => mul_le_mul_of_nonneg_left (integral_mono (int c k t p) (int (cg.comp (map_continuous q)) k' t p) fun _ => le _) (weight_pos p).le) (sum k' t)
  refine fun f c k => tendsto_order.2 ⟨fun a l => ?_, fun a => up c k⟩
  simpa [term, integral_neg, tsum_neg] using up (f := -f) c.neg k.neg (a := -a) (by simpa [integral_neg])

end GaussianFoundations.Motives.GaloisCurveConstruction
