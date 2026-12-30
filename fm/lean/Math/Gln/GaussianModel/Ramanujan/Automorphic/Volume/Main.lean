import Gln.GaussianModel.Ramanujan.Automorphic.Volume.Reduction
import Gln.GaussianModel.MaassForms.Adelic.Measure.FundamentalDomain

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Cusp
open NumberField MeasureTheory GaussianFoundations.Ideles Matrix
open scoped Classical Pointwise Topology

namespace Volume
variable (n : ℕ) (E : Type) [Field E] [NumberField E]

abbrev rational : Subgroup (AdelicSpecialLinear n E) := globalSL.range

theorem injective : Function.Injective (globalSL (n := n) (E := E)) := fun _ _ e =>
  Matrix.SpecialLinearGroup.ext _ _ fun i j => AdeleRing.algebraMap_injective (𝓞 E) E congr($e i j)

instance : Countable (rational n E) := (Set.countable_range globalSL).to_subtype

instance : DiscreteTopology (rational n E) := by
  have (i j : Fin n) : ∀ᶠ g : rational n E in 𝓝 1, g.1 i j - (1 : AdelicSpecialLinear n E) i j ∈ cube E 2⁻¹ :=
    (((continuous_subtype_val.comp continuous_subtype_val).matrix_elem i j).sub continuous_const).tendsto' (1 : rational n E) 0
      (sub_self _) (cube_mem_nhds (by simp))
  refine discreteTopology_of_isOpen_singleton_one (isOpen_iff_mem_nhds.2 ?_)
  rintro _ rfl
  filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 (this i)]
  rintro ⟨_, γ, rfl⟩ h
  obtain rfl : γ = 1 := Matrix.SpecialLinearGroup.ext _ _ fun i j => sub_eq_zero.1 <|
    eq_zero_of_mem_cube (by simpa [one_apply] using h i j) two_inv_lt_one
  simp

theorem summable_prod {f : ℤ → ℝ} (s : Summable f) : Summable fun m : Fin n → ℤ => ∏ i, f (m i) := by
  induction n with
  | zero => exact .of_finite
  | succ n ih => simpa [← (Fin.consEquiv _).summable_iff, Function.comp_def, Fin.prod_univ_succ] using summable_mul_of_summable_norm s.norm ih.norm

variable {n}

theorem many (t : Fin n → ℝ) (h : ∑ i, t i = 0) : ∃ S : Finset (rational n E), Real.exp ‖t‖ ≤ S.card ∧
    ∀ γ ∈ S, ∀ i j, dilate E (t j - t i) * γ.1 i j ∈ cube E 1 := by
  have one (i j) : dilate E (t j - t i) * (1 : Matrix _ _ (Adele E)) i j ∈ cube E 1 := by
    rw [one_apply]; split_ifs <;> simp [*, cube, norm_le_iff_normAtPlace, -norm_one]
  obtain rfl | ne := eq_or_ne t 0
  · exact ⟨{1}, by simp, fun γ m => Finset.mem_singleton.1 m ▸ one⟩
  have : Nonempty (Fin n) := (Function.ne_iff.1 ne).nonempty
  obtain ⟨i, a⟩ := Finite.exists_max t
  obtain ⟨j, b⟩ := Finite.exists_min t
  have p : 0 ≤ t i := not_lt.1 fun l => (Finset.sum_neg (fun k _ => (a k).trans_lt l) Finset.univ_nonempty).ne h
  have q : t j ≤ 0 := not_lt.1 fun l => (Finset.sum_pos (fun k _ => l.trans_le (b k)) Finset.univ_nonempty).ne' h
  have l : ‖t‖ ≤ t i - t j := (pi_norm_le_iff_of_nonempty _).2 fun k => abs_le.2 ⟨by linarith [b k], by linarith [a k]⟩
  have o : i ≠ j := by rintro rfl; simp [ne] at l
  refine ⟨(Finset.range ⌈Real.exp ‖t‖⌉₊).image fun k : ℕ => globalSL.rangeRestrict (SpecialLinearGroup.transvection o k), ?_,
    Finset.forall_mem_image.2 fun k m x y => ?_⟩
  · rw [Finset.card_image_of_injective _ fun x y e => by
      simpa [SpecialLinearGroup.transvection_coe] using congr($(injective n E congr(($e).1)) i j), Finset.card_range]
    exact Nat.le_ceil _
  change _ * algebraMap E (Adele E) ((1 : Matrix _ _ E) x y + if i = x ∧ j = y then (k : E) else 0) ∈ _
  split_ifs with e
  · rw [← e.1, ← e.2, one_apply_ne o, zero_add, map_natCast, mul_comm]
    refine ⟨?_, mul_mem (natCast_mem ..) fun v => by simp⟩
    grw [norm_arch_nat, Nat.lt_ceil.1 (Finset.mem_range.1 m), l]
    simp [← Real.exp_add, -Prod.algebraMap_apply]
  · simpa [one_apply] using one x y

theorem measure_domain (μ : Measure (AdelicSpecialLinear n E)) [μ.IsHaarMeasure] {D} (d : IsFundamentalDomain (rational n E) D μ) : μ D < ⊤ := by
  obtain ⟨C, c, r⟩ := reductionSL n E
  let U : Set (AdelicSpecialLinear n E) := {g | ∀ i j, g i j ∈ cube E 1}
  have u : IsCompact U := SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage isCompact_cube.matrix
  let K : Set (GA n E) := torus E '' Set.Icc 0 1 * SpecialLinearGroup.toGL '' (U * C)
  have k : IsCompact K := (isCompact_Icc.image continuous_torus).mul ((u.mul c).image SpecialLinearGroup.continuous_toGL)
  let Y (m : Fin n → ℤ) : Set (AdelicSpecialLinear n E) := {g | torus E (fun i => -m i) * g.toGL ∈ K}
  have y (m) : MeasurableSet (Y m) := (k.isClosed.preimage (continuous_const.mul SpecialLinearGroup.continuous_toGL)).measurableSet
  let B := μ (SpecialLinearGroup.toGL ⁻¹' (K⁻¹ * K))
  have b (m) : μ (Y m) ≤ B := by
    obtain e | ⟨g, p⟩ := (Y m).eq_empty_or_nonempty
    · simp [e]
    exact (measure_preimage_mul μ g⁻¹ _).le.trans' (measure_mono fun x q => by exact ⟨_, Set.inv_mem_inv.2 p, _, q, by simp [mul_assoc]⟩)
  let w (m : Fin n → ℤ) := ∏ i, Real.exp ((1 - |(m i : ℝ)|) / (n + 1))
  have s : Summable w := summable_prod n (f := fun m => Real.exp ((1 - |(m : ℝ)|) / (n + 1))) <| by
    have := (Real.summable_exp_nat_mul_iff.2 (neg_neg_of_pos (Nat.inv_pos_of_nat (n := n)))).mul_left (Real.exp (n + 1)⁻¹)
    simpa [summable_int_iff_summable_nat_and_neg, ← Real.exp_add, div_eq_mul_inv, add_mul, sub_eq_add_neg] using this
  have cover (g) : 1 ≤ ∑' (m) (γ : rational n E), (Y m).indicator (fun _ => ENNReal.ofReal (w m)) (γ • g) := by
    obtain ⟨γ, t, h, -, c, mc, rfl⟩ := r g
    obtain ⟨S, card, p⟩ := many E t h
    grw [← ENNReal.le_tsum fun i => ⌊t i⌋, ← (Equiv.mulRight (globalSL.rangeRestrict γ)⁻¹).tsum_eq, ← ENNReal.sum_le_tsum S,
      Finset.sum_congr rfl fun δ m => Set.indicator_of_mem ?_ _]
    · have (i : Fin n) : -‖t‖ ≤ 1 - |(⌊t i⌋ : ℝ)| := by
        have := norm_le_pi_norm t i
        grind [Int.floor_le (t i), Int.lt_floor_add_one (t i), Real.norm_eq_abs]
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ENNReal.one_le_ofReal, Finset.sum_const, nsmul_eq_mul]
      simp only [w]
      grw [← card, ← this]
      rw [← Real.exp_sum, ← Real.exp_add, Real.one_le_exp_iff, Fin.sum_const, nsmul_eq_mul]
      field_simp; simp
    refine ⟨_, ⟨(fun i => -(⌊t i⌋ : ℝ)) + t, ⟨fun i => by simp [Int.floor_le], fun i => by simp [(Int.lt_floor_add_one _).le]⟩, rfl⟩,
      _, ⟨_, Set.mul_mem_mul (a := (torusSL E t h)⁻¹ * δ * torusSL E t h) (fun i j => ?_) mc, rfl⟩, ?_⟩
    · have := conj_torus t δ.1.toGL i j
      rw [← toGL_torusSL t h, ← map_inv, ← map_mul, ← map_mul] at this
      exact Set.mem_of_eq_of_mem this (p δ m i j)
    · simp [torus_add, mul_assoc, Subgroup.smul_def]
  have f (m) (γ : rational n E) : Measurable fun g => (Y m).indicator (fun _ => ENNReal.ofReal (w m)) (γ • g) :=
    (measurable_const.indicator (y m)).comp (measurable_const_mul γ.1)
  grw [← setLIntegral_one, lintegral_mono cover, lintegral_tsum fun m => (Measurable.tsum (f m)).aemeasurable]
  simp only [lintegral_tsum fun γ => (f _ γ).aemeasurable, ← d.lintegral_eq_tsum'', lintegral_indicator_const (y _)]
  grw [b, ENNReal.tsum_mul_right]
  exact ENNReal.mul_lt_top s.tsum_ofReal_lt_top (SpecialLinearGroup.isClosedEmbedding_toGL.isCompact_preimage (k.inv.mul k)).measure_lt_top

end Volume

open Volume in
theorem finite_volume (n : ℕ) (E : Type) [Field E] [NumberField E] : ∃ (μ : Measure (AdelicSpecialLinear n E)) (D : Set (AdelicSpecialLinear n E)),
    μ.IsOpenPosMeasure ∧ μ.IsMulRightInvariant ∧ (∀ γ, MeasurePreserving (globalSL γ * ·) μ μ) ∧
      MeasurableSet D ∧ (∀ g, ∃! γ, globalSL γ * g ∈ D) ∧ μ D < ⊤ := by
  obtain ⟨T, t⟩ := Maass.Adelic.AdelicHaarMeasure.exists_transversal (rational n E)
  let μ : Measure (AdelicSpecialLinear n E) := .haar
  have u (g) : ∃! γ, globalSL γ * g ∈ T⁻¹ := by
    obtain ⟨_, ⟨γ, rfl⟩, m⟩ := t.meets g⁻¹
    refine ⟨γ⁻¹, by simpa, fun δ p => injective n E ?_⟩
    simpa [inv_eq_iff_eq_inv] using t.unique _ p _ m ⟨δ * γ, by simp [mul_assoc]⟩
  have d (x) : IsFundamentalDomain (rational n E) ((· * x) ⁻¹' T⁻¹) μ :=
    .mk' (measurable_mul_const x t.measurable.inv).nullMeasurableSet fun g =>
      (MonoidHom.ofInjective (injective n E)).bijective.existsUnique_iff.2 (by simpa only [← mul_assoc] using! u (g * x))
  have o : IsFundamentalDomain (rational n E) T⁻¹ μ := by simpa using d 1
  have f := measure_domain E μ o
  refine ⟨μ, T⁻¹, inferInstance, ⟨fun x => ?_⟩, fun _ => measurePreserving_mul_left .., t.measurable.inv, u, f⟩
  obtain ⟨c, e⟩ : ∃ c : NNReal, μ.map (· * x) = c • μ := ⟨_, Measure.isMulLeftInvariant_eq_smul ..⟩
  have := (d x).measure_eq o
  rw [← Measure.map_apply (measurable_mul_const x) t.measurable.inv, e] at this
  rw [e, ENNReal.coe_eq_one.1 ((ENNReal.mul_eq_right (o.measure_ne_zero (NeZero.ne μ)) f.ne).1 this), one_smul]

end RamanujanBound.Cusp
