import Mathlib

open MeasureTheory Measure Set

namespace LocalLanglandsTheory

theorem shell_sum {F K : Type} [NormedField F] [ProperSpace F] [MeasurableSpace F] [BorelSpace F] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure F) [μ.IsAddHaarMeasure] (ν : Measure K) [ν.IsHaarMeasure] (e : K →* F) (he : Continuous e)
    (inj : Function.Injective e) (ran : range e = {x | ‖x‖ = 1}) (scale : ∀ a ≠ 0, μ.map (a * ·) = ENNReal.ofReal ‖a‖⁻¹ • μ)
    (scale' : ∀ a ≠ 0, ∀ f : F → ℂ, ∫ x, f (a * x) ∂μ = (‖a‖⁻¹ : ℝ) * ∫ x, f x ∂μ) {q : ℝ} (hq : 1 < q) (p : ℤ → F) (hp : ∀ l, ‖p l‖ = q ^ (-l))
    (disc : ∀ x : F, x ≠ 0 → ∃ k : ℤ, ‖x‖ = q ^ k) :
    ∃ κ ≠ (0 : ℂ), ∀ f : F → ℂ, Integrable f μ → ∑' l : ℤ, ∫ k, f (p l * e k) * (‖p l * e k‖ : ℝ) ∂ν = κ * ∫ a, f a ∂μ := by
  have q0 : 0 < q := one_pos.trans hq
  have me : MeasurableEmbedding e := (he.isClosedEmbedding inj).measurableEmbedding
  have one (k) : ‖e k‖ = 1 := (ran ▸ mem_range_self k : e k ∈ {x : F | ‖x‖ = 1})
  have ne (k) : e k ≠ 0 := norm_ne_zero_iff.1 (by rw [one]; exact one_ne_zero)
  have : IsFiniteMeasure (μ.comap e) := ⟨by rw [me.comap_apply]; exact (isCompact_univ.image he).measure_lt_top⟩
  have : (μ.comap e).IsMulLeftInvariant := ⟨fun g => Measure.ext fun s hs => by
    have a : e '' ((g * ·) ⁻¹' s) = (e g * ·) ⁻¹' (e '' s) := Set.ext fun x => by
      constructor
      · rintro ⟨k, h, rfl⟩
        exact ⟨g * k, h, map_mul _ _ _⟩
      · rintro ⟨k, h, (b : e k = e g * x)⟩
        refine ⟨g⁻¹ * k, by simpa using h, mul_left_cancel₀ (ne g) ?_⟩
        rw [← map_mul, mul_inv_cancel_left, b]
    rw [map_apply (measurable_const_mul g) hs, me.comap_apply, me.comap_apply, a,
      ← map_apply (measurable_const_mul _) (me.measurableSet_image' hs), scale _ (ne g), one]
    simp⟩
  obtain ⟨c, hc⟩ : ∃ c : NNReal, μ.comap e = c • ν := ⟨_, isMulInvariant_eq_smul_of_compactSpace _ ν⟩
  have c0 : c ≠ 0 := by
    rintro rfl
    have z : μ {x | ‖x‖ = 1} = 0 := by rw [← ran, ← image_univ, ← me.comap_apply, hc]; simp
    refine ((isOpen_Ioo (a := q⁻¹) (b := q)).preimage continuous_norm).measure_ne_zero μ ⟨1, by simpa using ⟨inv_lt_one_of_one_lt₀ hq, hq⟩⟩
      (measure_mono_null (fun x h => ?_) z)
    obtain ⟨k, hk⟩ := disc x (norm_pos_iff.1 ((inv_pos.2 q0).trans h.1))
    have a : q ^ (-1 : ℤ) < q ^ k := by rw [zpow_neg_one, ← hk]; exact h.1
    have b : q ^ k < q ^ (1 : ℤ) := by rw [zpow_one, ← hk]; exact h.2
    rw [zpow_lt_zpow_iff_right₀ hq] at a b
    obtain rfl : k = 0 := by omega
    simpa using hk
  have c1 : ((c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast c0
  have unit (g : F → ℂ) : ∫ x in {x | ‖x‖ = 1}, g x ∂μ = (c : ℝ) * ∫ k, g (e k) ∂ν := by
    rw [← ran, ← me.map_comap, me.integral_map, hc, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  have ms (r : ℝ) : MeasurableSet {x : F | ‖x‖ = r} := (isClosed_eq continuous_norm continuous_const).measurableSet
  have pos (l : ℤ) : 0 < ‖p l‖ := by rw [hp]; positivity
  refine ⟨((c : ℝ) : ℂ)⁻¹, inv_ne_zero c1, fun f hf => ?_⟩
  have shell (l : ℤ) : ∫ k, f (p l * e k) * (‖p l * e k‖ : ℝ) ∂ν = ((c : ℝ) : ℂ)⁻¹ * ∫ x in {x | ‖x‖ = ‖p l‖}, f x ∂μ := by
    have a := scale' _ (norm_pos_iff.1 (pos l)) ({x : F | ‖x‖ = ‖p l‖}.indicator f)
    have b : (fun x => {x : F | ‖x‖ = ‖p l‖}.indicator f (p l * x)) = {x : F | ‖x‖ = 1}.indicator fun x => f (p l * x) := funext fun x => by
      have : p l * x ∈ {x : F | ‖x‖ = ‖p l‖} ↔ x ∈ {x : F | ‖x‖ = 1} := by
        rw [mem_setOf_eq, mem_setOf_eq, norm_mul, mul_right_eq_self₀, or_iff_left (pos l).ne']
      by_cases h : x ∈ {x : F | ‖x‖ = 1}
      · rw [indicator_of_mem h, indicator_of_mem (this.2 h)]
      · rw [indicator_of_notMem h, indicator_of_notMem (mt this.1 h)]
    rw [b, integral_indicator (ms _), integral_indicator (ms _), unit] at a
    have n : ((‖p l‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pos l).ne'
    simp only [norm_mul, one, mul_one, integral_mul_const]
    rw [eq_inv_mul_iff_mul_eq₀ c1, ← mul_assoc, a, Complex.ofReal_inv, mul_right_comm, inv_mul_cancel₀ n, one_mul]
  letI : NontriviallyNormedField F := ⟨⟨p (-1), by rw [hp]; simpa using hq⟩⟩
  have := NormedField.nhdsNE_neBot (0 : F)
  have all : (⋃ l : ℤ, {x : F | ‖x‖ = ‖p l‖}) = {0}ᶜ := Set.ext fun x => by
    rw [mem_iUnion, mem_compl_singleton_iff]
    refine ⟨fun ⟨l, h⟩ => norm_pos_iff.1 ((pos l).trans_eq (Eq.symm h)), fun h => ?_⟩
    obtain ⟨k, hk⟩ := disc x h
    exact ⟨-k, by rw [mem_setOf_eq, hp, neg_neg, hk]⟩
  simp only [shell]
  rw [tsum_mul_left, ← integral_iUnion (fun _ => ms _) (fun l m h => disjoint_left.2 fun x a b => h ?_) hf.integrableOn, all, restrict_compl_singleton]
  have := (Eq.symm a).trans b
  rw [hp, hp] at this
  exact neg_injective (zpow_right_injective₀ q0 hq.ne' this)

end LocalLanglandsTheory
