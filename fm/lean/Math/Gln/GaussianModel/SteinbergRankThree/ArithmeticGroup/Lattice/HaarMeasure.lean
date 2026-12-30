import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.GroupTheory.Abelianization.Defs

namespace SteinbergRankThree.Haar

open MeasureTheory Measure Set Function Topology
open scoped NNReal ENNReal Pointwise

variable {H X : Type*} [Group H] [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X)

theorem eq_one_of_commutator {A : Type*} [CommMonoid A] (χ : H →* A) {h : H} (m : h ∈ commutator H) : χ h = 1 :=
  congrArg Units.val (Abelianization.commutator_subset_ker χ.toHomUnits m)

section
variable [Nonempty X] [LocallyCompactSpace X] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] {f : H → X → X}

theorem cancel {a b : ℝ≥0∞} (h : ∀ s, a * μ s = b * μ s) : a = b := by
  obtain ⟨C, c, n⟩ := exists_compact_mem_nhds (Classical.arbitrary X)
  exact (ENNReal.mul_left_inj (μ.measure_pos_of_mem_nhds n).ne' c.measure_ne_top).1 (h C)

theorem exists_char (one : ∀ x, f 1 x = x) (mul : ∀ a b x, f (a * b) x = f a (f b x)) (k : ∀ h, ∃ c : ℝ≥0, ∀ s, μ (f h '' s) = c * μ s) :
    ∃ χ : H →* ℝ≥0, ∀ h s, μ (f h '' s) = χ h * μ s := by
  choose χ k using k
  refine ⟨⟨⟨χ, ?_⟩, fun a b => ?_⟩, k⟩ <;> refine ENNReal.coe_injective (cancel μ fun s => ?_)
  · simp [← k, one]
  · simp only [ENNReal.coe_mul, mul_assoc, ← k, mul, image_image]

theorem char_eq_one [TopologicalSpace H] (c : Continuous (uncurry f)) {χ : H →* ℝ≥0} (k : ∀ h s, μ (f h '' s) = χ h * μ s)
    {U : Subgroup H} (u : IsCompact (U : Set H)) {h} (m : h ∈ U) : χ h = 1 := by
  obtain ⟨C, b, n⟩ := exists_compact_mem_nhds (Classical.arbitrary X)
  have le {h} (m : h ∈ U) : χ h ≤ 1 := by
    by_contra! l
    obtain ⟨r, p⟩ := ENNReal.exists_nat_mul_gt (μ.measure_pos_of_mem_nhds n).ne' (((u.prod b).image c).measure_ne_top (μ := μ))
    obtain ⟨i, q⟩ := pow_unbounded_of_one_lt (r : ℝ≥0) l
    refine p.not_ge (le_trans ?_ (measure_mono (s := f (h ^ i) '' C) (image_subset_iff.2 fun x p => ⟨(_, x), ⟨pow_mem m i, p⟩, rfl⟩)))
    rw [k, map_pow]; gcongr; exact_mod_cast q.le
  refine (le m).antisymm ?_
  calc 1 = χ h * χ h⁻¹ := by rw [← χ.map_mul, mul_inv_cancel, χ.map_one]
    _ ≤ _ := mul_le_of_le_one_right' (le (inv_mem m))

end

variable [Group X] [IsTopologicalGroup X] [BorelSpace X] [SecondCountableTopology X]

theorem exists_domain [T2Space X] [Countable H] (f : H →* X) (inj : Injective f) (fin : ∀ C, IsCompact C → (f ⁻¹' C).Finite)
    {C : Set X} (c : IsCompact C) (co : ∀ x, ∃ h, f h * x ∈ C) : ∃ s ⊆ C, MeasurableSet s ∧ ∀ x, ∃! h, f h * x ∈ s := by
  obtain ⟨j, m, i⟩ : ∃ j : X → ℝ, Measurable j ∧ Injective j := by
    obtain ⟨j, m, i⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
    have e := measurableEmbedding_embeddingReal (ℕ → Bool)
    exact ⟨_, e.measurable.comp m, e.injective.comp i⟩
  refine ⟨{x ∈ C | ∀ h, f h * x ∈ C → j x ≤ j (f h * x)}, sep_subset .., c.measurableSet.inter ?_, fun x => ?_⟩
  · exact measurable_mem.1 (.forall fun h => .imp (c.measurableSet.mem.comp (measurable_const_mul _))
      (measurableSet_le m (m.comp (measurable_const_mul _))).mem)
  obtain ⟨h, p, q⟩ := exists_min_image {h | f h * x ∈ C} (fun h => j (f h * x)) (fin _ ((Homeomorph.mulRight x).isCompact_preimage.2 c)) (co x)
  refine ⟨h, ⟨p, fun g => by simpa [mul_assoc] using q (g * h)⟩, fun g k => inj (mul_right_cancel (b := x) (i (le_antisymm ?_ (q g k.1))))⟩
  have := k.2 (h * g⁻¹)
  rw [← mul_assoc, ← f.map_mul, inv_mul_cancel_right] at this
  exact this p

variable [LocallyCompactSpace X] [μ.IsHaarMeasure]

@[to_additive exists_add_factor]
theorem exists_factor (φ : X ≃* X) (c : Continuous φ) (d : Continuous φ.symm) : ∃ c : ℝ≥0, ∀ s, μ (φ '' s) = c * μ s :=
  ⟨mulEquivHaarChar ⟨φ, c, d⟩, fun s => (mulEquivHaarChar_smul_preimage μ ⟨φ, c, d⟩).symm.trans
    (congrArg (_ * μ ·) (φ.injective.preimage_image s))⟩

theorem isMulRightInvariant (k : ∀ (g : X) s, μ ((g * · * g⁻¹) '' s) = μ s) : μ.IsMulRightInvariant := by
  refine (forall_measure_preimage_mul_right_iff μ).1 fun g s _ => ?_
  rw [← k g s, ← measure_preimage_mul μ g (_ '' _)]
  congr 1; ext x; simp [mul_assoc, mul_inv_eq_iff_eq_mul]

theorem isMulRightInvariant_of_perfect (p : commutator X = ⊤) : μ.IsMulRightInvariant := by
  obtain ⟨χ, k⟩ := exists_char μ (f := fun g x : X => g * x * g⁻¹) (by simp) (by simp [mul_assoc]) fun g =>
    exists_factor μ (MulAut.conj g) (IsTopologicalGroup.continuous_conj g) (show Continuous (g⁻¹ * · * g) by fun_prop)
  exact isMulRightInvariant μ fun g s => by rw [k, eq_one_of_commutator χ (p ▸ trivial), ENNReal.coe_one, one_mul]

theorem isInvInvariant [μ.IsMulRightInvariant] : μ.IsInvInvariant := by
  obtain ⟨C, c, n⟩ := exists_compact_mem_nhds (1 : X)
  have z := (μ.measure_pos_of_mem_nhds (Filter.mem_of_superset n (subset_union_left (t := C⁻¹)))).ne'
  have t := (c.union c.inv).measure_ne_top (μ := μ)
  have := measure_eq_div_smul μ.inv μ z t
  rw [Measure.inv_apply, union_inv, inv_inv, union_comm, ENNReal.div_self z t, one_smul] at this
  exact ⟨this⟩

end SteinbergRankThree.Haar
