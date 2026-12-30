import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.Defs
import Gln.ForMathlib.Height.Combination
import Mathlib.FieldTheory.AlgebraicClosure

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
open NumberField

abbrev AlgebraicComplexNumbers : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

theorem isIntegral_algebraicComplexNumbers (a : AlgebraicComplexNumbers) : IsIntegral ℚ (a : ℂ) := mem_algebraicClosure_iff'.1 a.2

theorem ht_iff {ι : Type} [Finite ι] (x : ι → ℂ) (b : ℝ) :
    HasProjectiveHeightLe x b ↔ ∃ (c : ℂ) (y : ι → AlgebraicComplexNumbers), (∀ i, x i = c * y i) ∧ absLogHeight y ≤ b := by
  constructor
  · rintro ⟨k, _, c, y, hx, hy⟩
    refine ⟨c, fun i => ⟨y i, le_algebraicClosure ℚ ℂ k (y i).2⟩, hx, ?_⟩
    rw [← absLogHeight_coe]
    have h : (0 : ℝ) < Module.finrank ℚ k := by exact_mod_cast Module.finrank_pos
    have e := absLogHeight_coe k y
    rw [← finrank_mul_absLogHeight] at hy
    exact e.le.trans (le_of_mul_le_mul_left hy h)
  · rintro ⟨c, y, hx, hy⟩
    obtain ⟨k, _, z, hz⟩ := exists_numberField_map_eq_of_isIntegral (x := fun i => (y i : ℂ)) fun i => isIntegral_algebraicComplexNumbers _
    refine ⟨k, inferInstance, c, z, fun i => by rw [hx, congrFun hz i], ?_⟩
    rw [← finrank_mul_absLogHeight, ← absLogHeight_coe k z, ← hz, absLogHeight_coe]
    exact mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)

theorem Root.exists_algebraicComplexNumbers_of_root {ζ : ℂ} (h : Root ζ) : ∃ η : AlgebraicComplexNumbers, Root η ∧ (η : ℂ) = ζ := by
  rcases h with rfl | ⟨r, hr, h⟩
  · exact ⟨0, .inl rfl, rfl⟩
  · have : IsIntegral ℚ ζ := IsIntegral.of_pow hr (h ▸ isIntegral_one)
    exact ⟨⟨ζ, mem_algebraicClosure_iff'.2 this⟩, .inr ⟨r, hr, Subtype.ext (by simpa using h)⟩, rfl⟩

theorem absLogHeight_root_mul_le {K ι : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [Finite ι] (ζ x : ι → K)
    (h : ∀ i, Root (ζ i)) : absLogHeight (fun i => ζ i * x i) ≤ absLogHeight x := by
  classical
  have := Fintype.ofFinite ι
  have : ∀ i, ∃ (η : K) (r : ℕ), 0 < r ∧ η ^ r = 1 ∧ (ζ i = 0 ∨ ζ i = η) := fun i => by
    rcases h i with h | ⟨r, hr, h⟩
    · exact ⟨1, 1, one_pos, by simp, .inl h⟩
    · exact ⟨ζ i, r, hr, h, .inr rfl⟩
  choose η r hr hη e using this
  rw [← absLogHeight_mul_of_pow_eq_one x (ζ := η) (n := ∏ i, r i) (Finset.prod_ne_zero_iff.2 fun i _ => (hr i).ne') fun i => by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem r (Finset.mem_univ i)
    rw [hm, pow_mul, hη, one_pow]]
  refine absLogHeight_le_of_range_subset fun i => ?_
  rcases e i with e | e
  · exact .inl (by rw [e, zero_mul])
  · exact .inr ⟨i, by rw [e]⟩

theorem absLogHeight_prod_comp_le {K ι κ : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [Finite ι] [Finite κ] {k : ℕ}
    (x : ι → K) (s : κ → Fin k → ι) : absLogHeight (fun p => ∏ j, x (s p j)) ≤ k * absLogHeight x := by
  refine (absLogHeight_prod_le_sum Finset.univ fun j p => x (s p j)).trans ?_
  refine (Finset.sum_le_sum fun j _ => absLogHeight_comp_le (fun p => s p j) x).trans ?_
  simp

theorem lHt : LHt := by
  intro ι κ _ _ x b hx
  obtain ⟨c, z, e, hz⟩ := (ht_iff x b).1 hx
  refine ⟨(absLogHeight_nonneg z).trans hz, fun b' h => (ht_iff _ _).2 ⟨c, z, e, hz.trans h⟩, fun c' y h => ?_, fun y b' hy => ?_,
    fun k => ?_, fun α _ s => ?_, fun i j => ?_⟩
  · choose ζ i hζ h using h
    choose η hη eη using fun j => (hζ j).exists_algebraicComplexNumbers_of_root
    refine (ht_iff _ _).2 ⟨c' * c, fun j => η j * z (i j), fun j => ?_, ?_⟩
    · rw [h, e, ← eη]; push_cast; ring
    · exact ((absLogHeight_root_mul_le η _ hη).trans (absLogHeight_comp_le i z)).trans hz
  · obtain ⟨c', z', e', hz'⟩ := (ht_iff y b').1 hy
    refine (ht_iff _ _).2 ⟨c * c', fun p => z p.1 * z' p.2, fun p => ?_, ?_⟩
    · rw [e, e']; push_cast; ring
    · exact (absLogHeight_mul_le _ _).trans (add_le_add ((absLogHeight_comp_le Prod.fst z).trans hz)
        ((absLogHeight_comp_le Prod.snd z').trans hz'))
  · refine (ht_iff _ _).2 ⟨c ^ k, fun s => ∏ j, z (s j), fun s => ?_, ?_⟩
    · simp [e, Finset.prod_mul_distrib]
    · exact (absLogHeight_prod_comp_le z fun s => s).trans (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _))
  · refine (ht_iff _ _).2 ⟨c, fun j => ∑ a, z (s (j, a)), fun j => ?_, ?_⟩
    · simp [e, Finset.mul_sum]
    · exact (absLogHeight_sum_le fun p => z (s p)).trans (add_le_add ((absLogHeight_comp_le s z).trans hz) le_rfl)
  · rcases eq_or_ne c 0 with rfl | hc
    · have : x i / x j = 0 := by simp [e]
      rw [this, absLogHeight₁_zero]
      exact ⟨isIntegral_zero, (absLogHeight_nonneg z).trans hz⟩
    · have : x i / x j = (z i / z j : AlgebraicComplexNumbers) := by
        rw [e, e, mul_div_mul_left _ _ hc]; simp
      rw [this, absLogHeight₁_coe]
      exact ⟨isIntegral_algebraicComplexNumbers _, (absLogHeight₁_div_le_absLogHeight z i j).trans hz⟩

end AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
