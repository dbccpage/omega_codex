import Gln.GaussianModel.RankTwo.Arithmetic.Stepanov.PlaceWeights

noncomputable section
namespace RankTwoForms.Arithmetic.Stepanov
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Integers Square Filter Topology MeasureTheory Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {σ : ℝ}

variable (Q) in
structure DivisorDominates (σ : ℝ) (g : L.Place → ℝ) (f : PrimePlace L → ℝ) : Prop where
  integrable : Integrable f (weights Q σ)
  le : ∀ᵐ v, ∀ p ∈ primesIn 2 (σ - 2), 0 < Q.unit (p, v) → Q.unit (p, v) / (2 * p) * f (p, v) ≤ g v

theorem DivisorDominates.add_le {g f f'} (h : DivisorDominates Q σ g f) (h' : DivisorDominates Q (σ - 2) g f') (i : Integrable g) (n : 0 ≤ g) :
    ∫ x, f x ∂weights Q σ + ∫ x, f' x ∂weights Q (σ - 2) ≤ ∫ v, g v := by
  classical
  have m p : MeasurableSet {v | 0 < Q.unit (p, v)} := measurableSet_lt measurable_const (Crossings.measurable_unit p)
  have one {σ f} (h : DivisorDominates Q σ g f) : ∫ x, f x ∂weights Q σ ≤ ∑ p ∈ primesIn 2 (σ - 2), ∫ v in {v | 0 < Q.unit (p, v)}, g v := by
    refine (integral_weights Q σ h.1).trans_le (Finset.sum_le_sum fun p k => ?_)
    by_cases j : Integrable fun v => Q.unit (p, v) / (2 * p) * f (p, v)
    · refine (integral_mono_ae j (i.indicator (m p)) (h.2.mono fun v l => ?_)).trans_eq (integral_indicator (m p))
      rcases (Crossings.unit_nonneg (Q := Q) (p, v)).eq_or_lt with e | e
      · simp [← e]
      · simpa [e] using l p k e
    · exact (integral_undef j).trans_le (integral_nonneg n)
  grw [one h, one h', ← Finset.sum_union (Finset.disjoint_left.2 fun p a b => by simp at a b; linarith),
    ← integral_biUnion_finset _ (fun p _ => m p) (fun p _ q _ e => Set.disjoint_left.2 fun v a b => e (Crossings.prime_eq a b)) fun _ _ => i.integrableOn]
  exact setIntegral_le_integral i (.of_forall n)

end RankTwoForms.Arithmetic.Stepanov
