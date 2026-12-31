import Gln.Reciprocity.FontaineMazur.Automorphy.Basic.Degree
import Gln.Reciprocity.FontaineMazur.Automorphy.Basic.Smoothing
import Gln.Reciprocity.FontaineMazur.Automorphy.ReductionTheory.ConstantTerm

open Filter Real MeasureTheory
open scoped Pointwise

namespace FontaineMazurTheory.Automorphy

variable (K : Type) [Field K] [NumberField K] {k : ℕ}

theorem exists_stable_of_large (k : ℕ) : ∃ c : ℕ, ∀ᶠ N : ℕ in divisible, ∀ m > 0, ∀ (φ : G K k → ℂ) (M : ℝ),
    IsAutomorphic φ → (∀ i, 0 < i → i < k → constantTerm i φ = 0) → HasOscillation N m M φ → ∀ g, M / N ^ m < ‖φ g‖ →
    SlopesLE (degree g / k + c * log N) g ∧ SlopesGE (degree g / k - c * log N) g ∧
      ∃ γ, ∃ κ ∈ ball K k (N ^ c), rat K γ * g = lines K (fun _ => degree g / k) * κ := by
  obtain ⟨c, -, h⟩ := exists_unstable_or_stable K k
  use c
  filter_upwards [h, eventually_ge_nat 1] with N h pos m hm φ M aut cusp osc g big
  refine (h g).resolve_left fun ⟨i, γ, a, b, short⟩ => big.not_ge ?_
  simpa [cusp i a b, aut γ g] using short.norm_sub_constantTerm_le pos hm osc (osc.continuous hm pos) aut

theorem exists_truncation (hk : 0 < k) : ∃ c : ℕ, 0 < c ∧ ∀ m > 0, ∀ᶠ N : ℕ in divisible, ∀ (φ : G K k → ℂ) (M : ℝ),
    IsAutomorphic φ → (∀ i, 0 < i → i < k → constantTerm i φ = 0) → HasOscillation N m M φ →
    ∃ φ', IsAutomorphic φ' ∧ HasOscillation (N ^ c) m M φ' ∧ (∀ g, ‖φ g - φ' g‖ ≤ M / N ^ m) ∧
      ∀ g, φ' g ≠ 0 → SlopesLE (degree g / k + c * log N) g ∧ SlopesGE (degree g / k - c * log N) g := by
  obtain ⟨c₁, stable⟩ := exists_stable_of_large K k
  obtain ⟨c₂, c₂0, smooth⟩ := Smoothing.exists_measure K k
  obtain ⟨c₃, deg⟩ := exists_abs_degree_ball_le (K := K) (n := k)
  obtain ⟨c, hc, hc'⟩ := ((eventually_ge_nat (c₂ + 1)).and (eventually_ge (c₁ + 6 * AutomorphicRepresentationsGL.dK K + 2 * c₃))).exists
  refine ⟨c, by omega, fun m hm => ?_⟩
  filter_upwards [stable, smooth m, eventually_ge_nat 2, eventually_ge_nat k, eventually_ge_nat (3 ^ m)]
    with N stable ⟨σ, prob, near, smooth⟩ two hN large φ M aut cusp osc
  have pos : 0 < N := by omega
  replace near := near.mono fun _ h => near_subset_ball two two h
  let S := {g | M / N ^ m < ‖φ g‖} * ball K k N
  have meas : Measurable (S.indicator (1 : G K k → ℂ)) :=
    measurable_const.indicator (isOpen_lt continuous_const (osc.continuous hm pos).norm).mul_right.measurableSet
  have le (g) : ‖S.indicator (1 : G K k → ℂ) g‖ ≤ 1 := (norm_indicator_le_norm_self ..).trans norm_one.le
  have inv (γ g) : g ∈ S → rat K γ * g ∈ S := fun ⟨s, hs, u, hu, e⟩ =>
    ⟨rat K γ * s, by simpa [aut γ s] using hs, u, hu, e ▸ mul_assoc ..⟩
  refine ⟨fun g => (∫ u, S.indicator 1 (g * u) ∂σ) * φ g, fun γ g => ?_, ?_, fun g => ?_, fun g ne => ?_⟩
  · classical
    have iff (g) : rat K γ * g ∈ S ↔ g ∈ S := ⟨fun h => by simpa using inv γ⁻¹ _ h, inv γ g⟩
    simp only [aut γ g, mul_assoc, Set.indicator_apply, iff, Pi.one_apply]
  · exact (HasOscillation.pow_mono (a := c₂ + 1) ((smooth _ 1 meas le).mul_of_le (osc.of_dvd (dvd_pow_self N c₂0.ne') (by positivity))
      (by positivity) large) pos hc).mono (one_mul M).le
  · have int : Integrable (fun u => S.indicator (1 : G K k → ℂ) (g * u)) σ :=
      .of_bound (meas.comp (measurable_const_mul g)).aestronglyMeasurable 1 (.of_forall fun _ => le _)
    have := osc.nonneg
    have bound := norm_integral_le_of_norm_le_const (f := fun u => φ g - S.indicator 1 (g * u) * φ g) (C := M / N ^ m) <|
      near.mono fun u hu => by
        by_cases h : g * u ∈ S
        · simp only [Set.indicator_of_mem h, Pi.one_apply, one_mul, sub_self, norm_zero]; positivity
        · simpa [h] using not_lt.1 fun big : M / N ^ m < ‖φ g‖ => h ⟨g, big, u, hu, rfl⟩
    simpa [integral_sub (integrable_const _) (int.mul_const _), integral_mul_const] using bound
  obtain ⟨u, mem, hu⟩ := ((frequently_ae_ne_zero_of_integral_ne_zero (left_ne_zero_of_mul ne)).and_eventually near).exists
  obtain ⟨s, big, u', hu', e⟩ := Set.mem_of_indicator_ne_zero mem
  obtain ⟨κ, hκ, rfl⟩ : ∃ κ ∈ ball K k (N ^ 2), s * κ = g :=
    ⟨_, sq N ▸ mul_mem_ball hu' (inv_mem_ball hu), by rw [← mul_assoc, mul_inv_eq_iff_eq_mul]; exact e⟩
  obtain ⟨up, down, -⟩ := stable m hm φ M aut cusp osc s big
  have sq := Nat.le_self_pow two_ne_zero N
  have small : |degree κ / k| ≤ c₃ * log (N ^ 2 : ℕ) := by
    rw [abs_div, Nat.abs_cast]
    exact (div_le_self (abs_nonneg _) (mod_cast hk)).trans (deg _ (two.trans sq) κ hκ)
  refine ⟨(up.mul_ball hκ (hN.trans sq)).mono ?_, (down.mul_ball hκ (hN.trans sq)).mono ?_⟩
  all_goals
    simp only [Nat.cast_pow, log_pow, Nat.cast_ofNat, degree_mul, add_div, abs_le] at small ⊢
    linarith [mul_le_mul_of_nonneg_right hc' (log_natCast_nonneg N), small.1, small.2]

end FontaineMazurTheory.Automorphy
