import Gln.Reciprocity.FontaineMazur.Traces.Torus.GenericMultipliers
import Gln.Reciprocity.FontaineMazur.Traces.Representation

noncomputable section

open Finset Real Filter PadicInt
open scoped BigOperators

namespace FontaineMazurTheory.Traces

open Torus Multipliers

theorem exists_character_comp {M N : Type*} [AddCommGroup M] [AddCommGroup N] (f : N →+ M)
    (g : N →+ UnitAddCircle) (h : ∀ x, f x = 0 → g x = 0) :
    ∃ ω : M →+ UnitAddCircle, ∀ x, ω (f x) = g x := by
  obtain ⟨ω, e⟩ := (Module.Baer.of_divisible UnitAddCircle).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift f) (QuotientAddGroup.kerLift_injective f) (QuotientAddGroup.lift f.ker g h)
  exact ⟨ω, fun x => DFunLike.congr_fun e (x : N ⧸ f.ker)⟩

theorem exists_character_apply_eq {M : Type*} [AddCommGroup M] (A : AddSubgroup M) {a : M}
    {x : UnitAddCircle} (h : addOrderOf (a : M ⧸ A) • x = 0) :
    ∃ ω : M →+ UnitAddCircle, (∀ b ∈ A, ω b = 0) ∧ ω a = x := by
  obtain ⟨ω, e⟩ := exists_character_comp (zmultiplesHom _ (a : M ⧸ A)) (zmultiplesHom _ x) fun k hk => by
    obtain ⟨c, rfl⟩ := addOrderOf_dvd_iff_zsmul_eq_zero.2 hk
    rw [zmultiplesHom_apply, mul_comm, mul_smul, natCast_zsmul, h, smul_zero]
  exact ⟨ω.comp (QuotientAddGroup.mk' A), fun b hb => by simp [(QuotientAddGroup.eq_zero_iff b).2 hb],
    by simpa using e 1⟩

theorem IsSmall.eventually_exists_near {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {Λ : ℝ} {A : Set ℚ_[ℓ]}
    (small : IsSmall Λ A) (hΛ : 1 ≤ Λ) : ∀ᶠ ξ in generic ℓ, ∀ n : ℕ, 8 * Λ ^ 2 * ξ.m ≤ n →
      ∀ ω : Fin ξ.m → ℚ_[ℓ] →+ UnitAddCircle, ∃ u : ZMod (ℓ ^ n), ∀ a : ℤ_[ℓ], ↑a ∈ A →
        𝔼 i, ‖ξ.point (toZModPow n a * u) i - ω i a‖ ≤ exp (-Λ) := by
  obtain ⟨d, μ, hd, indep, mem⟩ := small
  obtain ⟨y, hy⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[ℓ]) μ
  choose ν hν using hy
  have sum (c : Fin d → ℤ) : algebraMap ℤ_[ℓ] ℚ_[ℓ] (∑ k, c k • ν k) = (∑ k, c k • μ k) * y.1 := by
    simp only [map_sum, map_zsmul, hν, sum_mul, smul_mul_assoc, Algebra.smul_def y.1, mul_comm (μ _)]
    rfl
  have indep' : IndependentUpTo ν (exp (3 * Λ)) := fun c hc zero => independentUpTo indep _ c hc <| by
    have := sum c
    rw [zero, map_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_right (by simp)
  filter_upwards [eventually_isGeneric ν (B := exp (3 * Λ)) (one_le_exp (by linarith))] with ξ gen n hn ω
  have two : 5 / 8 ≤ log ℓ :=
    le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos (mod_cast hℓ.out.two_le))
  obtain ⟨u, -, near⟩ := IsGeneric.exists_near (n := n) (k := 0) (T := ⊤) (gen n <| by
    rw [Fintype.card_fin, log_exp]
    calc _ ≤ Λ * ξ.m * (5 * Λ) := by gcongr; linarith
      _ = 8 * Λ ^ 2 * ξ.m * (5 / 8) := by ring
      _ ≤ _ := by gcongr) indep' trivial (exp_pos _) fun k i => ω i (μ k)
  refine ⟨toZModPow n y.1 * u, fun a ha => ?_⟩
  obtain ⟨c, e, hc⟩ := mem _ ha
  have e' : a * y.1 = ∑ k, c k • ν k := IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ] (by rw [sum, ← e]; rfl)
  rw [← mul_assoc, ← map_mul, e', e]
  simp only [point_sum, map_sum (ω _), map_zsmul (ω _), ← sum_sub_distrib, ← smul_sub]
  refine (expect_norm_sum_le hc _).trans ?_
  calc _ ≤ exp Λ * exp Λ * (1 / exp (3 * Λ)) := by
        gcongr
        rw [Fintype.card_fin]; linarith [add_one_le_exp Λ]
    _ = _ := by rw [mul_one_div, ← exp_add, ← exp_sub]; congr 1; ring

end FontaineMazurTheory.Traces
