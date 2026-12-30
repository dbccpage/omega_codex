import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.MasserMatrixLemma.ThetaPeriodBound
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Main

noncomputable section
namespace AbelianMotives.ClassicalResults₂
open Real ShtukaTheory.Abelian ShtukaTheory.Abelian.Curves NumberField Finset
open scoped BigOperators

namespace Masser

theorem expect_posLog_le {K : Type} [Field K] [NumberField K] (x : K) :
    𝔼 e : K →+* ℂ, Real.posLog ‖e x‖ ≤ Height.logHeight₁ x / Module.finrank ℚ K := by
  classical
  rw [Fintype.expect_eq_sum_div_card, Embeddings.card, NumberField.logHeight₁_eq,
    ← sum_fiberwise univ (InfinitePlace.mk (K := K))]
  gcongr ?_ / _
  refine le_add_of_le_of_nonneg (sum_le_sum fun v _ => ?_) (finsum_nonneg fun _ => Real.posLog_nonneg)
  rw [sum_congr rfl (g := fun _ => Real.posLog (v x)) fun φ m => by rw [← (mem_filter.1 m).2]; rfl,
    sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

theorem exists_extension {K : Type} [Field K] [NumberField K] (φ : K →ₐ[ℚ] Qbar) (e : K →+* ℂ) :
    ∃ E : Qbar →+* ℂ, ∀ y, E (φ y) = e y := by
  let := φ.toRingHom.toAlgebra
  have : Algebra.IsAlgebraic K Qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  exact ⟨ComplexEmbedding.lift Qbar e, ComplexEmbedding.lift_algebraMap_apply Qbar e⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} {X : Family ℓ g}

theorem patch {P : Patch X} (S : P.Standard) : ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (φ : K →ₐ[ℚ] Qbar)
    (x : Fin X.m → K) (a : (K →+* ℂ) → HomologyBasisIndex g → ℤ), P.In (φ ∘ x) → (∀ e, a e ≠ 0) →
    𝔼 e : K →+* ℂ, (‖X.period (e ∘ x) fun i => a e i‖ ^ 2)⁻¹ ≤ C * height (φ ∘ x) := by
  obtain ⟨C, hC⟩ := Peak.Metric.metrics S
  obtain ⟨D, hD⟩ := absLogHeight_aeval P.f
  refine ⟨64 * (C * (D + 1) + 1), fun K _ _ φ x a hx ne => ?_⟩
  let c (i : Option (Fin X.m)) : K := i.elim (MvPolynomial.aeval x P.f)⁻¹ x
  have hc (i) : P.coord (φ ∘ x) i = φ (c i) := by
    cases i with
    | none =>
      change (MvPolynomial.aeval (φ ∘ x) P.f)⁻¹ = φ (MvPolynomial.aeval x P.f)⁻¹
      rw [map_inv₀, MvPolynomial.comp_aeval_apply]
      rfl
    | some i => rfl
  have one := one_le_height (φ ∘ x)
  have sum : 𝔼 e : K →+* ℂ, ∑ i, posLog ‖e (c i)‖ + 1 ≤ (D + 1) * height (φ ∘ x) := by
    rw [expect_sum_comm]
    have : ∑ i, 𝔼 e : K →+* ℂ, posLog ‖e (c i)‖ ≤ ∑ i, absLogHeight₁ (P.coord (φ ∘ x) i) :=
      sum_le_sum fun i _ => by rw [hc, absLogHeight_map]; exact expect_posLog_le _
    simp only [Fintype.sum_option (f := fun i => absLogHeight₁ _), Patch.coord, Option.elim, absLogHeight_inv] at this
    have h := hD (φ ∘ x)
    rw [add_mul, one_mul]
    nth_rw 2 [height]
    linarith
  calc _ ≤ 𝔼 e : K →+* ℂ, 64 * (C * (∑ i, posLog ‖e (c i)‖ + 1) + 1) := expect_le_expect fun e _ => by
        obtain ⟨E, hE⟩ := exists_extension φ e
        obtain ⟨T, hT⟩ := hC (φ ∘ x) ⟨0, (NormedField.toAbsoluteValue _).comp E.injective, .inl ⟨rfl, E, fun _ => rfl⟩⟩ E hx
          fun _ => rfl
        have l := inv_period_le T.isTheta hT (ne e)
        rw [show E ∘ φ ∘ x = e ∘ x from funext fun i => hE _] at l
        refine l.trans_eq ?_
        congr 4
        refine sum_congr rfl fun i _ => ?_
        rw [posLog_eq_log_max_one (norm_nonneg _), hc, ← hE]
        rfl
    _ ≤ _ := by
      rw [← mul_expect, expect_add_distrib, Fintype.expect_const, ← mul_expect, expect_add_distrib, Fintype.expect_const]
      nlinarith [mul_le_mul_of_nonneg_left sum C.cast_nonneg]

end Masser

theorem masser {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} {X : Family ℓ g} (h : X.HasCurves) :
    ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (x : Fin X.m → K) (a : (K →+* ℂ) → HomologyBasisIndex g → ℤ),
      X.IsPointOfBase x → (∀ e, a e ≠ 0) → 𝔼 e : K →+* ℂ, (‖X.period (e ∘ x) fun i => a e i‖ ^ 2)⁻¹ ≤ C * height x := by
  obtain ⟨N, P, S, cover, -⟩ := h.exists_patches
  choose C hC using fun k => Masser.patch (S k)
  refine ⟨∑ k, |C k|, fun K _ _ x a on ne => ?_⟩
  let φ : K →ₐ[ℚ] Qbar := IsAlgClosed.lift
  have same : height (φ ∘ x) = height x := by
    unfold height
    congr 1
    exact sum_congr rfl fun i _ => (absLogHeight_map φ _).trans (absLogHeight_map (.id ℚ K) _).symm
  obtain ⟨k, hk⟩ := cover (φ ∘ x) fun f hf => by
    have := MvPolynomial.comp_aeval_apply x φ f
    rw [on f hf, map_zero] at this
    exact this.symm
  rw [← same]
  exact (hC k K φ x a hk ne).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (single_le_sum (f := fun k => |C k|) (fun _ _ => abs_nonneg _) (mem_univ k))) (zero_le_one.trans (one_le_height _)))

example {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} {X : Family ℓ g} (h : X.HasCurves) (A : X.Arithmetic) : X.Arithmetic :=
  { A with masser := masser h }

end AbelianMotives.ClassicalResults₂
