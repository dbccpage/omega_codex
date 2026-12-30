import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.DeRhamLattice
import Gln.Reciprocity.FontaineMazur.DeRham.Purity.Main

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

open Filter FontaineMazurTheory.Traces.Galois FontaineMazurTheory.Character FontaineMazurTheory.Character.Euler

namespace FontaineMazurTheory.DeRham

open Kummer Purity

def LatticesAreIntegral : Prop :=
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] (ℓ : ℕ) [Fact ℓ.Prime] (n w : ℕ)
    (M : Gal(Ω/ℚ) →* Matrix (Fin n) (Fin n) ℤ_[ℓ]), Continuous M → (∃ first, UnramifiedFrom first M.ker) →
    0 < w → WeightsIn w M → AreSmallIntegers fun p => (p : ℚ_[ℓ]) ^ w * ((M (Primes.frob Ω p)⁻¹).trace : ℤ_[ℓ])

theorem Kummer.areSmallIntegers_congr {k : Type} [Field k] {a a' : ℕ → k} (h : AreSmallIntegers a) (ℓ : ℕ)
    (eq : ∀ p, p.Prime → p ≠ ℓ → a p = a' p) : AreSmallIntegers a' := by
  obtain ⟨E, _, _, ι, exceptions, few, small⟩ := h
  refine ⟨E, inferInstance, inferInstance, ι, exceptions, few, fun ε pos => ?_⟩
  filter_upwards [small ε pos, eventually_ne_atTop ℓ] with p small ne hp
  exact eq p hp ne ▸ small hp

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ n : ℕ} [Fact ℓ.Prime]
  {M : Gal(Ω/ℚ) →* Matrix (Fin n) (Fin n) ℤ_[ℓ]}

theorem Kummer.unramified_scale (h : ∃ first, UnramifiedFrom first M.ker) (t : ℕ) :
    ∃ first, UnramifiedFrom first (scale (normCharacter Ω ℓ ^ t) M).ker := by
  obtain ⟨first, h⟩ := h
  refine ⟨first + (ℓ + 1), fun p hp le 𝔓 max mem σ hσ => ?_⟩
  have h₁ : M σ = 1 := h p hp (by omega) 𝔓 max mem hσ
  have h₂ : normCharacter Ω ℓ σ = 1 := unramifiedFrom_normCharacter p hp (by omega) 𝔓 max mem hσ
  simp [h₁, h₂]

theorem LatticesAreIntegral.hasIntegralTraces (h : LatticesAreIntegral) (cont : Continuous M)
    (unramified : ∃ first, UnramifiedFrom first M.ker) (periods : HasPeriodsIn (positive ℓ) M) :
    HasIntegralTraces M := by
  obtain ⟨w, weights, pos⟩ := (periods.eventually_weightsIn.and (eventually_gt_atTop 0)).exists
  refine ⟨cont, unramified, areSmallIntegers_congr (h Ω ℓ n w (scale (normCharacter Ω ℓ ^ w) (Kummer.dual M))
    (((continuous_normCharacter Ω ℓ).pow w).smul (cont.comp continuous_inv).matrix_transpose)
    (unramified_scale (unramified.imp fun _ h => h.mono le_rfl fun g hg => ?_) w) pos weights.dual) ℓ fun p hp ne => ?_⟩
  swap
  · simp [show M g⁻¹ = 1 from M.ker.inv_mem hg]
  · have : (p : ℚ_[ℓ]) * normCharacter Ω ℓ (Primes.frob Ω p)⁻¹ = 1 := by
      rw [← PadicInt.coe_natCast, ← normCharacter_of_isFrobenius hp ne (Primes.isFrobenius_frob Ω hp),
        ← PadicInt.coe_mul, ← map_mul, mul_inv_cancel, map_one, PadicInt.coe_one]
    simp [← mul_assoc, ← mul_pow, this]

theorem LatticesAreIntegral.hasIntegralTwist (h : LatticesAreIntegral) (cont : Continuous M)
    (unramified : ∃ first, UnramifiedFrom first M.ker) (periods : HasPeriodsIn (ℓ := ℓ) ⊤ M) : HasIntegralTwist M := by
  obtain ⟨t, positive⟩ := periods.eventually_positive.exists
  exact ⟨cont, unramified, t, areSmallIntegers_congr (h.hasIntegralTraces (M := scale (normCharacter Ω ℓ ^ t) M)
    (((continuous_normCharacter Ω ℓ).pow t).smul cont) (unramified_scale unramified t) positive).traces ℓ
    fun p hp ne => by simp [normCharacter_of_isFrobenius hp ne (Primes.isFrobenius_frob Ω hp)]⟩

theorem Kummer.exists_isArithmeticOfWeight {K : Type} [Field K] [NumberField K] [Algebra K Ω] {r : ℕ}
    {ρ : Gal(Ω/K) →* GL (Fin r) (PadicAlgCl ℓ)} (h : HasIntegralTraces M) (U : Traces.UPlus) (irr : NoStableSubspace ρ)
    (coeff : IsCoefficient M fun σ => (ρ σ).val.trace) : ∃ w, IsArithmeticOfWeight ρ w := by
  obtain rfl | pos := r.eq_zero_or_pos
  · exact ⟨0, ℚ, inferInstance, inferInstance, Rat.castHom _, ∅, 1,
      fun _ _ _ _ _ => ⟨fun _ _ => Subsingleton.elim _ _, by simp⟩,
      fun _ _ n => by cases n <;> simp [Polynomial.coeff_one, isIntegral_one, isIntegral_zero], by simp⟩
  obtain ⟨c, eq⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 coeff
  obtain ⟨bad, w, τ, arithmetic, summand⟩ := h.exists_isSummand U (H := (inclusion Ω K).range)
    (isOpenEmbedding_inclusion Ω K).isOpen_range (isIrreducibleTrace_extendedTrace pos irr)
    ⟨∑ a, c a • Matrix.entryLinearMap _ _ a.1 a.2, by
      rintro _ ⟨σ, rfl⟩
      rw [extendedTrace_inclusion, ← congrFun eq σ]
      simp [algebraMap_coe]⟩
  exact ⟨w, irr.isArithmeticOfWeight (arithmetic.of_isSummand summand)⟩

theorem Kummer.isGalois_rat (K Ω : Type) [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    [IsAlgClosure K Ω] : IsGalois ℚ Ω :=
  have : IsAlgClosure ℚ Ω := .ofAlgebraic ℚ K Ω
  inferInstance

theorem LatticesAreIntegral.geometric (h : LatticesAreIntegral) (U : Traces.UPlus) :
    GeometricRepresentationsAreArithmetic := by
  intro F _ _ ℓ _ r ρ hρ irr ramified deRham
  have := isGalois_rat F (AlgebraicClosure F)
  obtain ⟨n, M, cont, unramified, periods, coeff⟩ := deRham.coefficientsIn.exists_lattice le_top hρ ramified
  exact (h.hasIntegralTwist cont unramified periods).exists_polynomials U irr coeff

theorem LatticesAreIntegral.effective (h : LatticesAreIntegral) (U : Traces.UPlus) :
    EffectiveRepresentationsAreArithmetic := by
  intro F _ _ ℓ _ r ρ hρ irr ramified deRham
  have := isGalois_rat F (AlgebraicClosure F)
  obtain ⟨n, M, cont, unramified, periods, coeff⟩ := deRham.coefficientsIn.exists_lattice le_rfl hρ ramified
  exact Kummer.exists_isArithmeticOfWeight (h.hasIntegralTraces cont unramified periods) U irr coeff

end FontaineMazurTheory.DeRham
