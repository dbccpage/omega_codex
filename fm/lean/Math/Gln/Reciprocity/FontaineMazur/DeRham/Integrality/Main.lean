import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.Poles.DualsAndTrivialSummands
import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.Poles.ModerateHeights
import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.CommonDenominators
import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Main
import Gln.Reciprocity.FontaineMazur.DeRham.MovingFamily.Family.Level

noncomputable section

open Filter NumberField FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Galois FontaineMazurTheory.DeRham.Purity

namespace FontaineMazurTheory.DeRham.Integral

open Poles

variable {Ω n : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] [Fintype n] [DecidableEq n]
  {ℓ first w : ℕ} [hℓ : Fact ℓ.Prime] {M : Gal(Ω/ℚ) →* Matrix n n ℤ_[ℓ]}

theorem continuous_dual (h : Continuous M) : Continuous (dual M) := (h.comp continuous_inv).matrix_transpose

theorem continuous_twist (h : Continuous M) (w : ℕ) : Continuous (scale (normCharacter Ω ℓ ^ w) M) :=
  ((continuous_normCharacter Ω ℓ).pow w).smul h

theorem unramifiedFrom_twist (h : UnramifiedFrom first M.ker) (w : ℕ) :
    UnramifiedFrom (first + (ℓ + 1)) (scale (normCharacter Ω ℓ ^ w) M).ker := by
  intro p hp le 𝔓 max mem σ hσ
  have h₁ : M σ = 1 := h p hp (by omega) 𝔓 max mem hσ
  have h₂ : normCharacter Ω ℓ σ = 1 := unramifiedFrom_normCharacter p hp (by omega) 𝔓 max mem hσ
  simp [h₁, h₂]

def HasLocalTheorem (U : UPlus) (M : Gal(Ω/ℚ) →* Matrix n n ℤ_[ℓ]) (first w : ℕ) : Prop :=
  ∀ {r : ℕ} {ρ : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) ℤ_[ℓ]} (hρ : Continuous ρ)
    (unramified : UnramifiedFrom first ρ.ker) (rank : ¬ℓ ∣ r), IsPadding M ρ →
    ∃ C₀, Moves (Moving.largeRep C₀ U hρ unramified rank) w ∧
      ∃ (O : Size.Order ℤ_[ℓ]) (C : ℕ), ∀ x, (Moving.largeRep C₀ U hρ unramified rank).SizesLE O x ((x + 2) ^ C)

variable {U : UPlus} (h : HasLocalTheorem U M first w) (hM : Continuous M)
  (unramified : UnramifiedFrom first M.ker)
include h hM unramified

theorem HasLocalTheorem.areSmallIntegers :
    AreSmallIntegers fun p => (p : ℚ_[ℓ]) ^ w * ((M (Primes.frob Ω p)⁻¹).trace : ℚ_[ℓ]) := by
  obtain ⟨k, k0, rank⟩ : ∃ k > 0, ¬ℓ ∣ Fintype.card n + k := by
    by_contra! all
    exact hℓ.out.not_dvd_one ((Nat.dvd_add_right (all 1 one_pos)).1 (all 2 two_pos))
  obtain ⟨ρ, padding, ker, trace⟩ := exists_isPadding M k
  have hρ : Continuous ρ := continuous_matrix fun i j => by
    rcases padding i j with ⟨a, b, e⟩ | e | e <;> simp only [e]
    exacts [hM.matrix_elem a b, continuous_const, continuous_const]
  replace unramified := unramified.mono le_rfl ker
  obtain ⟨C₀, moves, O, C, sizes⟩ := h hρ unramified rank padding
  let R' := Moving.largeRep C₀ U (continuous_twist (continuous_dual hρ) w)
    (unramifiedFrom_twist (unramified.mono le_rfl (ker_le_dual ρ)) w) rank
  have twisted (q j) (good : R'.Good q) :
      R'.trace q j = (ρ ((Primes.frob Ω q)⁻¹ ^ j)).trace * (q : ℤ_[ℓ]) ^ (j * w) := by
    have : normCharacter Ω ℓ (Primes.frob Ω q) = q := R'.χ_frob good
    change (normCharacter Ω ℓ (Primes.frob Ω q ^ j) ^ w • (ρ (Primes.frob Ω q ^ j)⁻¹).transpose).trace = _
    rw [Matrix.trace_smul, Matrix.trace_transpose, map_pow, this, inv_pow, pow_mul, smul_eq_mul, mul_comm]
  obtain ⟨E, _, _, ι', ι, a, hι, ha, heights⟩ :=
    exists_heights (R := Moving.largeRep C₀ U hρ unramified rank) ⟨O, C, sizes⟩ (Algebraic.isAlgebraic_trace sizes)
  obtain ⟨c, hc, common⟩ := moves.commonDenominators ⟨n, inferInstance, inferInstance, M, k, k0, trace⟩ ι'
  replace heights := heights.restrict (good' := R'.Good) fun q good =>
    ⟨good.1, le_trans (by simp [R']) good.2⟩
  refine Poles.areSmallIntegers (R := R') hι hc (((heights.inv ha ρ).mul (.prime_pow ha w)).congr twisted)
    (fun a a' ha lt heights => ?_) k w fun p good => by rw [twisted p 1 good, trace]; simp; ring
  obtain ⟨b, ab, ba⟩ := exists_between lt
  have inverse := Heights.div (heights.congr fun q j good => (twisted q j good).symm) (.prime_pow ha w)
    fun q j good => pow_ne_zero _ (Nat.cast_ne_zero.2 good.1.ne_zero)
  refine mostPrimes (R := R') hι (fun p good => ?_) (common (ha.trans ab.le) ba ?_)
  · rw [twisted p 1 good, pow_one, one_mul, mul_comm]; rfl
  filter_upwards [inverse.isFraction hι ab, (inverse.inv ha ρ).isFraction hι ab, eventually_ge_atTop R'.first]
    with p h₁ h₂ le good
  simp only [pow_one, inv_inv] at h₁ h₂
  exact ⟨h₂ ⟨good.1, le⟩, h₁ ⟨good.1, le⟩⟩

end FontaineMazurTheory.DeRham.Integral
