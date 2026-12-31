import Gln.Reciprocity.FontaineMazur.Traces.Galois.ChebotarevOpenSubgroups
import Gln.Reciprocity.FontaineMazur.Traces.Galois.Congruence
import Gln.Reciprocity.FontaineMazur.Traces.Galois.Cyclotomic
import Gln.Reciprocity.FontaineMazur.Primes.FrobeniusDense

noncomputable section

open NumberField Real

namespace FontaineMazurTheory.Traces.Galois

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {ℓ r first : ℕ} [hℓ : Fact ℓ.Prime]
  {ρ : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) ℤ_[ℓ]}

theorem FiniteInertia.exists_wildDvd (finite : FiniteInertia ℓ ρ.ker) :
    ∃ m ≠ 0, ∀ n, WildDvd (matrixMod ρ n).ker m := by
  obtain ⟨𝔏, max, mem⟩ := exists_isMaximal_mem Ω hℓ.out
  refine ⟨_, mul_ne_zero (finite 𝔏 max mem) (index_ker_le_card (matrixMod ρ 1)).1, fun n p hp => ?_⟩
  rcases eq_or_ne p ℓ with rfl | ne
  · exact ⟨𝔏, max, mem, fun k dvd =>
      (dvd.trans (Subgroup.relIndex_dvd_of_le_left _ (ker_le_ker_matrixMod ρ n))).mul_right _⟩
  · obtain ⟨𝔓, max, mem, wild⟩ := wildDvd_index (matrixMod ρ n).ker p hp
    obtain ⟨j, index⟩ := exists_index_ker_matrixMod_dvd ρ n
    exact ⟨𝔓, max, mem, fun k dvd => ((Nat.coprime_pow_primes k j hp hℓ.out ne).dvd_of_dvd_mul_left
      ((wild k dvd).trans index)).mul_left _⟩

theorem trace_mem_of_isClosed (hρ : Continuous ρ) {s : Set ℤ_[ℓ]} (closed : IsClosed s)
    (mem : ∀ p, p.Prime → first ≤ p → (ρ (Primes.frob Ω p)).trace ∈ s) (σ : Gal(Ω/ℚ)) :
    (ρ σ).trace ∈ s := by
  refine (Primes.dense_conj_frobenius (fun _ => Primes.isFrobenius_frob Ω) (.range first)).induction
    (P := fun σ => (ρ σ).trace ∈ s) ?_ (closed.preimage hρ.matrix_trace) σ
  rintro _ ⟨p, τ, hp, good, rfl⟩
  rw [map_mul, Matrix.trace_mul_comm, ← map_mul, inv_mul_cancel_left]
  exact mem p hp (by simpa using good)

variable [IsAlgClosed Ω] (h : UPlus) (hρ : Continuous ρ) (unramified : UnramifiedFrom first ρ.ker)
  (rank : ¬ℓ ∣ r)

include hρ unramified in
theorem exists_level_linear (large : h.choose ≤ first) (lt : ℓ < first) :
    ∃ C : ℕ, ∀ n : ℕ, Nonempty ((frobGroup Ω first h.choose).Level
      ((matrixMod ρ n).ker ⊓ (characterMod (normCharacter Ω ℓ) n).ker) (C * (n + 1))) := by
  obtain ⟨C, hC⟩ := exists_nat_ge (max (first + 2 + log first.factorial) (log (ℓ ^ (r ^ 2 + 1) : ℕ)))
  obtain ⟨h₁, h₂⟩ := max_le_iff.1 hC
  refine ⟨C, fun n => ?_⟩
  have ne := Subgroup.index_inf_ne_zero (index_ker_le_card (matrixMod ρ n)).1
    (index_ker_le_card (characterMod (normCharacter Ω ℓ) n)).1
  refine nonempty_level h large
    ((isOpen_ker_matrixMod n hρ).inter (isOpen_ker_characterMod n (continuous_normCharacter Ω ℓ)))
    ((unramified.mono le_rfl (ker_le_ker_matrixMod ρ n)).inf
      (unramifiedFrom_normCharacter.mono lt (ker_le_ker_characterMod _ n))) ne (wildDvd_index _) ?_
  have := log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero ne)) (Nat.cast_le.2 (index_inf_le ρ _ n))
  rw [Nat.cast_pow _ n, log_pow, Fintype.card_fin] at this
  grw [h₁, this, h₂]
  linarith

abbrev toRep : Rep where
  toFrobGroup := frobGroup Ω (first + h.choose + ℓ + 1) h.choose
  ℓ := ℓ
  r := r
  not_dvd := rank
  ρ := ρ
  χ := normCharacter Ω ℓ
  χ_frob {p} good := normCharacter_of_isFrobenius good.1
    (by have : first + h.choose + ℓ + 1 ≤ p := good.2; omega) (Primes.isFrobenius_frob Ω good.1)
  exists_level := exists_level_linear h hρ (unramified.mono (by omega) le_rfl) (by omega) (by omega)
  equidistributed n := equidistributed _ (isOpen_ker_matrixMod n hρ)
    (unramified.mono (by omega) (ker_le_ker_matrixMod ρ n))

theorem boundedConductor (finite : FiniteInertia ℓ ρ.ker) :
    (toRep h hρ unramified rank).BoundedConductor := by
  obtain ⟨m, hm, wild⟩ := finite.exists_wildDvd
  exact ⟨_, fun n => nonempty_level (first := first + h.choose + ℓ + 1) h (by omega)
    (isOpen_ker_matrixMod n hρ) (unramified.mono (by omega) (ker_le_ker_matrixMod ρ n)) hm (wild n)
    le_rfl⟩

end FontaineMazurTheory.Traces.Galois
