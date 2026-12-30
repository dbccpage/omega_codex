import Gln.Motives.Weights.Statement
import Gln.Motives.AbelianVarieties.Comparison.CharacterMultiplicity
import Gln.GaussianModel.Foundations.MotivesFromCodes

noncomputable section
namespace AbelianMotives.ModelBaseHypothesis
open Weights.Statement Weights.Rep Motives.Galois Module Filter Asymptotics
open GaussianFoundations.SlidingFunctions.Consequences (occurrences HasExponent IsGoodPrime)

theorem exists_sum_sub_sum {f g : ℕ → ℝ} (h : ∀ᶠ p in atTop, f p = g p) :
    ∃ c, ∀ᶠ n in atTop, ∑ p ∈ Finset.range (n + 1), f p - ∑ p ∈ Finset.range (n + 1), g p = c := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨∑ p ∈ Finset.range N, (f p - g p), (eventually_ge_atTop N).mono fun n l => ?_⟩
  rw [← Finset.sum_sub_distrib]
  exact (Finset.sum_subset (fun x m => Finset.mem_range.2 ((Finset.mem_range.1 m).trans_le (l.trans n.le_succ)))
    fun x _ m => sub_eq_zero.2 (hN x (not_lt.1 (mt Finset.mem_range.2 m)))).symm

theorem const_isBigO (c : ℝ) {θ : ℝ} (h : 0 ≤ θ) :
    (fun _ : ℝ => c) =O[atTop] fun x : ℝ => x ^ (θ + 1 / 2) * Real.log x ^ 2 := by
  refine .of_bound ‖c‖ ?_
  filter_upwards [eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1] with x h1 h2
  refine le_mul_of_one_le_right (norm_nonneg c) (le_trans ?_ (Real.le_norm_self _))
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h1 (by linarith)) (one_le_pow₀ h2)

theorem cancels_of_good {a a' : ℕ → ℤ} {θ γ : ℝ} {P : ℕ → Prop} {_ : DecidablePred P} (nonneg : 0 ≤ θ)
    (O : (fun x : ℝ => (∑ p ∈ Finset.Iic ⌊x⌋₊ with P p, a' p * Real.log p) - γ * x ^ (⌊θ⌋₊ + 1) / (⌊θ⌋₊ + 1))
      =O[atTop] fun x => x ^ (θ + 1 / 2) * Real.log x ^ 2)
    (prime : ∀ p, P p → p.Prime) (h : ∀ᶠ p : ℕ in atTop, p.Prime → P p ∧ a p = a' p) : Cancels a θ γ := by
  obtain ⟨c, hc⟩ := exists_sum_sub_sum (f := fun p => if p.Prime then (a p : ℝ) * Real.log p else 0)
    (g := fun p => if P p then (a' p : ℝ) * Real.log p else 0) (h.mono fun p hp => by
      by_cases q : p.Prime
      · rw [if_pos q, if_pos (hp q).1, (hp q).2]
      · rw [if_neg q, if_neg (mt (prime p) q)])
  refine ⟨2, ((const_isBigO c nonneg).add O).congr' ?_ .rfl⟩
  filter_upwards [(tendsto_nat_floor_atTop (α := ℝ)).eventually hc] with x hx
  have e : Finset.Iic ⌊x⌋₊ = Finset.range (⌊x⌋₊ + 1) := by
    ext p
    rw [Finset.mem_Iic, Finset.mem_range, Nat.lt_succ_iff]
  rw [Nat.primesLE_eq_filter_range, e, Finset.sum_filter, Finset.sum_filter, ← hx]
  ring

variable {ℓ : ℕ} [Fact ℓ.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V]

theorem cancels {ρ : Representation ℚ_[ℓ] AbsoluteGaloisGroupOfRationals V} {a : ℕ → ℤ} {θ : ℝ} (h : IsGaloisRep ρ)
    (sm : SmallValues ρ.character a θ) :
    Cancels a θ (multiplicityOf ρ ((powMonoidHom ⌊θ⌋₊).comp (χ₁ ℓ) : AbsoluteGaloisGroupOfRationals →* ℚ_[ℓ])) := by
  obtain ⟨ι⟩ := GaussianFoundations.Fourth.basics.embedding ℓ
  obtain ⟨R, tr, one⟩ : ∃ R : AbsoluteGaloisGroupOfRationals →ₜ* Matrix (Fin (finrank ℚ_[ℓ] V)) (Fin (finrank ℚ_[ℓ] V)) ℚ_[ℓ],
      (∀ σ, (R σ).trace = ρ.character σ) ∧ ∀ σ, ρ σ = 1 → R σ = 1 :=
    ⟨⟨toMatrices (finBasis _ V) ρ, continuous_toMatrices _ h.continuous⟩, trace_toMatrices _ ρ, fun σ e =>
      (toMatrices_apply _ ρ σ).trans (by rw [e, LinearMap.toMatrix_one])⟩
  obtain ⟨C, bound⟩ := sm.bound
  have exp : HasExponent R θ := ⟨sm.nonneg, h.unramified.mono fun p u q σ i => one σ (u q σ i), C,
    sm.eq.mono fun p e q σ f => ⟨a p, (tr σ).trans (e q σ f), bound p q⟩⟩
  obtain ⟨a', e', O⟩ := GaussianFoundations.Fourth.consequences.cancellation ℓ _ R θ ι exp
  have m : occurrences (fun σ => ι (R σ).trace) {GaussianFoundations.SlidingFunctions.cyclo ι ^ ⌊θ⌋₊} =
      multiplicityOf ρ ((powMonoidHom ⌊θ⌋₊).comp (χ₁ ℓ) : AbsoluteGaloisGroupOfRationals →* ℚ_[ℓ]) := by
    have e1 : (fun σ => ι (R σ).trace) = fun σ => ι (ρ.character σ) := funext fun σ => congrArg ι (tr σ)
    have e2 : GaussianFoundations.SlidingFunctions.cyclo ι ^ ⌊θ⌋₊ =
        fun σ => ι (((powMonoidHom ⌊θ⌋₊).comp (χ₁ ℓ) : AbsoluteGaloisGroupOfRationals →* ℚ_[ℓ]) σ) :=
      funext fun σ => (map_pow ι (χ ℓ σ) ⌊θ⌋₊).symm
    rw [e1, e2]
    exact occurrences_eq_multiplicityOf GaussianFoundations.Fourth.consequences.choices ι ρ _
  rw [← m]
  refine cancels_of_good (P := IsGoodPrime R) (a' := a') sm.nonneg O (fun _ g => g.1) ?_
  filter_upwards [exp.unramified, sm.eq, eventually_ne_atTop ℓ] with p u e n q
  have f := GaussianFoundations.SlidingFunctions.isFrobenius_frobOf q
  exact ⟨⟨q, n, u q⟩, Int.cast_injective (((tr _).trans (e q _ f)).symm.trans (e' p _ ⟨q, n, u q⟩ f))⟩

theorem square_root_cancellation (ℓ : ℕ) [Fact ℓ.Prime] : Weights.Statement.TheoremB ℓ := by
  intro V _ _ _ ρ a θ h sm
  have e : χPow ℓ ⌊θ⌋₊ = fun g : AbsoluteGaloisGroupOfRationals =>
      algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (((powMonoidHom ⌊θ⌋₊).comp (χ₁ ℓ) : AbsoluteGaloisGroupOfRationals →* ℚ_[ℓ]) g) :=
    funext fun g => (zpow_natCast _ _).trans (map_pow (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) (χ ℓ g) ⌊θ⌋₊).symm
  rw [e, multiplicityOf_map _ (character_overClosure ρ)]
  exact cancels h sm

theorem traceTheorem : Motives.Statement.TraceSquareRootCancellation := by
  intro V _ _ _ ρ a θ h sm
  exact ⟨_, cancels ⟨h.continuous, h.unramified⟩ ⟨sm.nonneg, sm.eq, sm.bound⟩,
    fun s => multiplicityOf_semisimple s _⟩

end AbelianMotives.ModelBaseHypothesis
