import Mathlib

namespace ReciprocityAllWeights.FrobeniusSemisimplicity₂

theorem range_pow_succ_smul {R A : Type} [CommRing R] [AddCommGroup A] [Module R A] (ϖ : R) (θ : Module.End R A) (i : ℕ) :
    LinearMap.range (ϖ ^ (i + 1) • θ) = (LinearMap.range (ϖ ^ i • θ)).map (ϖ • (1 : Module.End R A)) := by
  rw [← LinearMap.range_comp]
  congr 1
  ext x
  simp [pow_succ', mul_smul]

theorem two_mul_card_le {R A : Type} [CommRing R] [AddCommGroup A] [Module R A] [Finite A] (ϖ : R) (θ : Module.End R A) {k i : ℕ}
    (top : ϖ ^ k • θ = 0) (ne : ϖ ^ i • θ ≠ 0) :
    2 * Nat.card (LinearMap.range (ϖ ^ (i + 1) • θ)) ≤ Nat.card (LinearMap.range (ϖ ^ i • θ)) := by
  have le : LinearMap.range (ϖ ^ (i + 1) • θ) ≤ LinearMap.range (ϖ ^ i • θ) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨ϖ • x, by simp [pow_succ', mul_smul]⟩
  have strict : LinearMap.range (ϖ ^ (i + 1) • θ) ≠ LinearMap.range (ϖ ^ i • θ) := fun eq => by
    have all (j : ℕ) : LinearMap.range (ϖ ^ (i + j) • θ) = LinearMap.range (ϖ ^ i • θ) := by
      induction j with
      | zero => rfl
      | succ j ih => rw [← add_assoc, range_pow_succ_smul, ih, ← range_pow_succ_smul, eq]
    have := all k
    rw [pow_add, mul_smul, top, smul_zero, LinearMap.range_zero] at this
    exact ne (LinearMap.range_eq_bot.1 this.symm)
  obtain ⟨c, hc⟩ : Nat.card (LinearMap.range (ϖ ^ (i + 1) • θ)) ∣ Nat.card (LinearMap.range (ϖ ^ i • θ)) :=
    AddSubgroup.card_dvd_of_injective (Submodule.inclusion le).toAddMonoidHom (Submodule.inclusion_injective le)
  have pos : 0 < Nat.card (LinearMap.range (ϖ ^ i • θ)) := Nat.card_pos
  rcases c with _ | _ | c
  · omega
  · refine absurd (SetLike.coe_injective (Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) le ?_)) strict
    simpa using hc.le
  · rw [hc]
    nlinarith [Nat.zero_le (Nat.card (LinearMap.range (ϖ ^ (i + 1) • θ)) * c)]

theorem two_pow_mul_card_le {R A : Type} [CommRing R] [AddCommGroup A] [Module R A] [Finite A] (ϖ : R) (θ : Module.End R A) {k e d : ℕ}
    (top : ϖ ^ k • θ = 0) (ne : ϖ ^ (e + d) • θ ≠ 0) :
    2 ^ d * Nat.card (LinearMap.range (ϖ ^ (e + d) • θ)) ≤ Nat.card (LinearMap.range (ϖ ^ e • θ)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have ne' : ϖ ^ (e + d) • θ ≠ 0 := fun h => ne (by rw [← add_assoc, pow_succ', mul_smul, h, smul_zero])
    refine le_trans ?_ (ih ne')
    rw [pow_succ 2 d, mul_assoc]
    exact Nat.mul_le_mul_left _ (two_mul_card_le ϖ θ top ne')

theorem log_card_add_le {R A : Type} [CommRing R] [AddCommGroup A] [Module R A] [Finite A] (ϖ : R) (θ : Module.End R A) {k e d : ℕ}
    (top : ϖ ^ k • θ = 0) (ne : ϖ ^ (e + d) • θ ≠ 0) :
    Real.log (Nat.card (LinearMap.range (ϖ ^ (e + d) • θ))) + d * Real.log 2 ≤ Real.log (Nat.card (LinearMap.range (ϖ ^ e • θ))) := by
  have pos : (0 : ℝ) < Nat.card (LinearMap.range (ϖ ^ (e + d) • θ)) := by exact_mod_cast Nat.card_pos
  have le : (2 : ℝ) ^ d * Nat.card (LinearMap.range (ϖ ^ (e + d) • θ)) ≤ Nat.card (LinearMap.range (ϖ ^ e • θ)) := by
    exact_mod_cast two_pow_mul_card_le ϖ θ top ne
  have := Real.log_le_log (by positivity) le
  rw [Real.log_mul (by positivity) pos.ne', Real.log_pow] at this
  linarith

end ReciprocityAllWeights.FrobeniusSemisimplicity₂
