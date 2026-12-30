import Gln.GaussianModel.Ramanujan.Primitive.TamagawaSeries
import Mathlib.RingTheory.PowerSeries.Derivative

noncomputable section
namespace FormsAsCovers.Tests
open Finset RamanujanBound RamanujanBound.Lat RamanujanBound.Primitive PowerSeries
variable {k : ℕ}

theorem sum_powers_mul (β : Fin k → ℂ) (N : ℕ) :
    ∑ j ∈ range (N + 1), (∑ i, (β i ^ j - 0 ^ j)) * (ratio 0 β).coeff (N - j) = N * (ratio 0 β).coeff N := by
  have g (b : ℂ) : PowerSeries.mk (b ^ ·) * (1 - C b * X) = 1 := by
    simpa [rescale_mk] using congrArg (rescale b) (mk_one_mul_one_sub_eq_one ℂ)
  have d (s : Finset (Fin k)) : X * derivative (R := ℂ) (∏ i ∈ s, (1 - C (β i) * X)) = -(∑ i ∈ s, (PowerSeries.mk (β i ^ ·) - 1)) * ∏ i ∈ s, (1 - C (β i) * X) := by
    induction s using cons_induction with
    | empty => simp
    | cons i s _ ih =>
      have : derivative (R := ℂ) (1 - C (β i) * X) = -C (β i) := by simp
      simp only [prod_cons, sum_cons, Derivation.leibniz, smul_eq_mul, this]
      linear_combination (1 - C (β i) * X) * ih + (∏ i ∈ s, (1 - C (β i) * X)) * g (β i)
  have e : ratio 0 β * ∏ i, (1 - C (β i) * X) = 1 := by
    rw [ratio_zero]; refine Eq.trans (congrArg _ ?_) (inv_mul_euler β)
    rw [euler, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]; simp
  have e' := congrArg (derivative (R := ℂ)) e
  simp only [Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero] at e'
  have : (∑ i, (PowerSeries.mk (β i ^ ·) - 1)) * ratio 0 β = X * derivative (R := ℂ) (ratio 0 β) :=
    mul_right_cancel₀ (right_ne_zero_of_mul_eq_one e) (by linear_combination ratio 0 β * d univ - X * e')
  convert congrArg (coeff N) this using 1
  · simp [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, zero_pow_eq, -sum_sub_distrib]
  · cases N <;> simp [coeff_derivative, mul_comm]

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
  [Finite (IsLocalRing.ResidueField O)] {A B : Lat O K k}

open Classical in
def mangoldt (A : Lat O K k) (N : ℕ) (B : Lat O K k) : ℤ := N - ∑ j : Fin N, ∑ C ∈ below j A with B ≤ C, mangoldt A j C

open Classical in
theorem sum_mangoldt {N} (m : B ∈ below N A) : ∑ j ∈ range (N + 1), ∑ C ∈ below j A with B ≤ C, mangoldt A j C = N := by
  rw [sum_range_succ, sum_eq_single_of_mem B (by simpa), mangoldt, sum_range, add_sub_cancel]
  simp only [mem_filter, mem_below] at m ⊢
  exact fun C h n => (n (eq_of_level_le h.2 (by omega)).symm).elim

theorem sum_mangoldt_smul {V : Type*} [AddCommGroup V] [Module ℂ V] {α : Fin k → ℂ} {f : Lat O K k → V} (h : IsEigen α⁻¹ f) {N : ℕ} (n : N ≠ 0) :
    ∑ B ∈ below N A, mangoldt A N B • f B = (((√(residues O) : ℝ) : ℂ) ^ ((k - 1) * N) * ∑ i, α i ^ N) • f A := by
  classical
  obtain ⟨β, hβ⟩ : ∃ β, β = ((√(residues O) : ℝ) : ℂ) ^ (k - 1) • α := ⟨_, rfl⟩
  have t (N A) : ∑ B ∈ below N A, f B = (ratio 0 β).coeff N • f A := by rw [h.below, heckeSeries, inv_inv, hβ]
  suffices ∀ N, ∑ B ∈ below N A, mangoldt A N B • f B = (∑ i, (β i ^ N - 0 ^ N)) • f A by simp [this, n, hβ, mul_pow, pow_mul, mul_sum]
  intro N
  induction N using Nat.strong_induction_on with | _ N ih =>
  have e : ∑ j ∈ range (N + 1), (ratio 0 β).coeff (N - j) • ∑ C ∈ below j A, mangoldt A j C • f C = ((N : ℂ) * (ratio 0 β).coeff N) • f A := calc
    _ = ∑ j ∈ range (N + 1), ∑ B ∈ below N A, ∑ C ∈ below j A with B ≤ C, mangoldt A j C • f B := sum_congr rfl fun j m => by
      simp only [smul_sum, ← smul_comm (mangoldt _ _ _), ← t]
      refine sum_comm' fun C B => ?_
      simp only [mem_filter, mem_below, mem_range] at m ⊢
      grind
    _ = _ := by
      rw [sum_comm, mul_smul, ← t, smul_sum]
      exact sum_congr rfl fun B m => by simp only [← sum_smul, sum_mangoldt m, natCast_zsmul, Nat.cast_smul_eq_nsmul]
  rw [← sum_powers_mul, sum_smul, sum_range_succ, sum_range_succ,
    sum_congr rfl fun j m => by rw [ih j (mem_range.1 m), ← mul_smul, mul_comm], add_right_inj] at e
  simpa [ratio_zero, coeff_euler] using e

end FormsAsCovers.Tests
