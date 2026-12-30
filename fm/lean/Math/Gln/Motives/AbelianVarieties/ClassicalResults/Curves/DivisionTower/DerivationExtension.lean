import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.GaloisCoordinates

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Curves
open ShtukaTheory.Abelian Tower Polynomial

variable {ℓ : ℕ} [Fact ℓ.Prime] {g r : ℕ}

theorem derivation_zero {C : Tower ℓ g r} {d : ℕ} {δ : Qbar[X]} (G : Generic' C d δ) : Derivation C δ 0 := by
  intro f hf
  rw [G.level_zero] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨i, rfl⟩ := h
    exact G.derivation i
  | algebraMap a => exact ⟨0, zero_mem _, by rw [AlgHom.commutes, _root_.Derivation.map_algebraMap, map_zero, mul_zero]⟩
  | add x y _ _ a b =>
    obtain ⟨x', hx, a⟩ := a
    obtain ⟨y', hy, b⟩ := b
    exact ⟨x' + y', add_mem hx hy, by rw [map_add, map_add, map_add, a, b, mul_add]⟩
  | mul x y mx my a b =>
    obtain ⟨x', hx, a⟩ := a
    obtain ⟨y', hy, b⟩ := b
    rw [← G.level_zero] at mx my
    refine ⟨x * y' + y * x', add_mem (mul_mem mx hy) (mul_mem my hx), ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, a, b, _root_.Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

theorem lDerivation : LDerivation ℓ g r := by
  intro C d δ G _ F j u hu
  obtain ⟨ι, _, x, y, hx, hy, one, hxy, hyx⟩ := Galois.exists_coords G F j
  choose T hT eT using fun i k => derivation_zero G _ (Galois.trace_mem G (mul_mem (hx k) (mul_mem hu (hy i))))
  refine ⟨∑ i, ∑ k, x i * y k * T i k, sum_mem fun i _ => sum_mem fun k _ =>
    mul_mem (mul_mem (hx i) (hy k)) (level_mono (Nat.zero_le j) (hT i k)), ?_⟩
  let D : C.A → PowerSeries Qbar := fun f => δ * PowerSeries.derivative (C.taylor f)
  have mul (a b) : D (a * b) = C.taylor a * D b + C.taylor b * D a := by
    simp only [D]
    rw [map_mul, _root_.Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  have sum (a : ι → C.A) : D (∑ i, a i) = ∑ i, D (a i) := by
    simp only [D]
    rw [map_sum, map_sum, Finset.mul_sum]
  have first : ∑ i, C.taylor (x i) * D (u * y i) = D u + ∑ i, C.taylor (x i * u) * D (y i) := by
    rw [← one_mul (D u), ← map_one C.taylor, ← one, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [mul, map_mul, map_mul]; ring
  have second : ∑ i, C.taylor (x i) * D (u * y i) =
      C.taylor (∑ i, ∑ k, x i * y k * T i k) + ∑ k, C.taylor (x k * u) * D (y k) := by
    have h (k : ι) : C.taylor (x k * u) * D (y k) =
        ∑ i, C.taylor (x i) * (C.taylor (Galois.trace C j (x k * (u * y i))) * D (y k)) := by
      rw [← hxy (x k * u), map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_mul, mul_assoc, show y i * (x k * u) = x k * (u * y i) by ring]
    rw [(Finset.sum_congr rfl fun k _ => h k).trans Finset.sum_comm, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, ← Finset.sum_add_distrib, ← congrArg D (hyx (u * y i)), sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul, map_mul, map_mul, eT]; simp only [D]; ring
  exact (add_right_cancel (first.symm.trans second)).symm

end AbelianMotives.ClassicalResults₂.Curves
