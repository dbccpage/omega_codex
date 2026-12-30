import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Contact
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Depth

open Finset MetricLattice

namespace FontaineMazurTheory.DeRham.Bezout

open Bundle

variable {Λ : DepthSpace} {B : Bundle Λ} [B.IsNeutral] {U : ℕ → B.Sub} {V : B.Sub} {δ η : Λ} {H : ℝ} {N : ℕ}

theorem contact_add_sum_le (anti : Antitone U) (last : U N ≤ V) (height : ∀ k < N, (U k).DegGE (-H))
    (fin : V.FinDeg) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (apart : ∀ k : ℕ, δ ⊓ (k : ℝ) • η = 0)
    (red : ∀ k : ℕ, (U (k + 1)).red ((k : ℝ) • η) ≤ V.red ((k : ℝ) • η)) :
    contact δ (U 0) V + size η * (∑ k ∈ range N, relVal (U k) V - 2 * relVal (U 0) V) ≤ N * H - V.deg := by
  have key (k : ℕ) (le : k ≤ N) : (U k ⊔ V).FinDeg ∧ contact δ (U k) V +
      size η * (∑ i ∈ Ico k N, relVal (U i) V + (k - 2) * relVal (U k) V) ≤
        (N - k) * H - V.deg + (U k ⊔ V).deg := by
    induction le using Nat.decreasingInduction with
    | self => simp [sup_eq_right.2 last, fin, contact_of_le last, relVal_eq_zero_iff.2 last]
    | of_succ k lt ih =>
      obtain ⟨fin', ih⟩ := ih
      obtain ⟨finU, degU⟩ := height k lt
      have le := anti k.le_succ
      have join : U k ⊔ (U (k + 1) ⊔ V) = U k ⊔ V := by rw [← sup_assoc, sup_eq_left.2 le]
      have lies : (U k).red (((k - 1 : ℕ) : ℝ) • η) ≤ (U (k + 1) ⊔ V).red (((k - 1 : ℕ) : ℝ) • η) := by
        rcases k with _ | k
        · simp
        · exact (red k).trans (Sub.red_mono le_sup_right _)
      have liouville := FontaineMazurTheory.liouville finU fin' (add_nonneg hδ (smul_nonneg (k - 1).cast_nonneg hη :
        0 ≤ ((k - 1 : ℕ) : ℝ) • η))
      rw [contact_add (apart _), contact_of_red_le lies, size_smul, join] at liouville
      have rank : relVal (U k) (U (k + 1) ⊔ V) = relVal (U k) V - relVal (U (k + 1)) V := by
        simp only [relVal_eq_val_sup_sub, join]; ring
      have pred : (k : ℝ) - 1 ≤ (k - 1 : ℕ) := by rcases k with _ | k <;> simp
      have := mul_le_mul_of_nonneg_right pred (mul_nonneg (size_nonneg hη) (relVal_nonneg (U k) (U (k + 1) ⊔ V)))
      rw [rank] at this liouville
      refine ⟨finU.sup fin, ?_⟩
      rw [sum_eq_sum_Ico_succ_bot lt]
      push_cast at ih
      linarith [contact_le_add_sup hδ le V, IsNeutral.deg_nonpos (finU.inf fin')]
  obtain ⟨fin', h⟩ := key 0 N.zero_le
  rw [← range_eq_Ico, Nat.cast_zero] at h
  linarith [IsNeutral.deg_nonpos fin']

end FontaineMazurTheory.DeRham.Bezout
