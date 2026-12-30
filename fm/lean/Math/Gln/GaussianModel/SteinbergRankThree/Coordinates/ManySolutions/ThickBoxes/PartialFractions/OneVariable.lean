import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.PartialFractions.ConvergentSeries
import Mathlib.RingTheory.PowerSeries.Inverse

noncomputable section

namespace SteinbergRankThree.Coordinates.Many.Thick.Fractions
open Filter Maass Maass.Adic Polynomial Finset
open Fintype (card)

variable {E P A : Type} [NormedField E] [Fintype P] [DecidableEq P] [CommRing A] [Algebra E A] (x : P → E) (ρ : E) {n : ℕ}

def others (p : P) : E[X] := ∏ q ∈ univ.erase p, (X - C (x q))

def numerator (u : P × Fin n) : E[X] := C ρ ^ (u.2.1 + 1) * (X - C (x u.1)) ^ u.2.rev.1 * others x u.1 ^ n

def clear (n : ℕ) : Matrix (Fin (card P * n)) (P × Fin n) E := .of fun a u => (numerator x ρ u).coeff a

def about (p : P) : PowerSeries E := .X + .C (x p)

def parts (n : ℕ) : Matrix (P × Fin n) (Fin (card P * n)) E := .of fun u a =>
  PowerSeries.coeff u.2.rev (about x u.1 ^ a.1 * (PowerSeries.C ρ⁻¹ ^ (u.2.1 + 1) * (aeval (about x u.1) (others x u.1))⁻¹ ^ n))

theorem natDegree_numerator (u : P × Fin n) : (numerator x ρ u).natDegree < card P * n := by
  have a : (others x u.1).natDegree + 1 = card P := by rw [others, natDegree_finsetProd_X_sub_C_eq_card, card_erase_add_one (mem_univ _), card_univ]
  grw [numerator, natDegree_mul_le, natDegree_mul_le, ← a]
  simp only [natDegree_pow, natDegree_C, natDegree_X_sub_C]
  linarith [u.2.rev.2]

theorem sum_clear (y : A) (u) : ∑ a, clear x ρ n a u • y ^ a.1 = aeval y (numerator x ρ u) := by
  rw [aeval_eq_sum_range' (natDegree_numerator x ρ u), sum_range]; rfl

theorem aeval_numerator {y φ : A} (u : P × Fin n) (h : (y - algebraMap E A (x u.1)) * φ = algebraMap E A ρ) :
    aeval y (numerator x ρ u) = (∏ p, (y - algebraMap E A (x p))) ^ n * φ ^ (u.2.1 + 1) := by
  have e (z : A) : z ^ n = z ^ (u.2.1 + 1) * z ^ u.2.rev.1 := by rw [← pow_add, Fin.val_rev, Nat.add_sub_cancel' u.2.2]
  rw [← mul_prod_erase _ _ (mem_univ u.1), mul_pow, e (y - _)]
  simp only [numerator, others, map_mul, map_pow, map_prod, map_sub, aeval_C, aeval_X, ← h, mul_pow]; ring

omit [Fintype P] [DecidableEq P] in
theorem aeval_about (p) : aeval (about x p) (X - C (x p)) = .X := by simp [about]

variable {x ρ} (inj : x.Injective)
include inj

theorem mul_inv_others (p) : aeval (about x p) (others x p) * (aeval (about x p) (others x p))⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp +contextual [others, about, prod_eq_zero_iff, sub_eq_zero, inj.eq_iff])

theorem parts_mul_clear (z : ρ ≠ 0) : parts x ρ n * clear x ρ n = 1 := by
  ext ⟨p, k⟩ ⟨q, l⟩
  have : (parts x ρ n * clear x ρ n) (p, k) (q, l) = PowerSeries.coeff k.rev
      (aeval (about x p) (numerator x ρ (q, l)) * (PowerSeries.C ρ⁻¹ ^ (k.1 + 1) * (aeval (about x p) (others x p))⁻¹ ^ n)) := by
    rw [← sum_clear, sum_mul, map_sum, Matrix.mul_apply]
    exact sum_congr rfl fun a _ => by rw [smul_mul_assoc, map_smul]; exact mul_comm ..
  rw [this, numerator, aeval_mul, aeval_mul, map_pow, map_pow, map_pow]
  obtain rfl | ne := eq_or_ne p q
  · rw [mul_mul_mul_comm, ← mul_pow, mul_inv_others inj, one_pow, mul_one, aeval_about, aeval_C, ← PowerSeries.C_eq_algebraMap, ← map_pow, ← map_pow,
      PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul_X_pow]
    simp only [Fin.val_inj, Fin.rev_inj]
    split_ifs with e <;> simp [Matrix.one_apply, e, z]
  · have : PowerSeries.X ∣ aeval (about x p) (others x q) := aeval_about x p ▸ map_dvd _ (dvd_prod_of_mem (fun q => X - C (x q)) (by simpa))
    rw [PowerSeries.X_pow_dvd_iff.1 (((pow_dvd_pow_of_dvd this n).mul_left _).mul_right _) _ k.rev.2]; simp [ne]

variable [IsUltrametricDist E] {σ : Scale} {n : σ → ℕ} {l : ℕ} (le : ∀ i, n i ≤ l * σ.N i)

omit inj in
theorem Converges.aeval {y : PowerSeries E} (h : Converges y) (f : E[X]) : Converges (aeval y f) := by
  rw [aeval_def, eval₂_eq_sum]
  exact (convergent E Unit).sum_mem fun _ _ => (converges_C _).mul ((convergent E Unit).pow_mem h _)

include le

omit inj in
theorem bounded_clear : Bounded fun i => clear x ρ (n i) := by
  have c (f : E[X]) : Converges (f : PowerSeries E) := by
    rw [← eval₂_C_X_eq_coe]; exact (converges_X ()).aeval f
  have m : Mild fun i (u : P × Fin (n i)) => (numerator x ρ u : PowerSeries E) := by
    simp only [numerator, Polynomial.coe_mul, Polynomial.coe_pow]
    refine .mul (.mul ?_ ?_) ?_
    · exact .pow (fun _ : Unit => c (C ρ)) (fun _ _ => ()) _ fun i u => Nat.succ_le_of_lt (u.2.2.trans_le (le i))
    · exact .pow (fun p => c (X - C (x p))) (fun _ => Prod.fst) _ fun i u => u.2.rev.2.le.trans (le i)
    · exact .pow (fun p => c (others x p)) (fun _ => Prod.fst) _ fun i _ => le i
  refine (m.bounded (l := card P * l) (fun i (a : Fin (card P * n i)) => .single () a) fun i a => ?_).congr (.of_forall fun i => ?_)
  · grw [Finsupp.degree_single, a.2.le, le, mul_assoc]
  · ext a u; exact coeff_coe ..

theorem bounded_parts : Bounded fun i => parts x ρ (n i) := by
  have c (p) : Converges (about x p) := (converges_X ()).add (converges_C _)
  have d (p) := ((c p).aeval (others x p)).of_mul_eq one_ne_zero (mul_inv_others inj p)
  have m := (Mild.pow (σ := σ) (α := fun i => (P × Fin (n i)) × Fin (card P * n i)) (l := card P * l) c (fun _ u => u.1.1) (fun _ u => u.2)
    fun i u => by grw [u.2.2.le, le, mul_assoc]).mul ((Mild.pow (fun _ : Unit => converges_C ρ⁻¹) (fun _ _ => ()) _
      fun i u => Nat.succ_le_of_lt (u.1.2.2.trans_le (le i))).mul (.pow d (fun _ u => u.1.1) _ fun i _ => le i))
  obtain ⟨C, h⟩ := m.bounded (l := l) (fun i (a : Fin (n i)) => .single () a) fun i a => by grw [Finsupp.degree_single, a.2.le, le]
  exact ⟨C, h.mono fun i h u a => h u.2.rev (u, a)⟩

end SteinbergRankThree.Coordinates.Many.Thick.Fractions
