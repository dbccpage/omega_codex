import Gln.GaussianModel.QuaternionForms.Threefold.Curve.HilbertSpace

noncomputable section
namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff Quaternion RightActions
namespace Grad
variable {ι X : Type} [MeasurableSpace X]

structure Semidef (p : ι → ι → ℍ) : Prop where
  star_eq (i j) : star (p i j) = p j i
  nonneg {n} (t : Fin n → ι) (c : Fin n → ℍ) : 0 ≤ (∑ a, ∑ b, star (c a) * p (t a) (t b) * c b).re

def row (p : ι → ι → ℍ) (i j : ι) : ℍ := √(p i i).re⁻¹ • p i j

namespace Semidef
variable {p : ι → ι → ℍ} (s : Semidef p)
include s

theorem diag (i) : 0 ≤ (p i i).re := by simpa using s.nonneg ![i] 1

theorem cauchy (i) {n} (t : Fin n → ι) (c : Fin n → ℍ) :
    ‖∑ b, p i (t b) * c b‖ ^ 2 ≤ (p i i).re * (∑ a, ∑ b, star (c a) * p (t a) (t b) * c b).re := by
  have q := mul_nonneg (s.diag i) (s.nonneg t c)
  have h (w) := s.nonneg (Fin.cons i t) (Fin.cons w c)
  have e : ∑ a, star (c a) * p (t a) i = star (∑ b, p i (t b) * c b) := by simp [s.star_eq]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib, ← Finset.sum_mul, e, mul_assoc _ (p i (t _)),
    ← Finset.mul_sum] at h
  generalize ∑ b, p i (t b) * c b = z at *
  generalize ∑ a, ∑ b, star (c a) * p (t a) (t b) * c b = Q at *
  have := discrim_le_zero (a := (p i i).re * ‖z‖ ^ 2) (b := 2 * ‖z‖ ^ 2) (c := Q.re) fun r => (h (r • z)).trans_eq <| by
    simp [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    ring
  rw [discrim] at this
  nlinarith

theorem star_row_mul (n i j) : star (row p n i) * row p n j = (p n n).re⁻¹ • (p i n * p n j) := by
  simp only [row, Quaternion.star_smul, s.star_eq, smul_mul_smul, Real.mul_self_sqrt (inv_nonneg.2 (s.diag n))]

theorem star_row_self (n j) : star (row p n n) * row p n j = p n j := by
  by_cases h : (p n n).re = 0
  · simp [row, show p n j = 0 by simpa [h] using s.cauchy n ![j] 1]
  · rw [s.star_row_mul, Quaternion.star_eq_self.1 (s.star_eq n n), Quaternion.coe_mul_eq_smul, Quaternion.re_coe, inv_smul_smul₀ h]

theorem step (n) : Semidef fun i j => p i j - star (row p n i) * row p n j where
  star_eq i j := by simp [s.star_eq]
  nonneg t c := by
    have : ∑ a, ∑ b, star (c a) * (star (row p n (t a)) * row p n (t b)) * c b =
        (p n n).re⁻¹ • (star (∑ b, p n (t b) * c b) * ∑ b, p n (t b) * c b) := by
      simp only [s.star_row_mul, star_sum, Finset.sum_mul_sum]
      simp [Finset.smul_sum, s.star_eq, mul_assoc]
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, this, Quaternion.star_mul_self, Quaternion.smul_coe, Quaternion.re_sub, Quaternion.re_coe,
      Quaternion.normSq_eq_norm_mul_self, ← sq, sub_nonneg]
    exact inv_mul_le_of_le_mul₀ (s.diag n) (s.nonneg t c) (s.cauchy n t c)

end Semidef

def schur (p : ℕ → ℕ → ℍ) : ℕ → ℕ → ℕ → ℍ
  | 0 => p
  | n + 1 => fun i j => schur p n i j - star (row (schur p n) n i) * row (schur p n) n j

def vectors (p : ℕ → ℕ → ℍ) (i : ℕ) : Vec := ∑ n ∈ .range (i + 1), single n (row (schur p n) n i)

theorem Semidef.herm_vectors {p : ℕ → ℕ → ℍ} (s : Semidef p) (i j) : herm (vectors p i) (vectors p j) = p i j := by
  have S (n) : Semidef (schur p n) := n.rec s fun n h => h.step n
  have R {n i} (h : schur p n i n = 0) : row (schur p n) n i = 0 := by simp [row, ← (S n).star_eq i n, h]
  have Z (n) : ∀ i < n, ∀ j, schur p n i j = 0 := by
    induction n with
    | zero => simp
    | succ n h =>
      intro i l j
      obtain l | rfl := Nat.lt_succ_iff_lt_or_eq.1 l
      · simp [schur, h i l, R (h i l n)]
      · simp [schur, (S i).star_row_self]
  have T (n) : schur p n i j = p i j - ∑ m ∈ .range n, star (row (schur p m) m i) * row (schur p m) m j := by
    induction n with
    | zero => simp [schur]
    | succ n h => simp only [schur, h, Finset.sum_range_succ, sub_sub]
  rw [sub_eq_zero.1 ((T _).symm.trans (Z _ i i.lt_succ_self j)), vectors, sum_herm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [vectors, herm_sum]
  simp only [herm_single, coord_single, ← Finset.mul_sum, Finset.sum_pi_single]
  exact congrArg _ (ite_eq_left_iff.2 fun h => (R (Z n j (by simpa using h) n)).symm)

theorem exists_vectors [Countable ι] {p : X → ι → ι → ℍ} (m : ∀ i j, StronglyMeasurable (p · i j)) :
    ∃ v : ι → X → Vec, (∀ i, Measurable (v i)) ∧ ∀ x, Semidef (p x) → ∀ i j, herm (v i x) (v j x) = p x i j := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, by simp⟩
  obtain ⟨e, h⟩ := exists_surjective_nat ι
  choose r h using h
  let q (x i j) := p x (e i) (e j)
  have R {q : X → ℕ → ℕ → ℍ} (m : ∀ i j, StronglyMeasurable (q · i j)) (i j) : StronglyMeasurable fun x => row (q x) i j :=
    (Quaternion.continuous_re.comp_stronglyMeasurable (m i i)).measurable.inv.sqrt.stronglyMeasurable.smul (m i j)
  have S (n) : ∀ i j, StronglyMeasurable fun x => schur (q x) n i j := by
    induction n with
    | zero => exact fun _ _ => m _ _
    | succ n h =>
      simp only [schur]
      exact fun i j => (h i j).fun_sub ((continuous_star.comp_stronglyMeasurable (R h n i)).fun_mul (R h n j))
  refine ⟨fun i x => vectors (q x) (r i), fun i => ?_, fun x s i j => ?_⟩
  · unfold vectors
    exact Finset.measurable_sum _ fun n _ => ((single n).continuous.comp_stronglyMeasurable (R (S n) n (r i))).measurable
  · rw [Semidef.herm_vectors (p := q x) ⟨fun _ _ => s.star_eq _ _, fun t => s.nonneg (e ∘ t)⟩]
    simp only [q, h]

end Grad
end QuaternionForms.Walls
