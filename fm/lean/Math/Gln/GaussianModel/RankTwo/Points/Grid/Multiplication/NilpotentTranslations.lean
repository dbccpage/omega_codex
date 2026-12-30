import Gln.GaussianModel.RankTwo.Points.Grid.ExplicitRing

namespace RankTwoForms.Points.Grid

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {F : Subalgebra R A} {p l m e : ℕ} {t t' u u' x x' : A}

theorem add_pow_add_eq_zero (h : u ^ l = 0) (k : x ^ m = 0) : (u + x) ^ (l + m) = 0 :=
  (Commute.all ..).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero h k (by omega)

theorem sub_pow_add_eq_zero (h : u ^ l = 0) (k : x ^ m = 0) : (u - x) ^ (l + m) = 0 :=
  sub_eq_add_neg u x ▸ add_pow_add_eq_zero h (by rw [neg_pow, k, mul_zero])

theorem mul_pow_shift_mem (h : ∀ a ≤ l, t * u ^ a ∈ F) (k : u' - u ∈ F) : t * u' ^ l ∈ F := by
  rw [← add_sub_cancel u u', add_pow, Finset.mul_sum]; simp only [← mul_assoc]
  exact sum_mem fun a m => mul_mem (mul_mem (h a (by grind)) (pow_mem k _)) (natCast_mem ..)

theorem exists_pow_shift (prime : p.Prime) (level : ∃ k, l = p ^ k) (h : ∀ a ≤ l, t * u ^ a ∈ F) (k : u' - u ∈ F) :
    ∃ f, t * f ∈ F ∧ u' ^ l = u ^ l + (u' - u) ^ l + p * f := by
  obtain ⟨n, rfl⟩ := level
  refine ⟨_, ?_, by simpa only [add_sub_cancel] using add_pow_prime_pow_eq' prime u (u' - u) n⟩
  simp only [Finset.mul_sum, ← mul_assoc]
  exact sum_mem fun a m => mul_mem (mul_mem (h a (by grind)) (pow_mem k _)) (natCast_mem ..)

variable [Module.Finite R A]

theorem pow_mul_inv_pow_mem {z f q : A} (nil : z ^ e = 0) (h : p * z ∈ F) (k : f ∈ F) (inv : (f + z) * q = 1) (i : ℕ) : p ^ e * q ^ i ∈ F := by
  have : q ^ i ∈ Algebra.adjoin F {z} := pow_mem (mem_of_mul_eq_one (S := (Algebra.adjoin F {z}).restrictScalars R)
    (add_mem (Subalgebra.algebraMap_mem (Algebra.adjoin F {z}) ⟨f, k⟩) (Algebra.self_mem_adjoin_singleton F z)) inv) i
  obtain ⟨g, eq⟩ := Algebra.adjoin_mem_exists_aeval F z this
  rw [← eq, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  refine sum_mem fun j _ => ?_
  rw [mul_smul_comm]; refine mul_mem (g.coeff j).2 ?_
  obtain l | l := le_total e j
  · simp [pow_eq_zero_of_le l nil]
  · rw [← pow_sub_mul_pow _ l, mul_assoc, ← mul_pow]; exact mul_mem (pow_mem (natCast_mem ..) _) (pow_mem h _)

theorem shift_mem (prime : p.Prime) (hl : ∃ k, l = p ^ k) (hm : ∃ k, m = p ^ k) (ht : t * (u ^ l - x ^ m) = p) (ht' : t' * (u' ^ l - x' ^ m) = p)
    (unit : IsUnit (u ^ l - x ^ m)) (unit' : IsUnit (u' ^ l - x' ^ m)) (le : functions R l m t u x ≤ F) (hu : u' - u ∈ F) (hx : x' - x ∈ F)
    (nu : (u' - u) ^ (l * (2 * e)) = 0) (nx : (x' - x) ^ (m * (2 * e)) = 0) {g} (h : g ∈ ring R l m e t' u' x') : p ^ (4 * e) * t ^ e * g ∈ F := by
  have mem (i a b) (h : a ≤ l * i) (k : b ≤ m * i) : t ^ i * u ^ a * x ^ b ∈ F := le (mem_ring (e := 0) i h k)
  obtain ⟨f, mf, ef⟩ := exists_pow_shift (t := t) prime hl (fun a => by simpa using mem 1 a 0) hu
  obtain ⟨f', mf', ef'⟩ := exists_pow_shift (t := t) prime hm (fun b => by simpa using mem 1 0 b) hx
  obtain ⟨v, hv⟩ := unit.exists_right_inv; obtain ⟨v', hv'⟩ := unit'.exists_right_inv
  rw [pow_mul] at nu nx
  have et : p * v = t := by linear_combination t * hv - v * ht
  have key := pow_mul_inv_pow_mem (F := F) (p := p) (e := 4 * e) (z := v * ((u' - u) ^ l - (x' - x) ^ m)) (q := (u ^ l - x ^ m) * v')
    (by rw [mul_pow, pow_eq_zero_of_le (by omega) (sub_pow_add_eq_zero nu nx), mul_zero])
    (by rw [← mul_assoc, et]; exact mul_mem (by simpa using mem 1 0 0) (sub_mem (pow_mem hu _) (pow_mem hx _)))
    (add_mem F.one_mem (sub_mem mf mf')) (by linear_combination hv' + v' * ((f - f') * ht + ((u' - u) ^ l - (x' - x) ^ m) * hv - ef + ef'))
  refine ring_le (U := F.toSubmodule.comap (.mulLeft R (p ^ (4 * e) * t ^ e))) (fun i a b h k => ?_) h
  have := mul_pow_shift_mem (t := t ^ (i + e) * u' ^ a) (l := b) (fun b l => by
    rw [mul_right_comm]; exact mul_pow_shift_mem (fun a l' => by rw [mul_right_comm]; exact mem _ _ _ (l'.trans h) (l.trans k)) hu) hx
  change _ * _ ∈ F
  convert mul_mem (key i) this using 1
  rw [show t' = t * ((u ^ l - x ^ m) * v') by linear_combination v' * (ht' - ht) - t' * hv', mul_pow t]; ring

end RankTwoForms.Points.Grid
