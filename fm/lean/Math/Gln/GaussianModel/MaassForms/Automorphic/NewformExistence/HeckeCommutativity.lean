import Gln.GaussianModel.MaassForms.Automorphic.AdelicLift.HeckeOperators

noncomputable section
namespace Maass.Automorphic.Exists
open Lift Finset Function UpperHalfPlane
variable {F : ℂ → ℂ} {N n p d a : ℕ}

def fold (d : ℕ) (F : ℂ → ℂ) (z : ℂ) : ℂ := ∑ b ∈ range d, F ((z + b) / d)

def heckeAll (N n : ℕ) (F : ℂ → ℂ) (z : ℂ) : ℂ := ∑ a ∈ n.divisors, if a.Coprime N then fold (n / a) F (a * z) else 0

theorem periodic_fold (h : Periodic F 1) (d) : Periodic (fold d F) 1 := fun z => by
  obtain rfl | n := eq_or_ne d 0
  · rfl
  have e := (sum_range_succ' (fun b => F ((z + b) / d)) d).symm.trans (sum_range_succ ..)
  rw [add_div z d, div_self (mod_cast n), h] at e
  simpa [fold, add_assoc, add_comm (1 : ℂ)] using e

theorem fold_fold (z : p ≠ 0) (d F w) : fold p (fold d F) w = fold (p * d) F w := by
  have e (f : ℕ → ℂ) : ∑ b ∈ range (p * d), f b = ∑ c ∈ range d, ∑ b ∈ range p, f (p * c + b) := by
    induction d <;> simp [mul_add, sum_range_add, *]
  simp only [fold, e]
  rw [sum_comm]
  congr! 3; push_cast; field_simp; ring

theorem fold_coprime (h : Periodic F 1) (z : p ≠ 0) (c : a.Coprime p) (w) : fold p (F <| a * ·) w = fold p F (a * w) := by
  simpa [fold, ← mul_add, mul_div_assoc] using sum_periodic (F := fun b => F ((a * w + b) / p))
    (fun b => by simp [← add_assoc, add_div _ (p : ℂ), z, h _]) c.isCoprime

theorem fold_dvd (h : Periodic F 1) (z : p ≠ 0) (w) : fold p (F <| (p * a : ℕ) * ·) w = p * F (a * w) :=
  (sum_eq_card_nsmul fun b _ => .trans (congrArg F (by push_cast; field_simp)) (h.nat_mul (a * b) (a * w))).trans (by simp)

theorem sum_divisors (q : p.Prime) (f : ℕ → ℂ) : ∑ a ∈ (p * n).divisors, f a = ∑ a ∈ n.divisors with ¬p ∣ a, f a + ∑ a ∈ n.divisors, f (p * a) := by
  rw [← sum_filter_not_add_sum_filter _ (p ∣ ·), ← sum_image (mul_right_injective₀ q.ne_zero).injOn]
  congr 2 <;> ext a
  · simp +contextual [q.ne_zero, fun h => (q.coprime_iff_not_dvd (n := a) |>.2 h).symm.dvd_mul_left (n := n)]
  · obtain ⟨a, rfl⟩ | h := em (p ∣ a)
    · simp [q.ne_zero, Nat.mul_dvd_mul_iff_left q.pos]
    · simpa [h] using fun b _ _ e => h (Dvd.intro b e)

theorem heckeAll_prime (q : p.Prime) (z) : heckeAll N p F z = fold p F z + if p.Coprime N then F (p * z) else 0 := by
  simp [heckeAll, q.sum_divisors, q.pos, fold, add_comm]

theorem heckeAll_smul (c : ℂ) : heckeAll N n (c • F) = c • heckeAll N n F := by ext; simp [heckeAll, fold, mul_sum]

theorem heckeAll_add (F') : heckeAll N n (F + F') = heckeAll N n F + heckeAll N n F' := by ext; simp [heckeAll, fold, ← sum_filter, sum_add_distrib]

theorem heckeAll_mul (h : Periodic F 1) (q : p.Prime) (n) :
    heckeAll N p (heckeAll N n F) = heckeAll N (p * n) F + (if p.Coprime N ∧ p ∣ n then p else 0 : ℂ) • heckeAll N (n / p) F := funext fun z => by
  let t (a : ℕ) := if a.Coprime N then fold p (fold (n / a) F <| a * ·) z else 0
  have a : fold p (heckeAll N n F) z = ∑ a ∈ n.divisors, t a := by rw [fold]; simp only [heckeAll]; rw [sum_comm]; simp [t, fold]
  have b : heckeAll N (p * n) F z = ∑ a ∈ n.divisors with ¬p ∣ a, t a + if p.Coprime N then heckeAll N n F (p * z) else 0 := by
    rw [heckeAll, sum_divisors q]
    congr! 2 with a m
    · rw [mem_filter, Nat.mem_divisors] at m
      simp only [t, fold_coprime (periodic_fold h _) q.ne_zero (q.coprime_iff_not_dvd.2 m.2).symm, fold_fold q.ne_zero, Nat.mul_div_assoc _ m.1.1]
    · simp [Nat.coprime_mul_iff_left, ite_and, Nat.mul_div_mul_left _ _ q.pos, heckeAll, mul_assoc, mul_left_comm]
  have c : ∑ a ∈ n.divisors with p ∣ a, t a = if p.Coprime N ∧ p ∣ n then p * heckeAll N (n / p) F z else 0 := by
    obtain ⟨n, rfl⟩ | k := em (p ∣ n)
    · rw [sum_filter, sum_divisors q, sum_eq_zero (by simp +contextual)]
      simp only [t, fold_dvd (periodic_fold h _) q.ne_zero]
      simp [Nat.coprime_mul_iff_left, ite_and, Nat.mul_div_mul_left _ _ q.pos, heckeAll, mul_sum, q.pos]
    · rw [filter_false_of_mem fun a m d => k (d.trans (Nat.dvd_of_mem_divisors m))]; simp [k]
  rw [heckeAll_prime q, a, ← sum_filter_not_add_sum_filter _ (p ∣ ·), c, add_right_comm, ← b]
  split_ifs <;> simp

theorem heckeAll_comm (h : Periodic F 1) {q} (a : p.Prime) (b : q.Prime) : heckeAll N p (heckeAll N q F) = heckeAll N q (heckeAll N p F) := by
  obtain rfl | n := eq_or_ne p q
  · rfl
  simp [heckeAll_mul h, a, b, Nat.prime_dvd_prime_iff_eq, n, n.symm, mul_comm]

theorem heckeAll_eigen (h : Periodic F 1) (e : ∀ p, p.Prime → ∃ c : ℂ, heckeAll N p F = c • F) (n) : ∃ c : ℂ, heckeAll N n F = c • F := by
  induction n using Nat.strong_induction_on with | _ n i
  obtain rfl | u := eq_or_ne n 1
  · exact ⟨1, by ext; simp [heckeAll, fold]⟩
  obtain ⟨p, q, n, rfl⟩ := Nat.exists_prime_and_dvd u
  obtain rfl | z := n.eq_zero_or_pos
  · exact ⟨0, by ext; simp [heckeAll]⟩
  obtain ⟨a, e⟩ := e p q
  obtain ⟨b, j⟩ := i n (lt_mul_left z q.one_lt)
  obtain ⟨c, k⟩ := i (n / p) ((n.div_le_self p).trans_lt (lt_mul_left z q.one_lt))
  exact ⟨_, by rw [eq_sub_of_add_eq (heckeAll_mul h q n).symm, j, k, heckeAll_smul, e, smul_smul, smul_smul, ← sub_smul]⟩

def padded : (ℍ → ℝ) →ₗ[ℝ] ℂ → ℂ where
  toFun f z := if 0 < z.im then f (ofComplex z) else 0
  map_add' f g := by ext z; by_cases h : 0 < z.im <;> simp [h]
  map_smul' c f := by ext; simp

theorem padded_apply (f z) : padded f z = if 0 < z.im then (f (ofComplex z) : ℂ) else 0 := rfl

theorem padded_coe (f) (z : ℍ) : padded f z = f z := by simp [padded_apply, z.im_pos]

theorem padded_injective : Injective padded := fun f g e => funext fun z => by simpa [padded_coe] using congrFun e z

theorem periodic_padded {f} (h : Invariant N f) : Periodic (padded f) 1 := fun z => by
  by_cases p : 0 < z.im
  · simpa [← padded_coe, add_comm] using congrArg Complex.ofReal (h.shift ⟨z, p⟩)
  · simp [padded_apply, p]

theorem hecke_padded (f) (z : ℍ) : Statement.hecke N n (fun z => (f z : ℝ)) z = heckeAll N n (padded f) z / √n := by
  rw [heckeAll, ← Nat.sum_div_divisors, Statement.hecke, sum_filter]
  congr! 3 with d m
  have p := Nat.pos_of_mem_divisors m
  have q := Nat.div_pos (Nat.divisor_le m) p
  rw [Nat.mem_divisors] at m
  rw [Nat.div_div_self m.1 m.2, ← Nat.cast_div_charZero m.1]
  exact sum_congr rfl fun b _ => (ite_eq_left (by simp; positivity)).symm

end Maass.Automorphic.Exists
