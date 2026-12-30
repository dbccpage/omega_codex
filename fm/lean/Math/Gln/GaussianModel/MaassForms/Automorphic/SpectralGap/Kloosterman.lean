import Mathlib

noncomputable section
namespace Maass.Automorphic.Gap
open Finset

theorem card_divisors_pow_le : ∃ C : ℕ, ∀ n : ℕ, #n.divisors ^ 4 ≤ C * n := by
  refine ⟨256 ^ 16, fun n => ?_⟩
  obtain rfl | h := eq_or_ne n 0
  · simp
  have k {p : ℕ} (h : 2 ≤ p) (a : ℕ) : (a + 1) ^ 4 ≤ (if p < 16 then 256 else 1) * p ^ a := by
    split_ifs with l
    · calc (a + 1) ^ 4 ≤ (4 * 2 ^ (a / 4)) ^ 4 := by have := Nat.lt_two_pow_self (n := a / 4); gcongr; omega
        _ = 256 * 2 ^ (a / 4 * 4) := by ring
        _ ≤ _ := by gcongr <;> omega
    · calc (a + 1) ^ 4 ≤ (2 ^ a) ^ 4 := by gcongr; exact Nat.lt_two_pow_self
        _ ≤ _ := by rw [pow_right_comm, one_mul]; gcongr; omega
  rw [Nat.card_divisors h, ← prod_pow]
  refine (prod_le_prod fun p m => k (Nat.prime_of_mem_primeFactors m).two_le _).trans ?_
  rw [prod_mul_distrib, ← prod_filter, prod_const]
  refine Nat.mul_le_mul (Nat.pow_le_pow_right (by simp) ?_) (Nat.prod_factorization_pow_eq_self h).le
  exact (card_le_card (t := range 16) fun _ m => mem_range.2 (mem_filter.1 m).2).trans (by simp)

variable {q : ℕ} [NeZero q]

def killed (u : ZMod q) : ℕ := #{w | u * w = 0}

theorem card_le_killed {ι : Type} {s : Finset ι} (f : ι → ZMod q) {u t} (i : Set.InjOn f s) (h : ∀ x ∈ s, u * f x = t) :
    #s ≤ killed u := by
  obtain rfl | ⟨y, m⟩ := s.eq_empty_or_nonempty
  · simp
  exact card_le_card_of_injOn (f · - f y) (fun x k => by simp [mul_sub, h x k, h y m]) fun a b c d e => i b d (by simpa using e)

theorem killed_mul (u v : ZMod q) : killed (u * v) ≤ killed v * killed u :=
  card_le_mul_card_image_of_maps_to (f := (v * ·)) (by simp [mul_assoc]) _ fun t _ =>
    card_le_killed id (t := t) (by simp) (by simp)

theorem killed_nat {n : ℕ} (h : n ≠ 0) : killed (n : ZMod q) ≤ n := by
  simpa [killed] using IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod q) h.bot_lt

theorem killed_int {n : ℤ} (h : n ≠ 0) : killed (n : ZMod q) ≤ n.natAbs := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg <;> simpa [killed] using killed_nat (q := q) (n := k) (by simpa using h)

theorem sum_killed : ∑ u : ZMod q, killed u ≤ #q.divisors * q := calc
  _ = #{p : ZMod q × ZMod q | p.1 * p.2 = 0} := by simp only [killed, card_filter, Fintype.sum_prod_type]
  _ ≤ #(q.divisors.biUnion fun e => ({u | (q / e : ℕ) * u = 0} : Finset (ZMod q)) ×ˢ ({w | e * w = 0} : Finset (ZMod q))) := by
    refine card_le_card fun (u, w) h => ?_
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective u
    have d : addOrderOf w ∣ q := addOrderOf_dvd_of_nsmul_eq_zero (by simp)
    obtain ⟨k, rfl⟩ : addOrderOf w ∣ n := addOrderOf_dvd_of_nsmul_eq_zero (by simpa using h)
    simp only [mem_biUnion, mem_product, mem_filter_univ]
    refine ⟨_, Nat.mem_divisors.2 ⟨d, NeZero.ne _⟩, ?_, by rw [← nsmul_eq_mul, addOrderOf_nsmul_eq_zero]⟩
    rw [← Nat.cast_mul, ← mul_assoc, Nat.div_mul_cancel d]; simp
  _ ≤ _ := card_biUnion_le_card_mul _ _ _ fun e m => by
    have k := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors m)
    have z := mul_ne_zero_iff.1 (k.trans_ne (NeZero.ne _))
    rw [card_product]; exact (Nat.mul_le_mul (killed_nat z.1) (killed_nat z.2)).trans k.le

theorem card_quadruples {s : Finset (((ZMod q)ˣ × (ZMod q)ˣ) × (ZMod q)ˣ × (ZMod q)ˣ)}
    (h : ∀ a b c d, ((a, b), c, d) ∈ s → a.1 + b = c + d ∧ a⁻¹.1 + b⁻¹.1 = c⁻¹.1 + d⁻¹.1) : #s ≤ 2 * (#q.divisors * q) ^ 2 := calc
  _ ≤ ∑ p : ZMod q × ZMod q, killed (p.2 * p.1 * (2 : ℕ) : ZMod q) := by
    rw [card_eq_sum_card_fiberwise (f := fun x => (x.1.1.1 - x.2.1.1, x.1.2.1 - x.2.1.1)) (t := univ) (by simp)]
    refine sum_le_sum fun (u, v) _ => card_le_killed (·.2.1.1) (t := -(u * v * (u + v))) ?_ ?_
    · rintro ⟨⟨a, b⟩, c, d⟩ m ⟨⟨a', b'⟩, c', d'⟩ m' (e : c.1 = c'.1)
      simp only [mem_coe, mem_filter, Prod.mk.injEq, Units.ext_iff] at m m' ⊢
      have := (h _ _ _ _ m.1).1; have := (h _ _ _ _ m'.1).1
      clear h; grind
    · rintro ⟨⟨a, b⟩, c, d⟩ m
      simp only [mem_filter, Prod.mk.injEq] at m
      obtain ⟨m, rfl, rfl⟩ := m
      obtain ⟨e, f⟩ := h _ _ _ _ m
      have k : (a.1 + b) * c * d = (c + d) * a * b := by
        linear_combination a * b * c * d * f - b.1 * c * d * a.mul_inv - a.1 * c * d * b.mul_inv + a.1 * b * d * c.mul_inv +
          a.1 * b * c * d.mul_inv
      push_cast; linear_combination -k - (c.1 * (a + b) - a * b) * e
  _ ≤ ∑ p : ZMod q × ZMod q, 2 * (killed p.1 * killed p.2) :=
    sum_le_sum fun _ _ => (killed_mul _ _).trans (Nat.mul_le_mul (killed_nat two_ne_zero) (killed_mul _ _))
  _ ≤ _ := by grw [← sum_killed]; rw [← mul_sum, sq, sum_mul_sum, Fintype.sum_prod_type]

local notation "ψ" => ZMod.stdAddChar

theorem parseval {ι : Type} (s : Finset ι) (a b : ι → ZMod q) : ∑ p : ZMod q × ZMod q, ‖∑ i ∈ s, ψ (p.1 * a i + p.2 * b i)‖ ^ 2 =
    #{x ∈ s ×ˢ s | a x.1 = a x.2 ∧ b x.1 = b x.2} * q ^ 2 := by
  apply Complex.ofReal_injective
  rw [card_filter]; push_cast
  simp only [← Complex.mul_conj', map_sum, sum_mul_sum, ← sum_product' s s]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun (i, j) _ => ?_
  trans (∑ m, ψ (m * (a i - a j))) * ∑ n, ψ (n * (b i - b j))
  · simp only [sum_mul_sum, Fintype.sum_prod_type, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr! 3; ring
  · simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), sub_eq_zero]
    split_ifs <;> simp_all [sq]

def kloostermanSum (s : Finset (ZMod q)ˣ) (m n : ZMod q) : ℂ := ∑ x ∈ s, ψ (m * x.1 + n * x⁻¹.1)

theorem fourth_moment (s : Finset (ZMod q)ˣ) :
    ∑ p : ZMod q × ZMod q, ‖kloostermanSum s p.1 p.2‖ ^ 4 ≤ (2 * (#q.divisors * q) ^ 2 : ℕ) * q ^ 2 := by
  have k m n : ‖kloostermanSum s m n‖ ^ 4 = ‖∑ x ∈ s ×ˢ s, ψ (m * (x.1.1 + x.2.1) + n * (x.1⁻¹.1 + x.2⁻¹.1))‖ ^ 2 := by
    rw [pow_mul _ 2 2, ← norm_pow, sq (kloostermanSum ..), kloostermanSum, sum_mul_sum, sum_product]
    congr! 4; rw [← AddChar.map_add_eq_mul]; congr 1; ring
  simp only [k]; rw [parseval]
  gcongr; exact card_quadruples fun _ _ _ _ m => (mem_filter.1 m).2

theorem kloostermanSum_pow_le {s : Finset (ZMod q)ˣ} (h : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x / y * z ∈ s) (m n) :
    ‖kloostermanSum s m n‖ ^ 5 ≤ killed n * (2 * #q.divisors ^ 2 * q ^ 4) := by
  obtain rfl | ⟨y, k⟩ := s.eq_empty_or_nonempty
  · simp [kloostermanSum]; positivity
  let f (x : (ZMod q)ˣ) := (m * (x / y).1, n * (y / x).1)
  have a : ‖kloostermanSum s m n‖ ≤ #s := (norm_sum_le _ _).trans (by simp)
  have b : #s ≤ killed n * #(s.image f) := card_le_mul_card_image _ _ fun p _ =>
    card_le_killed (fun x => (y / x).1) (t := p.2) (Units.val_injective.comp div_right_injective).injOn fun x m =>
      congrArg Prod.snd (mem_filter.1 m).2
  have c : ∀ p ∈ s.image f, ‖kloostermanSum s m n‖ ^ 4 = ‖kloostermanSum s p.1 p.2‖ ^ 4 := forall_mem_image.2 fun x l => by
    congr 2
    refine sum_equiv (.mulLeft (y / x)) (fun z => ⟨h y k x l z, fun e => by simpa [← mul_assoc] using h x l y k _ e⟩) fun z _ => ?_
    simp only [f, mul_assoc, ← Units.val_mul]; congr 4 <;> simp [← mul_assoc, mul_right_comm _ z⁻¹]
  have d := (sum_le_univ_sum_of_nonneg (s := s.image f) fun _ => by positivity).trans (fourth_moment s)
  rw [← sum_congr rfl c, sum_const, nsmul_eq_mul] at d
  rw [pow_succ']; nth_grw 1 [a]; grw [b, Nat.cast_mul, mul_assoc, d]
  apply le_of_eq; push_cast; ring

theorem kloostermanSum_le (M : ℕ) [NeZero M] {k : ℤ} (h : k ≠ 0) : ∃ C ≥ 0, ∀ (q : ℕ) [NeZero q] (π : ZMod q →+* ZMod M) (A : Finset (ZMod M)) m,
    ‖kloostermanSum {x : (ZMod q)ˣ | π x ∈ A} m k‖ ≤ C * (q : ℝ) ^ (9 / 10 : ℝ) := by
  obtain ⟨C, b⟩ := card_divisors_pow_le
  refine ⟨M * (4 * k.natAbs ^ 2 * C : ℕ), by positivity, fun q _ π A m => ?_⟩
  have c a : ‖kloostermanSum {x : (ZMod q)ˣ | π x = a} m k‖ ≤ (4 * k.natAbs ^ 2 * C : ℕ) * (q : ℝ) ^ (9 / 10 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 5 * 2) (by simp) (by positivity) ?_
    grw [pow_mul, kloostermanSum_pow_le, killed_int h]
    · rw [mul_pow _ _ (5 * 2), ← Real.rpow_mul_natCast q.cast_nonneg, show (9 / 10 * (5 * 2 : ℕ) : ℝ) = (9 : ℕ) by norm_num]
      norm_cast
      calc _ = 4 * k.natAbs ^ 2 * q ^ 8 * #q.divisors ^ 4 := by ring
        _ ≤ 4 * k.natAbs ^ 2 * C * q ^ 9 := by grw [b]; apply le_of_eq; ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_self_pow (by simp) _)
    · simp only [mem_filter_univ]
      intro x e y f z g
      rw [Units.val_mul, map_mul, g.trans f.symm, ← map_mul, ← Units.val_mul, div_mul_cancel, e]
  rw [kloostermanSum, ← sum_fiberwise_eq_sum_filter]
  refine (norm_sum_le_of_le _ fun a _ => c a).trans ?_
  grw [sum_const, nsmul_eq_mul, A.card_le_univ, ZMod.card, ← mul_assoc]

end Maass.Automorphic.Gap
