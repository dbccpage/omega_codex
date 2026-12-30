import Gln.Reciprocity.FontaineMazur.Automorphy.EllipticTwists.Parameters

open Finset

namespace FontaineMazurTheory.Automorphy.EllipticTwists

namespace FiniteField

variable {k : Type} [Field k] [Fintype k]

theorem exists_trace_pow (V : WeierstrassCurve k) (n : ℕ) : ∃ t u : ℤ,
    t = ((√(Fintype.card k) : ℝ) : ℂ) ^ (n + 1) * ((parameters V).map (· ^ (n + 1))).sum ∧ (t : k) = frobeniusTrace V ^ (n + 1) ∧
      t ^ 2 - 4 * Fintype.card k ^ (n + 1) = (frobeniusTrace V ^ 2 - 4 * Fintype.card k) * u ^ 2 := by
  obtain ⟨A, B, sum, prod, e⟩ : ∃ A B : ℂ, A + B = frobeniusTrace V ∧ A * B = Fintype.card k ∧
      ((√(Fintype.card k) : ℝ) : ℂ) ^ (n + 1) * ((parameters V).map (· ^ (n + 1))).sum = A ^ (n + 1) + B ^ (n + 1) := by
    obtain ⟨α, β, e, sum, prod⟩ := exists_parameters V
    refine ⟨(√(Fintype.card k) : ℝ) * α, (√(Fintype.card k) : ℝ) * β, ?_, ?_, by simp [e, mul_pow, mul_add]⟩
    · rw [← mul_add, sum, ← Complex.ofReal_mul, normalisedTrace, Nat.card_eq_fintype_card, mul_div_cancel₀ _ (by simp), Complex.ofReal_intCast]
    · rw [mul_mul_mul_comm, prod, mul_one, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [e]
  clear e
  obtain ⟨u, w, hu, hA, hB⟩ : ∃ u w : ℤ, (u : k) = frobeniusTrace V ^ n ∧ A ^ (n + 1) = u * A + A * B * w ∧ B ^ (n + 1) = u * B + A * B * w := by
    induction n with
    | zero => exact ⟨1, 0, by simp⟩
    | succ n ih =>
      obtain ⟨u, w, hu, hA, hB⟩ := ih
      refine ⟨u * frobeniusTrace V + Fintype.card k * w, -u, by simp [hu, pow_succ], ?_⟩
      push_cast
      rw [← sum, ← prod]
      exact ⟨by linear_combination A * hA, by linear_combination B * hB⟩
  refine ⟨u * frobeniusTrace V + 2 * Fintype.card k * w, u, ?_, by simp [hu, pow_succ], Int.cast_injective (α := ℂ) ?_⟩ <;>
  · push_cast
    simp only [← sum, ← prod, mul_pow, hA, hB]
    ring

variable (odd : (2 : k) ≠ 0)
include odd

omit [Fintype k] in
theorem ringChar_ne_two : ringChar k ≠ 2 := fun h => odd (by simpa [h] using ringChar.Nat.cast_ringChar (R := k))

theorem odd_card : Odd (Fintype.card k : ℤ) :=
  (Int.odd_coe_nat _).2 (Nat.odd_iff.2 (_root_.FiniteField.odd_card_of_char_ne_two (ringChar_ne_two odd)))

omit [Fintype k] in
theorem discriminant_ne_zero {a b c : k} (h : a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c - 27 * c ^ 2 + 18 * a * b * c ≠ 0) :
    (⟨0, a, 0, b, c⟩ : WeierstrassCurve k).Δ ≠ 0 := by
  refine ne_of_eq_of_ne ?_ (mul_ne_zero (pow_ne_zero 4 odd) h)
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem frobeniusTrace_eq [DecidableEq k] (a b c : k) :
    frobeniusTrace ⟨0, a, 0, b, c⟩ = -∑ x, quadraticChar k (x ^ 3 + a * x ^ 2 + b * x + c) := by
  have roots (z : k) : (Nat.card {y // y ^ 2 = z} : ℤ) = quadraticChar k z + 1 := by
    rw [← quadraticChar_card_sqrts (ringChar_ne_two odd), ← Nat.card_eq_card_toFinset]
    rfl
  rw [frobeniusTrace, Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype _), Nat.card_sigma]
  simp only [WeierstrassCurve.Affine.equation_iff, zero_mul, add_zero, Nat.cast_sum, roots, sum_add_distrib]
  simp

theorem exists_odd : ∃ V : WeierstrassCurve k, V.Δ ≠ 0 ∧ Odd (frobeniusTrace V) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : k, ∀ x, x - x ^ 3 ≠ c := by
    by_contra! h
    exact zero_ne_one (α := k) (Finite.injective_iff_surjective.2 h (by simp))
  refine ⟨⟨0, 0, 0, -1, c⟩, discriminant_ne_zero odd fun h => hc (3 * c / 2) ?_, ?_⟩
  · rw [div_pow, div_sub_div _ _ odd (pow_ne_zero _ odd), div_eq_iff (mul_ne_zero odd (pow_ne_zero _ odd))]
    linear_combination 2 * c * h
  have even : Even (∑ x, (quadraticChar k (x ^ 3 + 0 * x ^ 2 + -1 * x + c) - 1)) := even_sum _ fun x _ => by
    obtain e | e := quadraticChar_dichotomy (show x ^ 3 + 0 * x ^ 2 + -1 * x + c ≠ 0 from fun h => hc x (by linear_combination -h)) <;>
      rw [e] <;> decide
  rw [frobeniusTrace_eq odd, odd_neg]
  simpa using even.add_odd (odd_card odd)

theorem exists_twice_odd : ∃ V : WeierstrassCurve k, V.Δ ≠ 0 ∧ (4 : ℤ) ∣ frobeniusTrace V + Fintype.card k - 1 := by
  classical
  obtain ⟨b, hb⟩ := _root_.FiniteField.exists_nonsquare (ringChar_ne_two odd)
  have ne : b ≠ 0 := fun h => hb (by simp [h])
  obtain ⟨c, hc⟩ : ∃ c : k, ∀ x, -(x + b / x) ≠ c := by
    by_contra! h
    have one : b = 1 := Finite.injective_iff_surjective.2 h (by simp [ne, add_comm])
    exact hb (by simp [one])
  refine ⟨⟨0, c, 0, b, 0⟩, discriminant_ne_zero odd fun h => hb ⟨c / 2, ?_⟩, ?_⟩
  · rw [div_mul_div_comm, eq_div_iff (mul_ne_zero odd odd)]
    exact mul_left_cancel₀ (pow_ne_zero 2 ne) (by linear_combination -h)
  have value {x : k} (hx : x ≠ 0) : quadraticChar k (x ^ 3 + c * x ^ 2 + b * x + 0) = quadraticChar k (x + b / x + c) := by
    rw [show x ^ 3 + c * x ^ 2 + b * x + 0 = x ^ 2 * (x + b / x + c) by field_simp; ring, map_mul, quadraticChar_sq_one' hx, one_mul]
  have total : ∑ x ∈ univ.erase 0, (1 - quadraticChar k (x ^ 3 + c * x ^ 2 + b * x + 0) : ZMod 4) = 0 := by
    refine sum_involution (fun x _ => b / x) (fun x hx => ?_) (fun x hx _ e => hb ⟨x, (div_eq_iff (ne_of_mem_erase hx)).1 e⟩)
      (fun x hx => by simpa [ne] using hx) fun x _ => div_div_cancel₀ ne
    rw [value (ne_of_mem_erase hx), value (div_ne_zero ne (ne_of_mem_erase hx)), div_div_cancel₀ ne, add_comm (b / x)]
    obtain e | e := quadraticChar_dichotomy (show x + b / x + c ≠ 0 from fun h => hc x (by linear_combination -h)) <;> rw [e] <;> decide
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 (Eq.trans ?_ total)
  rw [frobeniusTrace_eq odd, sum_erase_eq_sub (mem_univ _)]
  simp [neg_add_eq_sub]

theorem exists_ordinary : ∃ V : WeierstrassCurve k, V.Δ ≠ 0 ∧ (frobeniusTrace V : k) ≠ 0 := by
  classical
  by_contra! all
  have zero := quadraticChar_sum_zero (ringChar_ne_two odd)
  have singular (r : k) : ∑ x, quadraticChar k ((x - r) ^ 2 * x) = -quadraticChar k r := by
    rw [← sum_erase (a := r) _ (by simp), ← zero_sub, ← zero, ← sum_erase_eq_sub (mem_univ r)]
    exact sum_congr rfl fun x hx => by rw [map_mul, quadraticChar_sq_one' (sub_ne_zero.2 (ne_of_mem_erase hx)), one_mul]
  have total : ∑ c : k, (frobeniusTrace ⟨0, c, 0, c, 0⟩ : k) = 0 := by
    simp only [frobeniusTrace_eq odd, Int.cast_neg, Int.cast_sum, sum_neg_distrib, neg_eq_zero,
      show ∀ c x : k, x ^ 3 + c * x ^ 2 + c * x + 0 = x ^ 3 + c * (x ^ 2 + x) from fun _ _ => by ring]
    refine sum_comm.trans (sum_eq_zero fun x _ => ?_)
    by_cases h : x ^ 2 + x = 0
    · simp [h]
    · rw [← Int.cast_sum, ← Int.cast_zero, ← zero]
      exact congrArg _ (((Equiv.mulRight₀ _ h).trans (Equiv.addLeft (x ^ 3))).sum_comp (quadraticChar k))
  rw [Fintype.sum_eq_single (4 : k) fun c four => ?_] at total
  · simp only [frobeniusTrace_eq odd, show ∀ x : k, x ^ 3 + 4 * x ^ 2 + 4 * x + 0 = (x - -2) ^ 2 * x from fun _ => by ring, singular] at total
    obtain e | e := quadraticChar_dichotomy (neg_ne_zero.2 odd) <;> rw [e] at total <;> simp at total
  obtain rfl | ne := eq_or_ne c 0
  · simp only [frobeniusTrace_eq odd, show ∀ x : k, x ^ 3 + 0 * x ^ 2 + 0 * x + 0 = (x - 0) ^ 2 * x from fun _ => by ring, singular]
    simp
  · exact all _ (discriminant_ne_zero odd fun h => mul_ne_zero (pow_ne_zero 3 ne) (sub_ne_zero.2 four) (by linear_combination h))

omit odd in
theorem eq_zero_of_mul_sq_eq {q a b u v : ℤ} (hq : Odd q) (ha : Odd a) (hb : 4 ∣ b + q - 1)
    (h : (a ^ 2 - 4 * q) * u ^ 2 = (b ^ 2 - 4 * q) * v ^ 2) : v = 0 := by
  by_contra ne
  obtain ⟨r, rfl⟩ := hq
  obtain ⟨s, rfl⟩ := ha
  obtain ⟨m, rfl⟩ : ∃ m, b = 4 * m - 2 * r := hb.imp fun m e => by omega
  obtain ⟨z, e⟩ : IsSquare (((2 * s + 1) ^ 2 - 4 * (2 * r + 1)) * ((2 * m - r) ^ 2 - (2 * r + 1))) := by
    refine Rat.isSquare_intCast_iff.1 ⟨((2 * s + 1) ^ 2 - 4 * (2 * r + 1)) * u / (2 * v), ?_⟩
    rw [div_mul_div_comm, eq_div_iff (by simpa using ne)]
    norm_cast
    linear_combination -((2 * s + 1) ^ 2 - 4 * (2 * r + 1)) * h
  have no : ∀ s r m z : ZMod 4, ((2 * s + 1) ^ 2 - 4 * (2 * r + 1)) * ((2 * m - r) ^ 2 - (2 * r + 1)) ≠ z * z := by decide
  exact no s r m z (by simpa using congrArg (Int.cast (R := ZMod 4)) e)

end FiniteField

theorem exists_sum_pow_ne (k : Type) [CommRing k] [IsDomain k] [Finite k] (odd : (2 : k) ≠ 0) {n : ℕ} (hn : 0 < n) (c : ℂ) :
    ∃ V : WeierstrassCurve k, V.Δ ≠ 0 ∧ ((parameters V).map (· ^ n)).sum ≠ c := by
  let : Field k := (Finite.isField_of_domain k).toField
  have : Fintype k := .ofFinite k
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 hn
  by_contra! all
  choose t u value residue index using fun V : WeierstrassCurve k => FiniteField.exists_trace_pow V n
  have same {V V' : WeierstrassCurve k} (h : V.Δ ≠ 0) (h' : V'.Δ ≠ 0) : t V = t V' :=
    Int.cast_injective (α := ℂ) (by rw [value, value, all V h, all V' h'])
  obtain ⟨U, hU, first⟩ := FiniteField.exists_odd odd
  obtain ⟨V, hV, second⟩ := FiniteField.exists_twice_odd odd
  obtain ⟨W, hW, ordinary⟩ := FiniteField.exists_ordinary odd
  have zero : u V = 0 := FiniteField.eq_zero_of_mul_sq_eq (u := u U) (FiniteField.odd_card odd) first second (by rw [← index, ← index, same hU hV])
  exact ordinary (by simpa [zero, same hV hW, residue] using congrArg (Int.cast (R := k)) (index V))

end FontaineMazurTheory.Automorphy.EllipticTwists
