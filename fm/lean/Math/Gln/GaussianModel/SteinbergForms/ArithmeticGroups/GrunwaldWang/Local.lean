import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.GrunwaldWang.Global
import Gln.GaussianModel.Ramanujan.BaseChange.QuadraticCharacter.NormForm
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

namespace SteinbergForms.Wang

open NumberField GaussianFoundations.Ideles Filter QuadraticAlgebra

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Place K}

theorem isSquare_or (odd : (2 : 𝓞 K) ∉ v.asIdeal) (p q : v.adicCompletion K) :
    IsSquare (-1 : v.adicCompletion K) ∨ ∃ b, b ^ 4 = (p ^ 2 + q ^ 2) ^ 2 := by
  wlog l : ‖q‖ ≤ ‖p‖ generalizing p q
  · simpa only [add_comm] using this q p (not_le.1 l).le
  obtain rfl | z := eq_or_ne p 0
  · exact .inr ⟨q, by ring⟩
  obtain ⟨t, rfl⟩ := mul_left_surjective₀ z q
  rw [norm_mul, mul_le_iff_le_one_right (norm_pos_iff.2 z)] at l
  have four : ‖(4 : v.adicCompletion K)‖ = 1 := by
    have := (norm_int_le v 2).antisymm (not_lt.1 ((norm_int_lt_iff v 2).not.2 odd))
    simp only [map_ofNat] at this
    rw [show (4 : v.adicCompletion K) = 2 * 2 by norm_num, norm_mul, this, one_mul]
  have near {u s : v.adicCompletion K} (o : ‖u‖ = 1) (l : ‖u - s * s‖ < 1) : IsSquare u := by
    have z : u ≠ 0 := norm_pos_iff.1 (o ▸ one_pos)
    have : s ≠ 0 := by rintro rfl; rw [mul_zero, sub_zero] at l; exact l.ne o
    simpa [this] using (IsSquare.mul_self s).div (RamanujanBound.Change.Quadratic.isSquare_of_near four (x := s * s / u) (by rwa [div_sub_one z, norm_div, o, div_one, norm_sub_rev]))
  obtain k | k := ((norm_sub_le_max (-1) (t * t)).trans (max_le (c := 1) (by rw [_root_.norm_neg, NormOneClass.norm_one]) (by grw [norm_mul, l, one_mul, l]))).lt_or_eq
  · exact .inl (near (by simp) k)
  have lift {u : v.adicCompletion K} {c : 𝓞 K} (o : ‖u‖ = 1) (l : ‖u - algebraMap K _ c‖ < 1) (s : IsSquare (Ideal.Quotient.mk v.asIdeal c)) : IsSquare u := by
    obtain ⟨s, e⟩ := Ideal.Quotient.mk_surjective.exists.1 s
    exact near (s := algebraMap K _ s) o (norm_sub_lt l (by simpa only [map_sub, map_mul] using (norm_int_lt_iff v (s * s - c)).2 (Ideal.Quotient.eq.1 e.symm)))
  obtain ⟨c, l⟩ := exists_int_near v k.le one_pos
  have three {k : Type} [Field k] [Finite k] (x : k) : IsSquare (-1 : k) ∨ IsSquare x ∨ IsSquare (-x) := by
    classical
    have := Fintype.ofFinite k
    by_contra! h
    simp only [← quadraticChar_neg_one_iff_not_isSquare] at h
    have := map_mul (quadraticChar k) (-1) x
    rw [neg_one_mul, h.1, h.2.1, h.2.2] at this; omega
  let := Ideal.Quotient.field v.asIdeal
  have := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  obtain s | s | s := three (Ideal.Quotient.mk v.asIdeal c)
  · exact .inl (lift (c := -1) (by simp) (by simp only [map_neg, map_one, sub_self, _root_.norm_zero, one_pos]) s)
  · exact .inr ((lift k l s).elim fun b e => ⟨p * b, by linear_combination p ^ 4 * (1 + t * t - b * b) * e⟩)
  · exact .inr ((lift (c := -c) ((_root_.norm_neg _).trans k) (by simp only [map_neg]; rwa [← neg_sub', _root_.norm_neg]) s).elim fun b e =>
      ⟨p * b, by linear_combination -p ^ 4 * (1 + t * t + b * b) * e⟩)

theorem of_pow_two (two : ¬IsSquare (2 : K)) (k : ℕ) {x : QuadraticAlgebra K (-1) 0} (h : (x ^ 2 ^ k).im = 0) :
    x.re * x.im = 0 ∨ 2 ≤ k ∧ x.re ^ 2 = x.im ^ 2 := by
  induction k generalizing x with
  | zero => simp_all
  | succ k ih =>
    rw [pow_succ', pow_mul, sq] at h
    obtain rfl | z := eq_or_ne k 0
    · simp at h; grind
    have := ih h
    simp only [re_mul, im_mul] at this
    by_contra no
    exact two ⟨(x.re ^ 2 + x.im ^ 2) / (2 * x.re * x.im), by clear ih h two; grind⟩

variable {a : K} (n0 : n ≠ 0) (h : ∀ᶠ v : Place K in cofinite, ∃ b : v.adicCompletion K, b ^ n = algebraMap K _ a)
include n0 h

theorem pow_or : (∃ b, b ^ n = a) ∨ ∃ (x : QuadraticAlgebra K (-1) 0) (j : ℕ), n = 4 * j ∧ x ^ n = algebraMap K _ a ∧
    (x.re ^ 2 + x.im ^ 2) ^ (2 * j) = a ∧ (x ^ (2 * j)).im = 0 := by
  obtain rfl | a0 := eq_or_ne a 0
  · exact .inl ⟨0, zero_pow n0⟩
  by_cases s : IsSquare (-1 : K)
  · exact .inl (s.elim fun _ e => exists_pow n0 h a0 e.symm)
  have : Fact (∀ r : K, r ^ 2 ≠ -1 + 0 * r) := ⟨fun r e => s ⟨r, by linear_combination -e⟩⟩
  have := Fact.mk s
  obtain ⟨x, e⟩ := exists_pow n0 h a0 (i := (ω : QuadraticAlgebra K (-1) 0)) (by ext <;> simp)
  have q : x.norm ^ n = a ^ 2 := by rw [← map_pow, e, QuadraticAlgebra.norm_algebraMap]
  obtain ⟨j, rfl | rfl⟩ := n.even_or_odd'
  swap; exact .inl ⟨a / x.norm ^ j, by rw [div_pow, pow_right_comm, q]; field_simp; ring⟩
  obtain ⟨b, r⟩ := SteinbergRankThree.exists_pow_of_local Nat.prime_two (h.mono fun v ⟨b, e⟩ => ⟨b ^ j, by rw [← pow_mul', e]⟩)
  rw [pow_mul', sq_eq_sq_iff_eq_or_eq_neg] at q
  obtain o | o := j.even_or_odd
  swap; exact .inl (pow_of_coprime a0 o.coprime_two_left ⟨b, r⟩ (q.elim (⟨_, ·⟩) fun e => ⟨-x.norm, by rw [o.neg_pow, e, neg_neg]⟩))
  replace q := q.resolve_right fun e => s (by simpa [e, r, a0] using (o.isSquare_pow x.norm).div (.sq b))
  obtain ⟨j, rfl⟩ := o.two_dvd
  refine .inr ⟨x, j, by ring, e, by simpa [norm_def, sq] using q, ?_⟩
  rw [← map_pow, norm_def] at q
  rw [pow_mul', sq] at e
  have := congrArg re e
  simp only [re_mul, algebraMap_re] at this
  exact mul_self_eq_zero.1 (by linear_combination (q - this) / 2)

theorem pow_of_odd (odd : (2 : 𝓞 K) ∉ v.asIdeal) : ∃ b : v.adicCompletion K, b ^ n = algebraMap K _ a := by
  obtain ⟨b, e⟩ | ⟨x, j, d, e, q, -⟩ := pow_or n0 h
  · exact ⟨algebraMap K _ b, by rw [← map_pow, e]⟩
  obtain ⟨i, s⟩ | ⟨b, s⟩ := isSquare_or odd (algebraMap K _ x.re) (algebraMap K _ x.im)
  · exact ⟨lift ⟨i, by simp [← s]⟩ x, by rw [← map_pow, e, AlgHom.commutes]⟩
  · exact ⟨b, by simp only [d, ← q, pow_mul, s, map_pow, map_add]⟩

theorem pow_of_two (two : ¬IsSquare (2 : K)) : ∃ b, b ^ n = a ∨ 8 ∣ n ∧ b ^ n * 2 ^ (n / 2) = a := by
  obtain ⟨b, e⟩ | ⟨x, j, rfl, -, rfl, e⟩ := pow_or n0 h
  · exact ⟨b, .inl e⟩
  obtain z | z := eq_or_ne (x.re ^ 2 + x.im ^ 2) 0
  · exact ⟨0, .inl (by rw [z, zero_pow n0, zero_pow (by omega)])⟩
  obtain ⟨k, _, ⟨r, rfl⟩, d⟩ := Nat.exists_eq_two_pow_mul_odd (n := 2 * j) (by omega)
  rw [d, pow_mul'] at e
  have q : (x ^ (2 * r + 1)).norm = (x.re ^ 2 + x.im ^ 2) ^ (2 * r + 1) := by rw [map_pow]; simp [norm_def, sq]
  generalize x ^ (2 * r + 1) = w, x.re ^ 2 + x.im ^ 2 = y at e q z ⊢
  rw [norm_def] at q
  obtain s | ⟨l, s⟩ := of_pow_two two k e
  · refine ⟨(w.re + w.im) / y ^ r, .inl ?_⟩
    rw [show 4 * j = 2 * (2 * j) by ring, pow_mul _ 2]; congr 1; field_simp; linear_combination q + 2 * s
  · refine ⟨w.re / y ^ r, .inr ⟨by have := d ▸ (pow_dvd_pow 2 l).mul_right (2 * r + 1); omega, ?_⟩⟩
    rw [show 4 * j / 2 = 2 * j by omega, show 4 * j = 2 * (2 * j) by ring, pow_mul _ 2, ← mul_pow]; congr 1; field_simp; linear_combination q + s

end SteinbergForms.Wang
