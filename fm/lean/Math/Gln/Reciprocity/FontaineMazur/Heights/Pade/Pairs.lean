import Gln.Reciprocity.FontaineMazur.Heights.Pade.Lagrange

open Finset Polynomial
noncomputable section
namespace FontaineMazurTheory.Heights

namespace PadeSections

variable {R R' : Type*} [CommRing R] [CommRing R']

structure IsPair (s : Fin 4 → R) (n d : ℕ) (U V : R[X]) : Prop where
  dvd : ∀ v, (X - C (s v)) ^ n ∣ V - C (s v) * U
  left : U.natDegree ≤ d
  right : V.natDegree ≤ d

namespace IsPair

variable {s : Fin 4 → R} {n n' d d' : ℕ} {U V U' V' : R[X]} (h : IsPair s n d U V)
include h

theorem mono (hn : n' ≤ n) (hd : d ≤ d') : IsPair s n' d' U V :=
  ⟨fun v => (pow_dvd_pow _ hn).trans (h.dvd v), h.left.trans hd, h.right.trans hd⟩

theorem add (h' : IsPair s n d U' V') : IsPair s n d (U + U') (V + V') :=
  ⟨fun v => ((h.dvd v).add (h'.dvd v)).trans (dvd_of_eq (by ring)),
    natDegree_add_le_of_degree_le h.left h'.left, natDegree_add_le_of_degree_le h.right h'.right⟩

theorem C_mul (a : R) : IsPair s n d (C a * U) (C a * V) :=
  ⟨fun v => (h.dvd v).trans ⟨C a, by ring⟩, (natDegree_C_mul_le ..).trans h.left,
    (natDegree_C_mul_le ..).trans h.right⟩

theorem raise (root : ∀ v, s v ^ 4 = 1) (k : ℕ) :
    IsPair s (n + k) (d + k * 4) (U * (1 - X ^ 4) ^ k) (V * (1 - X ^ 4) ^ k) := by
  have deg : ((1 - X ^ 4 : R[X]) ^ k).natDegree ≤ k * 4 := natDegree_pow_le_of_le _ (by compute_degree)
  refine ⟨fun v => ?_, natDegree_mul_le_of_le h.left deg, natDegree_mul_le_of_le h.right deg⟩
  rw [← mul_assoc, ← sub_mul, pow_add]
  exact mul_dvd_mul (h.dvd v) (pow_dvd_pow_of_dvd (dvd_iff_isRoot.2 (by simp [root])) _)

theorem derivative : IsPair s (n - 1) (d - 1) (derivative U) (derivative V) :=
  ⟨fun v => by simpa using pow_sub_one_dvd_derivative_of_pow_dvd (h.dvd v),
    (natDegree_derivative_le _).trans (Nat.sub_le_sub_right h.left _),
    (natDegree_derivative_le _).trans (Nat.sub_le_sub_right h.right _)⟩

theorem map (f : R →+* R') : IsPair (fun v => f (s v)) n d (U.map f) (V.map f) :=
  ⟨fun v => by simpa using Polynomial.map_dvd f (h.dvd v), natDegree_map_le.trans h.left,
    natDegree_map_le.trans h.right⟩

end IsPair

theorem IsPair.frobenius {P : ℕ} [Fact P.Prime] {s : Fin 4 → ZMod P} {n d : ℕ} {U V}
    (h : IsPair s n d U V) : IsPair s (n * P) (P * d) (U ^ P) (V ^ P) := by
  refine ⟨fun v => ?_, natDegree_pow_le_of_le _ h.left, natDegree_pow_le_of_le _ h.right⟩
  have := pow_dvd_pow_of_dvd (h.dvd v) P
  rwa [← pow_mul, sub_pow_char V, mul_pow, ← C_pow, ZMod.pow_card] at this

theorem IsPair.exists_factor {k : Type*} [Field k] {s : Fin 4 → k} (inj : s.Injective) {n d d₀ : ℕ}
    {U V U₀ V₀ : k[X]} (h : IsPair s n d U V) (h₀ : IsPair s n d₀ U₀ V₀) (ne : U ≠ 0) (ne₀ : U₀ ≠ 0)
    (low : d + d₀ < 4 * n) : ∃ (b U₁ V₁ : k[X]) (d₁ : ℕ), IsPair s n d₁ U₁ V₁ ∧ d₁ ≤ d₀ ∧
      b.natDegree + d₁ ≤ d ∧ U = b * U₁ ∧ V = b * V₁ := by
  classical
  have det : U * V₀ - V * U₀ = 0 := by
    refine eq_zero_of_dvd_of_natDegree_lt (p := ∏ v, (X - C (s v)) ^ n)
      (Fintype.prod_dvd_of_coprime (fun v w hv => (pairwise_coprime_X_sub_C inj hv).pow) fun v =>
        (((h₀.dvd v).mul_left U).sub ((h.dvd v).mul_left U₀)).trans (dvd_of_eq (by ring))) ?_
    refine (natDegree_sub_le_of_le (natDegree_mul_le_of_le h.left h₀.right)
      (natDegree_mul_le_of_le h.right h₀.left)).trans_lt ?_
    rw [natDegree_prod _ _ fun v _ => pow_ne_zero _ (X_sub_C_ne_zero _)]
    simpa using low
  obtain ⟨x, y, ⟨b, hb⟩, ⟨b₀, hb₀⟩⟩ : ∃ x y, U * x + U₀ * y ∣ U ∧ U * x + U₀ * y ∣ U₀ :=
    ⟨_, _, EuclideanDomain.gcd_eq_gcd_ab U U₀ ▸ EuclideanDomain.gcd_dvd U U₀⟩
  have ne₁ : U * x + U₀ * y ≠ 0 := left_ne_zero_of_mul (hb ▸ ne)
  have hV : V = (V * x + V₀ * y) * b := mul_left_cancel₀ ne₁ (by
    linear_combination (V * x + V₀ * y) * hb - y * det)
  have hV₀ : V₀ = (V * x + V₀ * y) * b₀ := mul_left_cancel₀ ne₁ (by
    linear_combination (V * x + V₀ * y) * hb₀ + x * det)
  have order (v) : (X - C (s v)) ^ n ∣ (V * x + V₀ * y) - C (s v) * (U * x + U₀ * y) :=
    (((h.dvd v).mul_left x).add ((h₀.dvd v).mul_left y)).trans (dvd_of_eq (by ring))
  generalize U * x + U₀ * y = U₁ at *
  generalize V * x + V₀ * y = V₁ at *
  have deg {b : k[X]} {d} (ne : U₁ * b ≠ 0) (h : IsPair s n d (U₁ * b) (V₁ * b)) :
      b.natDegree + max U₁.natDegree V₁.natDegree ≤ d := by
    obtain ⟨-, l, r⟩ := h
    rw [natDegree_mul ne₁ (right_ne_zero_of_mul ne)] at l
    obtain rfl | nz := eq_or_ne V₁ 0
    · rw [natDegree_zero]; omega
    · rw [natDegree_mul nz (right_ne_zero_of_mul ne)] at r; omega
  subst hb hb₀ hV hV₀
  exact ⟨b, U₁, V₁, _, ⟨order, le_max_left .., le_max_right ..⟩, le_of_add_le_right (deg ne₀ h₀),
    deg ne h, mul_comm .., mul_comm ..⟩

variable {P t u : ℕ} [hP : Fact P.Prime] {s : Fin 4 → ℤ_[P]} (ht : P = 4 * t + 1) (root : ∀ v, s v ^ 4 = 1)

def drop (P t u : ℕ) : ℕ := min (u % P - t) (3 * t - u % P)

include ht root

theorem exists_pair (small : 4 * u + 1 < P ^ 2) : ∃ U V, IsPair s (2 * u + 1) (4 * u + 1) U V ∧
    U.coeff 0 = 1 ∧ V.coeff 0 = 0 ∧
    V.coeff 1 ∣ (P : ℤ_[P]) ^ (if t ≤ u % P ∧ u % P ≤ 3 * t then 1 else 0) := by
  obtain ⟨c, h₀, h₁, Q, hQ⟩ := exists_coefficients ht small
  rw [sum_product_right, sum_range_succ, sum_range_one] at hQ
  refine ⟨∑ j ∈ range (u + 1), C (c (j, 0)) * X ^ (4 * j),
    ∑ j ∈ range (u + 1), C (-c (j, 1)) * X ^ (4 * j + 1), ⟨fun v => ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have r : C (s v) ^ 4 = 1 := by rw [← C_pow, root, C_1]
    have e := congrArg (fun f => -C (s v) * f.comp (C (s v) ^ 3 * X)) hQ
    have four (j) : (C (s v) ^ 3 * X) ^ (4 * j) = X ^ (4 * j) := by
      rw [pow_mul, mul_pow, pow_right_comm, r, one_pow, one_mul, pow_mul]
    simp only [add_comp, Polynomial.sum_comp, mul_comp, C_comp, pow_comp, X_comp, sub_comp] at e
    refine dvd_trans (Dvd.dvd.mul_left (Dvd.dvd.mul_right (pow_dvd_pow_of_dvd
      ⟨C (s v) ^ 3, by rw [C_1]; linear_combination r⟩ _) _) _) (dvd_of_eq (e.symm.trans ?_))
    rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [add_zero, pow_succ _ (4 * j), four, C_neg]
    linear_combination -C (c (j, 1)) * X ^ (4 * j + 1) * r
  · exact natDegree_sum_le_of_forall_le _ _ fun j hj =>
      (natDegree_C_mul_X_pow_le ..).trans (by have := mem_range.1 hj; omega)
  · exact natDegree_sum_le_of_forall_le _ _ fun j hj =>
      (natDegree_C_mul_X_pow_le ..).trans (by have := mem_range.1 hj; omega)
  · simpa using h₀
  · simp
  · refine dvd_trans ?_ h₁
    simp

theorem exists_pair_of_dvd (small : 4 * u + 1 < P ^ 2) (α β : ℤ_[P])
    (h : t ≤ u % P → u % P ≤ 3 * t → (P : ℤ_[P]) ∣ β) :
    ∃ U V, IsPair s (2 * u + 1) (4 * u + 4) U V ∧ U.coeff 0 = α ∧ V.coeff 0 = β := by
  obtain ⟨U, V, pair, hU, hV, dvd⟩ := exists_pair ht root small
  obtain ⟨y, rfl⟩ : V.coeff 1 ∣ β := dvd.trans (by split_ifs with c <;> simp [h, c])
  refine ⟨_, _, ((pair.mono le_rfl (by omega)).C_mul (α - y * U.coeff 1)).add
    ((pair.derivative.raise root 1).C_mul y), ?_, ?_⟩
  · simp [hU, coeff_derivative]
  · simp [hV, coeff_derivative, mul_comm]

theorem exists_pair_value (small : 4 * (u + P) + 1 < P ^ 2) (α β : ℤ_[P]) :
    ∃ U V, IsPair s (2 * u + 1) (4 * u + 8 + 4 * drop P t u) U V ∧ U.coeff 0 = α ∧ V.coeff 0 = β := by
  have two := hP.out.two_le
  have lt := Nat.mod_lt u hP.out.pos
  obtain ⟨ρ, lt', off, near⟩ : ∃ ρ < P, (ρ < t ∨ 3 * t < ρ) ∧ ρ ≤ u % P + drop P t u + 1 ∧
      u % P ≤ ρ + drop P t u + 1 := by
    unfold drop
    by_cases h : u % P < t ∨ 3 * t < u % P
    · exact ⟨u % P, by omega⟩
    by_cases h' : u % P ≤ 2 * t
    exacts [⟨t - 1, by omega⟩, ⟨3 * t + 1, by omega⟩]
  have eq := Nat.mod_add_div u P
  obtain ⟨U, V, pair, hU, hV⟩ := exists_pair_of_dvd ht root (u := ρ + P * (u / P)) (by omega) α β (by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt']; omega)
  rw [coeff_zero_eq_eval_zero] at hU hV
  exact ⟨_, _, (pair.raise root (2 * (u % P - ρ))).mono (by omega) (by omega),
    by simp [coeff_zero_eq_eval_zero, hU], by simp [coeff_zero_eq_eval_zero, hV]⟩

theorem exists_factor_mod (inj : (fun v => PadicInt.toZMod (s v)).Injective) (small : 4 * u + 1 < P ^ 2)
    {U V : (ZMod P)[X]} (h : IsPair (fun v => PadicInt.toZMod (s v)) (2 * u + 1) (4 * u + 4) U V)
    (ne : U ≠ 0) : ∃ (b U₁ V₁ : (ZMod P)[X]) (d G : ℕ),
      IsPair (fun v => PadicInt.toZMod (s v)) (2 * u + 1) d U₁ V₁ ∧ 4 * drop P t u ≤ G ∧
      G + d = 4 * u + 4 ∧ b.natDegree ≤ G ∧ U = b * U₁ ∧ V = b * V₁ := by
  by_cases zero : drop P t u = 0
  · exact ⟨1, U, V, _, 0, h, by simp [zero]⟩
  have le := Nat.div_le_self u P
  obtain ⟨U₀, V₀, pair, one, -⟩ := exists_pair ht root (u := u / P) (by omega)
  have eq := Nat.mod_add_div u P
  have low := (pair.map PadicInt.toZMod).frobenius.raise
    (fun v => by rw [← map_pow, root, map_one]) (2 * (u % P - 2 * t))
  rw [show (2 * (u / P) + 1) * P = 2 * (P * (u / P)) + P by ring,
    show P * (4 * (u / P) + 1) = 4 * (P * (u / P)) + P by ring] at low
  unfold drop at zero ⊢
  obtain ⟨b, U₁, V₁, d, h₁, hd, hb, eqs⟩ := h.exists_factor inj (low.mono (by omega) le_rfl) ne
    (mul_ne_zero (pow_ne_zero _ fun e => by simpa [one] using congrArg (coeff · 0) e)
      (pow_ne_zero _ fun e => by simpa using congrArg (coeff · 0) e)) (by omega)
  exact ⟨b, U₁, V₁, d, 4 * u + 4 - d, h₁, by omega, by omega, by omega, eqs⟩

end PadeSections

end FontaineMazurTheory.Heights
