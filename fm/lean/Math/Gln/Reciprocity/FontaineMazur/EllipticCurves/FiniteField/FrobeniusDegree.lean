import Gln.Reciprocity.FontaineMazur.EllipticCurves.FiniteField.Defs

open WeierstrassCurve Polynomial Map
open scoped Classical

namespace FontaineMazurTheory.Elliptic

namespace Frobenius

variable {κ : Type} [Field κ] {E : WeierstrassCurve κ} {P Q : E.toAffine.Point} {n d n' d' : κ}

def numerator (P Q : E.toAffine.Point) : κ :=
  (yc Q - yc P) ^ 2 + E.a₁ * (yc Q - yc P) * (xc Q - xc P) - (E.a₂ + xc P + xc Q) * (xc Q - xc P) ^ 2

theorem numerator_self : numerator P P = 0 := by simp [numerator]

theorem numerator_add (hP : P ≠ 0) (hQ : Q ≠ 0) :
    numerator P Q + numerator P (-Q) = (2 * (xc P * xc Q) + E.b₄) * (xc P + xc Q) + E.b₂ * (xc P * xc Q) + E.b₆ := by
  simp only [numerator, xCoord_neg₆, yCoord_neg hQ, b₂, b₄, b₆]
  linear_combination 2 * equation hP + 2 * equation hQ

theorem numerator_mul (hP : P ≠ 0) (hQ : Q ≠ 0) : numerator P Q * numerator P (-Q) =
    (xc Q - xc P) ^ 2 * ((xc P * xc Q) ^ 2 - (E.b₄ * (xc P * xc Q) + E.b₆ * (xc P + xc Q) + E.b₈)) := by
  simp only [numerator, xCoord_neg₆, yCoord_neg hQ, b₄, b₆, b₈]
  have := equation hP
  have := equation hQ
  grobner

theorem denominator_eq_zero (h : Abscissa P n d) : d = 0 ↔ P = 0 := by unfold Abscissa at h; split_ifs at h <;> tauto

theorem abscissa_of_products (hP : P ≠ 0) (hQ : Q ≠ 0) (top : n * n' = (xc P * xc Q) ^ 2 - (E.b₄ * (xc P * xc Q) + E.b₆ * (xc P + xc Q) + E.b₈))
    (sum : d' * n = numerator P Q) (difference : d * n' = numerator P (-Q)) (bottom : d * d' = (xc Q - xc P) ^ 2) : Abscissa (P + Q) n d := by
  by_cases same : xc Q = xc P
  · have double : Abscissa (P + P) (n * n') (d' * n + d * n') := by
      convert abscissa_double hP using 1
      · rw [top, same]; ring
      · rw [sum, difference, numerator_add hP hQ, same]; ring
    rw [same, sub_self] at bottom
    clear top
    unfold Abscissa at double ⊢
    obtain rfl | rfl := eq_or_eq_neg hQ hP same
    · rw [numerator_self] at sum
      split_ifs at double ⊢ <;> grind only
    · rw [neg_neg, numerator_self] at difference
      rw [if_pos (add_neg_cancel P)]
      split_ifs at double <;> grind only
  have ne : P + Q ≠ 0 := fun h => same (by rw [eq_neg_of_add_eq_zero_right h, xCoord_neg₆])
  obtain ⟨l, m, first, second, -, vieta, -⟩ := chord hP hQ (neg_ne_zero.2 ne) (add_neg_cancel _)
  obtain ⟨hd, hd'⟩ := mul_ne_zero_iff.1 (bottom.trans_ne (pow_ne_zero _ (sub_ne_zero.2 same)))
  rw [Abscissa, if_neg ne]
  refine ⟨hd, mul_left_cancel₀ hd' ?_⟩
  rw [xCoord_neg₆] at vieta
  rw [sum, numerator, first, second]
  linear_combination -xc (P + Q) * bottom - (xc Q - xc P) ^ 2 * vieta

variable (E) in
theorem exists_linear (q : ℕ) : ∃ u v : κ[X], ∀ P : E.toAffine.Point, P ≠ 0 → yc P ^ q = u.eval (xc P) + v.eval (xc P) * yc P := by
  induction q with
  | zero => exact ⟨1, 0, by simp⟩
  | succ q ih =>
    obtain ⟨u, v, h⟩ := ih
    refine ⟨v * (X ^ 3 + C E.a₂ * X ^ 2 + C E.a₄ * X + C E.a₆), u - v * (C E.a₁ * X + C E.a₃), fun P hP => ?_⟩
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
    linear_combination yc P * h P hP + v.eval (xc P) * equation hP

variable {π : E.toAffine.Point →+ E.toAffine.Point} {q : ℕ} (hπ : ∀ P ≠ 0, π P ≠ 0 ∧ xc (π P) = xc P ^ q ∧ yc (π P) = yc P ^ q)
include hπ

theorem exists_numerator : ∃ f : κ[X], ∀ P ≠ 0, f.eval (xc P) = numerator P (π P) := by
  obtain ⟨u, v, h⟩ := exists_linear E q
  refine ⟨(v - 1) ^ 2 * (X ^ 3 + C E.a₂ * X ^ 2 + C E.a₄ * X + C E.a₆) + u * (v - 1) * (C E.a₁ * X + C E.a₃) - u ^ 2 -
    (C E.a₂ + X + X ^ q) * (X ^ q - X) ^ 2, fun P hP => ?_⟩
  obtain ⟨ne, hx, hy⟩ := hπ P hP
  have opposite := (hπ _ (neg_ne_zero.2 hP)).2.2.trans (h _ (neg_ne_zero.2 hP))
  rw [map_neg, xCoord_neg₆, yCoord_neg hP, yCoord_neg ne, hx, hy, h P hP] at opposite
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, numerator, hx, hy, h P hP]
  linear_combination (u.eval (xc P) + (v.eval (xc P) - 1) * yc P) * opposite - (v.eval (xc P) - 1) ^ 2 * equation hP

variable [IsAlgClosed κ] [E.IsElliptic]

theorem exists_fractions (hq : 1 < q) : ∃ N D N' D' : κ[X], (X ^ q - X) ^ 2 = D * D' ∧ N.natDegree = D.natDegree + 1 ∧
    ∀ P ≠ 0, Abscissa (P - π P) (N.eval (xc P)) (D.eval (xc P)) ∧ Abscissa (P + π P) (N'.eval (xc P)) (D'.eval (xc P)) := by
  obtain ⟨f, hf⟩ := exists_numerator hπ
  obtain ⟨g, sum⟩ := add_left_surjective f ((2 * (X * X ^ q) + C E.b₄) * (X + X ^ q) + C E.b₂ * (X * X ^ q) + C E.b₆)
  beta_reduce at sum
  have hg (P) (hP : P ≠ 0) : g.eval (xc P) = numerator P (-π P) := add_left_cancel (a := numerator P (π P)) (by
    rw [numerator_add hP (hπ P hP).1, ← hf P hP, ← eval_add, sum]; simp [hπ P hP])
  obtain ⟨U, hU⟩ : ∃ U : κ[X], U = (X * X ^ q) ^ 2 - (C E.b₄ * (X * X ^ q) + C E.b₆ * (X + X ^ q) + C E.b₈) := ⟨_, rfl⟩
  have product : f * g = (X ^ q - X) ^ 2 * U := Polynomial.funext fun x => by
    obtain ⟨P, hP, rfl⟩ := exists_xCoord_eq (W := E) x
    rw [eval_mul, hf P hP, hg P hP, numerator_mul hP (hπ P hP).1]; simp [hU, hπ P hP]
  have small : (f + g).natDegree ≤ 2 * q + 1 := by rw [sum]; compute_degree; omega
  have large : U.natDegree = 2 * (q + 1) := by
    have lead : ((X * X ^ q : κ[X]) ^ 2).natDegree = 2 * (q + 1) := by simp [add_comm]
    rw [hU, natDegree_sub_eq_left_of_natDegree_lt, lead]
    exact lt_of_le_of_lt (b := q + 1) (by compute_degree; omega) (by omega)
  have ne := pow_ne_zero 2 (FiniteField.X_pow_card_sub_X_ne_zero κ hq)
  obtain ⟨D, D', ⟨N', rfl⟩, ⟨N, rfl⟩, bottom⟩ := exists_dvd_and_dvd_of_dvd_mul (Dvd.intro _ product.symm)
  obtain rfl : U = N * N' := mul_left_cancel₀ ne (by rw [← product, bottom]; ring)
  refine ⟨N, D, N', D', bottom, ?_, fun P hP => ?_⟩
  · obtain ⟨hD, hD'⟩ := mul_ne_zero_iff.1 (bottom ▸ ne)
    obtain ⟨hN, hN'⟩ := mul_ne_zero_iff.1 (ne_zero_of_natDegree_gt (n := 0) (p := N * N') (by omega))
    have degree := congrArg natDegree bottom
    rw [natDegree_pow, FiniteField.X_pow_card_sub_X_natDegree_eq κ hq, natDegree_mul hD hD'] at degree
    rw [natDegree_mul hN hN'] at large
    have left := @natDegree_add_eq_left_of_natDegree_lt _ _ (D * N') (D' * N)
    have right := @natDegree_add_eq_right_of_natDegree_lt _ _ (D * N') (D' * N)
    rw [natDegree_mul hD hN', natDegree_mul hD' hN] at left right
    omega
  obtain ⟨hQ, hx, -⟩ := hπ P hP
  rw [sub_eq_add_neg]
  simp only [eval_mul] at hf hg
  exact ⟨abscissa_of_products hP (neg_ne_zero.2 hQ) (by rw [← eval_mul, hU]; simp [hx]) (hg P hP) ((neg_neg (π P)).symm ▸ hf P hP)
    (by rw [← eval_mul, ← bottom]; simp [hx]), abscissa_of_products hP hQ (by rw [mul_comm, ← eval_mul, hU]; simp [hx]) (hf P hP) (hg P hP)
    (by rw [mul_comm, ← eval_mul, ← bottom]; simp [hx])⟩

theorem hasDegree_card (hq : 1 < q) (zero : (q : κ) = 0) {S : Finset E.toAffine.Point} (hS : ∀ P, P ∈ S ↔ P = π P) :
    HasDegree (.id _ - π) S.card := by
  obtain ⟨N, D, N', D', product, degree, h⟩ := exists_fractions hπ hq
  suffices D.roots = (S.erase 0).val.map xc from ⟨N, D, congrArg _ (by
    rw [degree, ← IsAlgClosed.card_roots_eq_natDegree, this, Multiset.card_map]
    exact Finset.card_erase_add_one (by simp [hS])), degree_lt_degree (by omega), fun P hP => (h P hP).1⟩
  have ne := FiniteField.X_pow_card_sub_X_ne_zero κ hq
  obtain ⟨hD, hD'⟩ := mul_ne_zero_iff.1 (product ▸ pow_ne_zero 2 ne)
  ext x
  obtain ⟨P, hP, rfl⟩ := exists_xCoord_eq (W := E) x
  have minus := Multiset.count_pos.trans <| (mem_roots hD).trans <| (denominator_eq_zero (h P hP).1).trans sub_eq_zero
  have plus := Multiset.count_pos.trans <| (mem_roots hD').trans <| (denominator_eq_zero (h P hP).2).trans add_eq_zero_iff_eq_neg
  have fibre : (S.erase 0).filter (xc P = xc ·) = if P = π P then {P, -P} else ∅ := by
    ext Q
    suffices (Q ≠ 0 ∧ Q = π Q) ∧ xc P = xc Q ↔ P = π P ∧ (Q = P ∨ Q = -P) by
      rw [Finset.mem_filter, Finset.mem_erase, hS, this]
      split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] <;> tauto
    refine ⟨fun ⟨⟨hQ, fixed⟩, same⟩ => ?_, ?_⟩
    · obtain rfl | rfl := eq_or_eq_neg hQ hP same.symm <;> simpa using fixed
    · rintro ⟨fixed, rfl | rfl⟩ <;> simpa [hP] using fixed
  rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val, fibre]
  split_ifs with fixed
  swap
  · exact Nat.eq_zero_of_not_pos (mt minus.1 fixed)
  have separable : (X ^ q - X : κ[X]).Separable := ⟨0, -1, by simp [derivative_X_pow, zero]⟩
  have total : D.roots.count (xc P) + D'.roots.count (xc P) = 2 := by
    rw [← Multiset.count_add, ← roots_mul (mul_ne_zero hD hD'), ← product, roots_pow, Multiset.count_nsmul,
      Multiset.count_eq_one_of_mem (nodup_roots separable) ((mem_roots ne).2 (by simp [← (hπ P hP).2.1, ← fixed]))]
  have := minus.2 fixed
  rw [← fixed] at plus
  by_cases two : P = -P
  · have := plus.2 two
    rw [← two, Finset.pair_eq_singleton, Finset.card_singleton]; omega
  · have := mt plus.1 two
    rw [Finset.card_pair two]; omega

end Frobenius

variable {k κ : Type} [Field k] [Finite k] [Field κ] [IsAlgClosed κ] [Algebra k κ] (W : WeierstrassCurve k) [W.IsElliptic] {φ : κ →ₐ[k] κ}

theorem hasDegree_frobenius (hφ : ∀ x, φ x = x ^ Nat.card k) : HasDegree (ptMap W φ) (Nat.card k) :=
  ⟨X ^ Nat.card k, 1, by simp, degree_lt_degree (by simp), fun P hP => by simp [Abscissa, map_eq_zero_iff _ (ptMap_injective φ), hP, hφ]⟩

theorem hasDegree_id_sub_frobenius (hφ : ∀ x, φ x = x ^ Nat.card k) : HasDegree (.id _ - ptMap W φ) (Nat.card W.toAffine.Point) := by
  have := Fintype.ofFinite k
  have : Fintype W.toAffine.Point := .ofEquiv (Option _) W.toAffine.nonsingularPointEquiv.symm
  rw [Nat.card_eq_fintype_card] at hφ ⊢
  have rational {x} (h : x = φ x) : x ∈ (Algebra.ofId k κ).range :=
    Splits.mem_range_of_isRoot (f := X ^ Fintype.card k - X) (i := algebraMap k κ) (by
      rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq _ Fintype.one_lt_card]; rfl)
      (FiniteField.X_pow_card_sub_X_ne_zero _ Fintype.one_lt_card) (by simp [← hφ, ← h])
  rw [← Finset.card_univ, ← Finset.card_map ⟨incl κ W, ptMap_injective _⟩]
  refine Frobenius.hasDegree_card (q := Fintype.card k) (fun P hP => by simp [map_eq_zero_iff _ (ptMap_injective φ), hP, hφ]) Fintype.one_lt_card
    (by rw [← map_natCast (algebraMap k κ), Nat.cast_card_eq_zero, map_zero]) fun P => Finset.mem_map.trans ⟨?_, fun h => ?_⟩
  · rintro ⟨Q, -, rfl⟩
    exact (Affine.Point.map_baseChange (W' := W) φ Q).symm
  · obtain ⟨Q, hQ⟩ := mem_range_ptMap (Algebra.ofId k κ) (P := P) (rational (by rw [← xCoord_ptMap, ← h])) (rational (by rw [← yCoord_ptMap, ← h]))
    exact ⟨Q, Finset.mem_univ _, hQ⟩

end FontaineMazurTheory.Elliptic
